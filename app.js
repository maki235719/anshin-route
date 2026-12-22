'use strict';
{
const $ = i => document.getElementById(i);
const esc = s => String(s).replace(/[&<>"']/g, c => ({'&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;'}[c]));
const reduced = () => matchMedia('(prefers-reduced-motion: reduce)').matches;
/* ===== 評価項目（舗装・信号の種類は班の判断で外した） ===== */
const CRIT = [
  {k: 'accident', label: '事故の件数', full: '事故の発生件数（歩行者・自転車が関わる事故を重く）', walk: 3, bike: 3},
  {k: 'light', label: '街灯', full: '時間帯による街灯の状況（推定）', walk: 3, bike: 2},
  {k: 'width', label: '道幅', full: '道幅', walk: 1, bike: 3},
  {k: 'sidewalk', label: '歩道', full: '歩道の有無と幅', walk: 3, bike: 1},
  {k: 'dist', label: '車との距離', full: '車と人の距離（歩道幅・車道の余白・交通量から）', walk: 3, bike: 3},
  {k: 'bikelane', label: '自転車レーン', full: '自転車用道路（車道の青い線など）の有無', walk: 0, bike: 3},
  {k: 'bikeroad', label: '自転車専用道路', full: '自転車専用道路（車道と分かれた道）の有無', walk: 0, bike: 3},
  {k: 'traffic', label: '人通り', full: '人通りの量（主な場所どうしを結ぶ経路の重なりから推定）', walk: 3, bike: 2},
  {k: 'signal', label: '信号', full: '大きな道を渡る・出る場所の信号の有無', walk: 3, bike: 3}
];
const WKEY = 'anshin-route-weights-v2';
const DEF = {}; CRIT.forEach(c => DEF[c.k] = {walk: c.walk, bike: c.bike});
let W = JSON.parse(JSON.stringify(DEF));
try { const s = JSON.parse(localStorage.getItem(WKEY) || 'null'); if (s) CRIT.forEach(c => { if (s[c.k]) W[c.k] = s[c.k]; }); } catch (e) {}
const WNAME = {3: '高', 2: '中', 1: '低', 0: '見ない'};

let G = null, NODES = [], EDGES = [], HOT = [];
const S = {mode: 'bike', dep: '18:30', start: {la: 35.10445, lo: 138.85942, name: '沼津駅（北口）'}, dest: {la: 35.13678, lo: 138.8833, name: '沼津高専'},
  screen: 'place', target: null, step: 0, goalStart: false, detail: false, searchFor: 'dest', pick: null, sid: null, did: null, gps: null};
const toMin = t => { const p = t.split(':'); return +p[0] * 60 + +p[1]; };
const fmt = m => { m = Math.round(m); m = ((m % 1440) + 1440) % 1440; const h = Math.floor(m / 60), mm = m % 60; return h + ':' + (mm < 10 ? '0' : '') + mm; };
const isNight = () => { const m = toMin(S.dep); return m >= 17 * 60 || m < 6 * 60 + 30; };
const wOf = k => W[k][S.mode];
const word = x => x >= .75 ? '良い' : x >= .5 ? 'ふつう' : '注意';
const hav = (a, b) => { const R = 6371000, r = Math.PI / 180; const dla = (b.la - a.la) * r, dlo = (b.lo - a.lo) * r; const h = Math.sin(dla / 2) ** 2 + Math.cos(a.la * r) * Math.cos(b.la * r) * Math.sin(dlo / 2) ** 2; return 2 * R * Math.asin(Math.sqrt(h)); };

/* ===== 評価と経路探索 ===== */
const EK = ['accident', 'light', 'width', 'sidewalk', 'dist', 'bikelane', 'bikeroad', 'traffic'];
function accW(a) { return a[0] * .3 + (S.mode === 'walk' ? a[1] : a[2]) * 2 + (isNight() ? a[3] * .3 : 0); }
function rating(e, k) {
  const r = e.r;
  switch (k) {
    case 'accident': return Math.max(0, 1 - accW(e.acc) / Math.max(e.L, 60) * 100 / 1.2);
    case 'light': return isNight() ? r[1] : 1;
    case 'width': return r[2];
    case 'sidewalk': return r[3];
    case 'dist': return S.mode === 'walk' ? r[4] : r[5];
    case 'bikelane': return r[6];
    case 'bikeroad': return r[7];
    case 'traffic': return isNight() ? r[9] : r[8];
  }
  return 1;
}
let dcache = null;
function danger(e) { let sw = 0, s = 0; for (const k of EK) { const w = wOf(k) * (k === 'light' && !isNight() ? 0 : 1); sw += w; s += w * (1 - rating(e, k)); } return sw ? s / sw : 0; }
function prepare() { dcache = new Float32Array(EDGES.length); EDGES.forEach((e, i) => dcache[i] = danger(e)); }
const canUse = e => S.mode === 'walk' ? (e.acc_m & 1) : (e.acc_m & 2);
function speed(e) { if (S.mode === 'walk') return 80; return e.c === 'cycle' ? 250 : (e.c === 'foot' || e.c === 'steps') ? 120 : 220; }
const edgeTime = e => e.L / speed(e);
function hazPen(n) { return n.an ? accW(n.an) * 45 * (wOf('accident') / 3) : 0; }
function nodeEnter(v, e, isEnd) {
  let p = 0, t = 0, cross = 0, unsig = 0;
  if (!isEnd) {
    p += hazPen(v);
    if (v.major && !e.major) { cross = 1; if (v.sig) t += .5; else { unsig = 1; p += Math.min(300, 80 + v.vol / 150) * (wOf('signal') / 3); } }
    else if (v.sig && e.major) t += .3;
  }
  return {p, t, cross, unsig};
}
function route(from, to, lam) {
  const N = NODES.length, dist = new Float64Array(N).fill(Infinity), prev = new Int32Array(N).fill(-1), done = new Uint8Array(N); const heap = [];
  dist[from] = 0; Engine.Heap.push(heap, [0, from]);
  while (heap.length) {
    const [d, u] = Engine.Heap.pop(heap); if (done[u]) continue; done[u] = 1; if (u === to) break;
    for (const ei of NODES[u].adj) {
      const e = EDGES[ei]; if (!canUse(e)) continue; const v = e.a === u ? e.b : e.a; if (done[v]) continue;
      const dg = dcache[ei]; let c = e.L * (1 + 6 * dg * dg);
      const ne = nodeEnter(NODES[v], e, v === to); c += ne.p + lam * (edgeTime(e) + ne.t) * 80;
      if (d + c < dist[v]) { dist[v] = d + c; prev[v] = ei; Engine.Heap.push(heap, [dist[v], v]); }
    }
  }
  if (!isFinite(dist[to])) return null;
  const es = []; let v = to; while (v !== from) { const e = EDGES[prev[v]]; es.push(e); v = e.a === v ? e.b : e.a; }
  es.reverse(); return measure(from, es);
}
function measure(from, es) {
  let len = 0, t = 0, dw = 0, dark = 0, noSide = 0, unsig = 0, cross = 0, close = 0; const avg = {}, real = {}; EK.forEach(k => { avg[k] = 0; real[k] = 0; });
  const ns = [from], hz = []; let cur = from;
  es.forEach((e, i) => {
    const v = e.a === cur ? e.b : e.a; len += e.L; t += edgeTime(e); dw += dcache[e.i] * e.L;
    EK.forEach(k => avg[k] += rating(e, k) * e.L);
    const s = e.src;
    if (s.w !== 'e') real.width += e.L; if (s.s !== 'e') real.sidewalk += e.L; if (s.s !== 'e' || s.v === 'c') real.dist += e.L; if (s.l === 'o') real.light += e.L; if (s.b !== 'n' || e.c === 'cycle') real.bikelane += e.L;
    if (isNight() && e.r[1] < .5) dark += e.L;
    if (e.r[3] < .3 && e.c !== 'foot' && e.c !== 'cycle') noSide += e.L;
    if ((S.mode === 'walk' ? e.r[4] : e.r[5]) < .4) close += e.L;
    const end = i === es.length - 1, n = NODES[v];
    if (!end) { const ne = nodeEnter(n, e, false); t += ne.t; cross += ne.cross; unsig += ne.unsig; if (n.hot && !hz.includes(n.hot)) hz.push(n.hot); }
    ns.push(v); cur = v;
  });
  EK.forEach(k => { avg[k] /= len || 1; real[k] /= len || 1; });
  avg.signal = cross ? 1 - unsig / cross : 1; real.signal = 1; real.accident = 1; real.bikeroad = 1; real.traffic = 0;
  let score = 100 * (1 - dw / (len || 1));
  hz.forEach(h => score -= Math.min(12, (h.n * .3 + (S.mode === 'walk' ? h.ped : h.bike) * 2) * .6) * (wOf('accident') / 3));
  score -= unsig * 3 * (wOf('signal') / 3);
  return {es, ns, len, min: Math.max(1, Math.round(t)), score: Math.max(0, Math.min(100, Math.round(score))), avg, real, hz, dark, noSide, unsig, cross, close};
}
const LAMS = [0]; for (let i = 0; i < 22; i++) LAMS.push(.01 * Math.pow(1.7, i));
const safest = () => route(S.sid, S.did, 0);
const fastest = () => route(S.sid, S.did, 1e4);
function bestBy(targetMin) { const dep = toMin(S.dep); for (const l of LAMS) { const r = route(S.sid, S.did, l); if (r && dep + r.min <= targetMin) return r; } return null; }

/* ===== 地図 ===== */
const map = L.map('map', {zoomControl: false, zoomSnap: .25, zoomDelta: .5, minZoom: 5, maxZoom: 19}).setView([35.12, 138.87], 14);
L.tileLayer('https://cyberjapandata.gsi.go.jp/xyz/pale/{z}/{x}/{y}.png', {maxNativeZoom: 18, maxZoom: 19, attribution: '<a href="https://maps.gsi.go.jp/development/ichiran.html" target="_blank" rel="noopener">地理院タイル</a>'}).addTo(map);
map.attributionControl.setPrefix(false);
map.attributionControl.addAttribution('道路: © <a href="https://www.openstreetmap.org/copyright" target="_blank" rel="noopener">OpenStreetMap contributors</a>｜事故: 警察庁「交通事故統計情報のオープンデータ」を加工｜道幅: 国交省「道路交通センサス」を加工｜<a href="https://github.com/maki235719/anshin-route" target="_blank" rel="noopener">ソースコード（AGPL-3.0）</a>');
const rend = L.canvas({padding: .5});
const routeG = L.layerGroup().addTo(map), pinG = L.layerGroup().addTo(map), hazG = L.layerGroup().addTo(map), areaG = L.layerGroup().addTo(map);
const pinSvg = c => '<svg width="34" height="44" viewBox="0 0 34 44" aria-hidden="true"><path d="M17 2C9 2 3 8 3 16c0 11 14 25 14 25s14-14 14-25C31 8 25 2 17 2z" fill="' + c + '" stroke="#fff" stroke-width="3"/><circle cx="17" cy="16" r="5.5" fill="#fff"/></svg>';
const destIcon = L.divIcon({className: '', html: pinSvg('#D93025'), iconSize: [34, 44], iconAnchor: [17, 42]});
const pickIcon = L.divIcon({className: '', html: pinSvg('#5F6368'), iconSize: [34, 44], iconAnchor: [17, 42]});
const dotIcon = L.divIcon({className: '', html: '<svg width="24" height="24" viewBox="0 0 24 24" aria-hidden="true"><circle cx="12" cy="12" r="10" fill="#1A73E8" stroke="#fff" stroke-width="3.5"/></svg>', iconSize: [24, 24], iconAnchor: [12, 12]});
const hazIcon = L.divIcon({className: '', html: '<svg width="26" height="26" viewBox="0 0 26 26" role="img" aria-label="事故の多い交差点"><circle cx="13" cy="13" r="11" fill="#C2410C" stroke="#fff" stroke-width="2.5"/><path d="M13 7v7" stroke="#fff" stroke-width="2.6" stroke-linecap="round"/><circle cx="13" cy="18.2" r="1.6" fill="#fff"/></svg>', iconSize: [26, 26], iconAnchor: [13, 13]});
function pts(r) { const out = []; let cur = r.ns[0]; r.es.forEach(e => { const g = e.a === cur ? e.g : e.g.slice().reverse(); g.forEach((p, i) => { if (i || !out.length) out.push(p); }); cur = e.a === cur ? e.b : e.a; }); return out; }
const cache = {};
function drawHaz() { hazG.clearLayers(); HOT.forEach(h => { const n = NODES[h.i]; L.marker([n.la, n.lo], {icon: hazIcon, title: h.name, alt: h.name, zIndexOffset: 500}).on('click', ev => { L.DomEvent.stopPropagation(ev); openSpot(h); }).addTo(hazG); }); }
function drawRoute() {
  routeG.clearLayers(); pinG.clearLayers();
  const line = (r, color, op) => { if (!r) return; const p = pts(r); L.polyline(p, {renderer: rend, color: '#fff', weight: 11, opacity: op, interactive: false, lineJoin: 'round', lineCap: 'round'}).addTo(routeG); L.polyline(p, {renderer: rend, color, weight: 7, opacity: op, interactive: false, lineJoin: 'round', lineCap: 'round'}).addTo(routeG); };
  if (S.screen === 'route' || (S.screen === 'navi' && !S.goalStart)) line(cache.safe, '#0F766E', 1);
  if (S.screen === 'goal') { line(cache.safe, '#0F766E', .35); line(cache.goal, '#1D4ED8', 1); }
  if (S.screen === 'navi' && S.goalStart) line(cache.goal, '#1D4ED8', 1);
  if (S.screen === 'navi') {
    const p = S.gps || (() => { const n = NODES[cache.steps[S.step].node]; return {la: n.la, lo: n.lo}; })();
    L.marker([p.la, p.lo], {icon: dotIcon, interactive: false, zIndexOffset: 900}).addTo(pinG);
  } else if (S.start) L.marker([S.start.la, S.start.lo], {icon: dotIcon, interactive: false, zIndexOffset: 800}).addTo(pinG);
  if (S.dest) L.marker([S.dest.la, S.dest.lo], {icon: destIcon, interactive: false, zIndexOffset: 850}).addTo(pinG);
  if (S.pick && S.screen === 'pick') L.marker([S.pick.la, S.pick.lo], {icon: pickIcon, interactive: false, zIndexOffset: 860}).addTo(pinG);
}
function fitLL(lls) {
  if (!lls.length) return;
  const H = $('map').offsetHeight || innerHeight; const sh = Math.min($('sheet').offsetHeight, H * .5), top = Math.min($('top').offsetHeight, H * .25);
  map.fitBounds(L.latLngBounds(lls), {paddingTopLeft: [24, top + 16], paddingBottomRight: [24, sh + 16], maxZoom: 17, animate: !reduced()});
}
const fitRoute = r => fitLL(pts(r));
function nearestNode(la, lo, maxM) {
  if (!G) return null; const [x, y] = G.xy(la, lo); let best = null, bd = Infinity;
  NODES.forEach((n, i) => { if (!n.adj.some(ei => canUse(EDGES[ei]))) return; const d = Math.hypot(n.x - x, n.y - y); if (d < bd) { bd = d; best = i; } });
  return bd <= maxM ? best : null;
}
map.on('click', async e => {
  if (S.screen === 'navi' || S.screen === 'loading') return;
  const p = {la: e.latlng.lat, lo: e.latlng.lng, name: '地図で選んだ地点'};
  if (S.searchFor === 'start') { S.start = p; setSearchFor('dest'); go('place'); nameIt(p); return; }
  S.pick = p; S.screen = 'pick'; render(); nameIt(p);
});
async function nameIt(p) { const r = await Engine.reverse(p.la, p.lo); if (r && r.lv01Nm && r.lv01Nm !== '－') { p.name = r.lv01Nm + '付近'; render(); } }

/* ===== データの読み込み ===== */
let loadedBox = null;
function boxFor(a, b) {
  const d = hav(a, b), m = Math.max(700, d * .25);
  const dla = m / 110540, la0 = (a.la + b.la) / 2, dlo = m / (111320 * Math.cos(la0 * Math.PI / 180));
  return {s: Math.min(a.la, b.la) - dla, n: Math.max(a.la, b.la) + dla, w: Math.min(a.lo, b.lo) - dlo, e: Math.max(a.lo, b.lo) + dlo};
}
const inside = (b, p, m) => p.la > b.s + m && p.la < b.n - m && p.lo > b.w + m * 1.2 && p.lo < b.e - m * 1.2;
let loadMsg = [];
let LS = null, tick = null;
function progress() {
  if (!LS) return {p: 0, eta: null};
  const el = (Date.now() - LS.t0) / 1000;
  if (LS.phase === 'osm') { const f = Math.min(.95, el / LS.osmEst); return {p: f * .55, eta: Math.max(2, LS.osmEst - el) + 1 + LS.flowEst}; }
  if (LS.phase === 'build') return {p: .6, eta: LS.flowEst + 1};
  if (LS.phase === 'flow') { const fe = (Date.now() - LS.ft0) / 1000, fp = Math.max(.02, LS.fp || 0); const rest = fp > .08 ? fe / fp * (1 - fp) : LS.flowEst * (1 - fp); return {p: .62 + .38 * fp, eta: rest + .5}; }
  return {p: 1, eta: 0};
}
function etaText(sec) { if (sec == null) return ''; if (sec > 75) return 'あと1分以上かかりそうです'; if (sec < 4) return 'まもなく出ます'; return 'あと約' + (sec < 15 ? Math.ceil(sec / 5) * 5 : Math.round(sec / 10) * 10) + '秒'; }
function setLoad(i, text) { loadMsg[i] = text; if (S.screen === 'loading') render(); }
async function ensureData() {
  if (G && loadedBox && inside(loadedBox, S.start, .002) && inside(loadedBox, S.dest, .002)) return true;
  const d = hav(S.start, S.dest);
  if (d > 20000) { S.error = '出発地と目的地が' + (d / 1000).toFixed(0) + 'km離れています。徒歩・自転車向けのため、20km以内で選んでください。'; return false; }
  const box = boxFor(S.start, S.dest);
  const area = (box.n - box.s) * 110.54 * (box.e - box.w) * 111.32 * Math.cos(box.s * Math.PI / 180);
  LS = {t0: Date.now(), phase: 'osm', osmEst: Math.min(60, Math.max(6, 4 + area * .9)), flowEst: Math.min(40, 1.5 + area * .35)};
  clearInterval(tick); tick = setInterval(() => { if (S.screen === 'loading') render(); else { clearInterval(tick); tick = null; } }, 1000);
  S.screen = 'loading'; loadMsg = ['道路データを取得しています（OpenStreetMap）', '', '', '']; render();
  try {
    const [osm, acc, r1, r2] = await Promise.all([
      Engine.overpass(box).then(x => { LS.phase = 'build'; setLoad(0, '道路データを取得しました'); return x; }),
      Engine.accidents(box).then(x => { setLoad(1, '事故データ ' + x.length.toLocaleString() + '件を読み込みました'); return x; }),
      Engine.reverse(S.start.la, S.start.lo), Engine.reverse(S.dest.la, S.dest.lo)]);
    const munis = [...new Set([r1, r2].filter(Boolean).map(r => r.muniCd))];
    const cen = munis.length ? await Engine.census(munis[0]) : {};
    if (munis[1] && munis[1].slice(0, 2) !== munis[0].slice(0, 2)) Object.assign(cen, await Engine.census(munis[1]));
    setLoad(2, '道ごとに評価しています'); await new Promise(r => setTimeout(r, 30));
    osm.bbox = box;
    const g = Engine.build(osm, acc, cen, munis, t => setLoad(2, t));
    if (!g.EDGES.length) throw new Error('この範囲に道路データがありません');
    LS.phase = 'flow'; LS.ft0 = Date.now(); LS.fp = 0; LS.flowEst = Math.min(40, 1 + g.LM.length * .12);
    setLoad(3, '人通りを推定しています（主な場所' + g.LM.length + 'か所の間の経路）');
    await Engine.flow(g, (slot, i, n) => { LS.fp = slot === '昼' ? .7 * i / n : .7 + .3 * i / n; setLoad(3, '人通りを推定しています（' + slot + '）'); });
    LS.phase = 'done';
    G = g; NODES = g.NODES; EDGES = g.EDGES; HOT = g.HOT; loadedBox = box;
    areaG.clearLayers(); L.rectangle([[box.s, box.w], [box.n, box.e]], {color: '#0F766E', weight: 1, opacity: .4, fill: false, dashArray: '4 6', interactive: false}).addTo(areaG);
    drawHaz(); S.error = null; return true;
  } catch (e) {
    S.error = 'データを取得できませんでした（' + (e.message || e) + '）。少し待ってからもう一度試してください。'; S.screen = 'place'; return false;
  }
}
async function computeRoute() {
  if (!await ensureData()) { S.screen = 'place'; render(); return false; }
  S.sid = nearestNode(S.start.la, S.start.lo, 400); S.did = nearestNode(S.dest.la, S.dest.lo, 400);
  if (S.sid == null || S.did == null) { S.error = (S.sid == null ? '出発地' : '目的地') + 'の近くに' + (S.mode === 'walk' ? '歩いて' : '自転車で') + '通れる道が見つかりません。'; S.screen = 'place'; render(); return false; }
  compute(); return true;
}
function compute() { if (!G || S.sid == null) return; prepare(); cache.safe = safest(); cache.fast = fastest(); cache.goal = S.target != null ? bestBy(S.target) : null; }

/* ===== 画面 ===== */
const body = $('body'), sheet = $('sheet');
const modeL = () => S.mode === 'bike' ? '自転車' : '徒歩';
const depL = () => S.dep + (isNight() ? '（夜）' : '');
const NOTE = '<div class="note">実際の道路と事故データで計算した試作です。街灯と人通りは推定値で、安全を保証するものではありません。</div>';
function whereRows() { return '<div class="where"><span>出発地</span><b>' + esc(S.start ? S.start.name : '未設定') + '</b><button data-set="start">変更</button>' + (navigator.geolocation && !(S.start && S.start.name === '現在地') ? '<span></span><b></b><button id="useHere">現在地にする</button>' : '') + '<span>目的地</span><b>' + esc(S.dest ? S.dest.name : '未設定') + '</b><button data-set="dest">変更</button></div>' + (S.start && S.dest ? '<button class="link" id="swap">出発地と目的地を入れ替える</button>' : ''); }
function bars(r) {
  const list = CRIT.filter(c => wOf(c.k) > 0 && !(c.k === 'light' && !isNight())).sort((a, b) => wOf(b.k) - wOf(a.k));
  return '<div class="bars">' + list.map(c => { const x = r.avg[c.k], rl = r.real[c.k]; const tag = c.k === 'traffic' ? '推定' : c.k === 'light' ? (rl > .5 ? '' : '推定') : (rl >= .95 ? '' : '実データ' + Math.round(rl * 100) + '%・残りは推定'); return '<div class="bar' + (x < .5 ? ' w' : '') + '"><span>' + c.label + '</span><i><u style="width:' + Math.round(x * 100) + '%"></u></i><b>' + word(x) + '</b>' + (tag ? '<em>' + tag + '</em>' : '') + '</div>'; }).join('') + '</div>';
}
function riskDiff(a, b) {
  const out = [];
  CRIT.forEach(c => { const w = wOf(c.k); if (!w || c.k === 'light' || c.k === 'accident') return; const d = a.avg[c.k] - b.avg[c.k]; if (d >= .08) out.push({w: w * d, t: c.label + 'が「' + word(a.avg[c.k]) + '」から「' + word(b.avg[c.k]) + '」に下がる'}); });
  b.hz.filter(h => !a.hz.includes(h)).forEach(h => out.push({w: 9, t: h.name + 'を通る（3年で事故' + h.n + '件）'}));
  if (isNight() && b.dark - a.dark > 100) out.push({w: 5, t: '暗そうな道が約' + Math.round((b.dark - a.dark) / 50) * 50 + 'm増える（推定）'});
  if (b.close - a.close > 100) out.push({w: 6, t: '車との距離が近い道が約' + Math.round((b.close - a.close) / 50) * 50 + 'm増える'});
  if (S.mode === 'walk' && b.noSide - a.noSide > 100) out.push({w: 4, t: '歩道のない道が約' + Math.round((b.noSide - a.noSide) / 50) * 50 + 'm増える'});
  if (b.unsig > a.unsig) out.push({w: 3, t: '信号のない場所で大きな道を渡る・出るのが' + (b.unsig - a.unsig) + 'か所増える'});
  return out.sort((x, y) => y.w - x.w).map(x => x.t);
}
function render() {
  $('mWalk').setAttribute('aria-pressed', S.mode === 'walk'); $('mBike').setAttribute('aria-pressed', S.mode === 'bike');
  $('depBtn').textContent = '出発 ' + depL(); $('dep').value = S.dep; document.querySelectorAll('[data-t]').forEach(b => b.setAttribute('aria-pressed', b.dataset.t === S.dep));
  syncInputs();
  const navi = S.screen === 'navi'; $('top').hidden = navi; $('step').hidden = !navi;
  sheet.classList.remove('min');
  let h = '';
  if (S.screen === 'loading') { const pr = progress(); h = '<h2>ルートを準備しています</h2><div class="prog" role="progressbar" aria-valuemin="0" aria-valuemax="100" aria-valuenow="' + Math.round(pr.p * 100) + '" aria-label="ルート検索の進み具合"><u style="width:' + Math.round(pr.p * 100) + '%"></u></div><div class="eta">' + etaText(pr.eta) + '</div><div class="loadsteps">' + loadMsg.filter(Boolean).map((t, i, a) => '<div' + (i === a.length - 1 ? ' class="on"' : '') + '>' + esc(t) + '</div>').join('') + '</div><div class="sub" style="font-size:12px">時間は目安です。道路データを取るサイトが混んでいると、長くかかることがあります。</div>'; }
  if (S.screen === 'place') {
    h = (S.dest ? '<h2>' + esc(S.dest.name) + '</h2><div class="sub">' + modeL() + '・' + depL() + '出発</div>' : '<h2>どこへ行きますか？</h2><div class="sub">上で住所や施設名を検索するか、地図をタップしてください。</div>')
      + (S.error ? '<div class="warnbox">' + esc(S.error) + '</div>' : '') + (S.hereMsg ? '<div class="sub">' + esc(S.hereMsg) + '</div>' : '') + whereRows()
      + (S.start && S.dest ? '<button class="btn" id="goRoute">安全なルートを出す</button>' : '') + '<div class="sub" style="font-size:12px">地図をタップしても、出発地や目的地にできます。</div><button class="link" id="openData">使っているデータについて</button>' + NOTE;
  }
  if (S.screen === 'pick') h = '<h2>' + esc(S.pick.name) + '</h2><div class="sub">地図で選んだ地点です。</div><div class="row2"><button class="btn" id="pDest">目的地にする</button><button class="btn2" id="pStart">ここから出発</button></div><button class="link" id="pCancel">やめる</button>';
  if (S.screen === 'route') {
    const r = cache.safe;
    if (!r) h = '<h2>ルートが見つかりません</h2><div class="sub">' + modeL() + 'で通れる道がつながっていない可能性があります。</div><button class="btn2" id="back">戻る</button>';
    else {
      const av = cache.fast ? cache.fast.hz.filter(z => !r.hz.includes(z)) : [];
      h = '<div class="head"><div><div class="sub">いちばん安全なルート・' + modeL() + '</div><div style="display:flex;align-items:baseline;gap:8px;flex-wrap:wrap"><span class="big">' + r.min + '分</span><span class="sub">' + fmt(toMin(S.dep) + r.min) + ' 到着予定・' + (r.len / 1000).toFixed(1) + 'km</span></div></div><div class="score"><span>安心スコア</span><b>' + r.score + '</b></div></div>'
        + '<div class="row2"><button class="btn" id="goNavi">案内を始める</button><button class="btn2" id="goGoal">間に合わない？</button></div>'
        + '<button class="link" id="toggleDetail" aria-expanded="' + S.detail + '">' + (S.detail ? '詳しい内容をたたむ' : '詳しく見る（避けた交差点・項目ごとの評価）') + '</button>'
        + (S.detail ? (av.length ? '<div class="avoid">避けた事故の多い交差点：' + av.slice(0, 3).map(z => esc(z.name)).join('、') + (av.length > 3 ? ' ほか' + (av.length - 3) + 'か所' : '') + '</div>' : '')
          + (r.hz.length ? '<div class="risk">このルートで通る事故の多い交差点：' + r.hz.map(z => esc(z.name)).join('、') + '</div>' : '')
          + whereRows() + '<h3>' + modeL() + 'で見る項目（重い順）</h3>' + bars(r)
          + '<button class="link" id="openCrit">評価のしかた・重みを変える</button><button class="link" id="openData">使っているデータについて</button>' + NOTE : '');
    }
  }
  if (S.screen === 'goal') {
    const safe = cache.safe, dep = toMin(S.dep), sa = dep + safe.min, fa = dep + (cache.fast ? cache.fast.min : safe.min);
    const opts = [...new Set([sa - 2, Math.round((sa + fa) / 2), fa, fa - 3])].filter(t => t > dep).sort((a, b) => b - a).slice(0, 4);
    h = '<h2>何時までに着きたいですか？</h2><div class="sub">いちばん安全なルートは' + fmt(sa) + '着です。</div><div class="goals">' + opts.map(t => '<button data-goal="' + t + '" aria-pressed="' + (S.target === t) + '">' + fmt(t) + '</button>').join('') + '</div><div class="tin"><label for="tgt">ほかの時刻</label><input type="time" id="tgt"></div>';
    if (S.target != null) {
      const g = cache.goal;
      if (g) {
        const same = g.ns.join() === safe.ns.join(), risks = riskDiff(safe, g);
        h += '<div class="card"><div style="font-size:12px;font-weight:700;color:var(--blueInk)">' + fmt(S.target) + 'までに着く中で、いちばん安全なルート</div><div class="head"><span class="big" style="font-size:22px">' + g.min + '分・' + fmt(dep + g.min) + '着</span><div class="score blue"><span>安心スコア</span><b>' + g.score + '</b></div></div>'
          + (same ? '<div class="risk">安全なルートのままで間に合います。</div>' : '<div style="font-size:12px;font-weight:700;color:var(--warnInk)">安全なルートより増えるリスク</div><ul>' + (risks.length ? risks.slice(0, 4).map(t => '<li>' + esc(t) + '</li>').join('') : '<li>大きな違いはありません</li>') + '</ul>') + '</div><button class="btn blue" id="goNaviGoal">このルートで案内を始める</button>';
      } else { const f = cache.fast; h += '<div class="warnbox">' + fmt(S.target) + 'までに着くルートはありません。' + (f ? 'いちばん早くても' + fmt(dep + f.min) + '着です。' : '') + '出発を早めるか、時刻を遅らせてください。</div>'; }
    }
    h += '<button class="link" id="goRoute">いちばん安全なルートに戻す</button>' + NOTE;
  }
  if (navi) {
    const r = S.goalStart ? cache.goal : cache.safe, st = cache.steps[S.step];
    const left = cache.steps.slice(S.step).reduce((a, s) => a + s.d, 0);
    $('step').className = 'step' + (st.warn ? ' w' : '');
    $('step').innerHTML = '<small>案内 ' + (S.step + 1) + ' / ' + cache.steps.length + (st.d ? '・次まで約' + Math.max(10, Math.round(st.d / 10) * 10) + 'm' : '') + '</small><b>' + esc(st.text) + '</b>' + (st.haz ? '<button id="whyHaz">理由を見る</button>' : '');
    h = '<div class="head"><div><h3>' + (S.goalStart ? '時間内のルート' : 'いちばん安全なルート') + '・' + modeL() + '</h3><div class="sub">残り約' + (left / 1000).toFixed(1) + 'km・' + fmt(toMin(S.dep) + r.min) + ' 到着予定</div></div><div class="score' + (S.goalStart ? ' blue' : '') + '"><span>安心スコア</span><b>' + r.score + '</b></div></div><div class="row2"><button class="btn2" id="prevStep"' + (S.step ? '' : ' disabled') + '>前の案内</button><button class="btn" id="nextStep">' + (S.step < cache.steps.length - 1 ? '次の案内へ' : '最初から') + '</button></div><button class="btn2" id="endNavi">案内を終了</button><div class="note">' + (S.gps ? '現在地に合わせて案内が進みます。' : '現在地が使えないときは「次の案内へ」で進めます。') + '</div>';
  }
  body.innerHTML = h; bindSheet(); drawRoute();
}
function buildSteps(r) {
  const steps = []; const kx = 111320 * Math.cos(NODES[r.ns[0]].la * Math.PI / 180), ky = 110540;
  const bear = (a, b) => Math.atan2((b[1] - a[1]) * kx, (b[0] - a[0]) * ky) * 180 / Math.PI;
  const geo = (e, from) => e.a === from ? e.g : e.g.slice().reverse();
  const dirName = d => ['北', '北東', '東', '南東', '南', '南西', '西', '北西'][Math.round(((d + 360) % 360) / 45) % 8];
  const GEN = {'住宅街の道': 1, '細い道': 1, '道': 1, '通り': 1, '国道': 1};
  const label = e => GEN[e.n] ? '' : e.n;
  const into = e => label(e) ? label(e) + 'へ' : (e.c === 'foot' ? '歩行者用の道へ' : e.c === 'steps' ? '階段へ' : '');
  const warned = new Set(); let acc = 0, cur = r.ns[0];
  const g0 = geo(r.es[0], cur); steps.push({node: cur, text: (label(r.es[0]) || '道') + 'を' + dirName(bear(g0[0], g0[Math.min(2, g0.length - 1)])) + 'へ進みます', d: 0});
  for (let i = 0; i < r.es.length; i++) {
    const e = r.es[i], g = geo(e, cur), v = e.a === cur ? e.b : e.a; acc += e.L;
    if (i === r.es.length - 1) break;
    const nx = r.es[i + 1], g2 = geo(nx, v), n = NODES[v];
    const turn = ((bear(g2[0], g2[Math.min(1, g2.length - 1)]) - bear(g[Math.max(0, g.length - 2)], g[g.length - 1]) + 540) % 360) - 180;
    const sig = n.sig ? '（信号あり）' : ''; let txt = null;
    const sameRoad = label(nx) && label(nx) === label(e);
    if (Math.abs(turn) > 40 && !(sameRoad && Math.abs(turn) < 70)) txt = (turn > 0 ? '右' : '左') + 'に曲がって' + (into(nx) || '進みます') + sig;
    else if (label(nx) && label(nx) !== label(e) && (nx.major || e.major || nx.c === 'cycle')) txt = 'そのまま進んで' + label(nx) + 'へ' + sig;
    else if (n.major && !e.major && !nx.major && n.sig) txt = '信号で大きな道を渡って直進';
    else if (n.major && !e.major && !nx.major && !n.sig) txt = '大きな道を渡ります。信号がないので車に注意';
    let haz = null;
    if (n.hot && !warned.has(n.hot)) { warned.add(n.hot); haz = n.hot; txt = (txt ? txt + '。' : '') + '注意：' + n.hot.name + '（3年で事故' + n.hot.n + '件）'; }
    if (txt) {
      const prev = steps[steps.length - 1];
      if (acc < 30 && steps.length > 1 && !prev.haz && !prev.text.includes('続けて')) { prev.text += '。続けて' + txt; prev.haz = haz; prev.warn = prev.warn || !!haz || txt.includes('信号がない'); }
      else { prev.d = acc; acc = 0; steps.push({node: v, text: txt, warn: !!haz || txt.includes('信号がない'), haz, d: 0}); }
    }
    cur = v;
  }
  steps[steps.length - 1].d = acc;
  steps.push({node: r.ns[r.ns.length - 1], text: '目的地の' + S.dest.name + 'に到着です', d: 0});
  return steps;
}
async function go(screen) {
  if (screen === 'route') { S.detail = false; S.target = null; const ok = await computeRoute(); if (!ok) return; S.screen = 'route'; render(); if (cache.safe) fitRoute(cache.safe); return; }
  S.screen = screen; if (screen !== 'goal') S.target = null; render();
  if (screen === 'place') fitLL([S.start, S.dest].filter(Boolean).map(p => [p.la, p.lo]));
}
let watchId = null;
function startNavi(goal) {
  S.goalStart = goal; const r = goal ? cache.goal : cache.safe; if (!r) return;
  cache.steps = buildSteps(r); S.step = 0; S.screen = 'navi'; render(); focusStep();
  if (navigator.geolocation && watchId == null) watchId = navigator.geolocation.watchPosition(pos => {
    if (S.screen !== 'navi') return; S.gps = {la: pos.coords.latitude, lo: pos.coords.longitude};
    const nx = cache.steps[S.step + 1]; if (nx) { const n = NODES[nx.node]; if (hav(S.gps, {la: n.la, lo: n.lo}) < 25) { S.step++; } }
    render();
  }, () => {}, {enableHighAccuracy: true, maximumAge: 3000});
}
function stopWatch() { if (watchId != null) { navigator.geolocation.clearWatch(watchId); watchId = null; } S.gps = null; }
function focusStep() { const p = S.gps || (() => { const n = NODES[cache.steps[S.step].node]; return {la: n.la, lo: n.lo}; })(); map.setView([p.la, p.lo], Math.max(map.getZoom(), 17), {animate: !reduced()}); }
function on(id, f) { const el = $(id); if (el) el.onclick = f; }
function bindSheet() {
  on('goRoute', () => go('route')); on('back', () => go('place'));
  on('goGoal', () => { S.target = null; S.screen = 'goal'; compute(); render(); });
  on('goNavi', () => startNavi(false)); on('goNaviGoal', () => startNavi(true));
  on('openCrit', openCrit); on('openData', openData);
  on('useHere', () => useHere(false));
  on('toggleDetail', () => { S.detail = !S.detail; render(); });
  on('swap', () => { [S.start, S.dest] = [S.dest, S.start]; go(S.screen === 'route' ? 'route' : 'place'); });
  body.querySelectorAll('[data-set]').forEach(b => b.onclick = () => { setSearchFor(b.dataset.set); active.value = ''; active.focus(); showSugg([]); });
  on('pDest', () => { S.dest = S.pick; S.pick = null; go('place'); });
  on('pStart', () => { S.start = S.pick; S.pick = null; go('place'); });
  on('pCancel', () => { S.pick = null; S.screen = 'place'; render(); });
  body.querySelectorAll('[data-goal]').forEach(b => b.onclick = () => { S.target = +b.dataset.goal; compute(); render(); if (cache.goal) fitLL(pts(cache.goal).concat(pts(cache.safe))); });
  const tg = $('tgt'); if (tg) tg.onchange = () => { if (!tg.value) return; let t = toMin(tg.value); const d = toMin(S.dep); if (t < d) t += 1440; S.target = t; compute(); render(); if (cache.goal) fitLL(pts(cache.goal).concat(pts(cache.safe))); };
  on('nextStep', () => { S.step = S.step < cache.steps.length - 1 ? S.step + 1 : 0; render(); focusStep(); });
  on('prevStep', () => { if (S.step) { S.step--; render(); focusStep(); } });
  on('endNavi', () => { stopWatch(); S.screen = 'route'; render(); fitRoute(cache.safe); });
  const wh = $('whyHaz'); if (wh) wh.onclick = () => openSpot(cache.steps[S.step].haz);
}
// 検索（国土地理院の住所検索＋施設名はPhoton/OpenStreetMap）
const q = $('q'), qs = $('qs'), sugg = $('sugg'); let timer = null, seq = 0, lastList = [], active = q;
async function search(t) {
  const near = S.start || S.dest;
  const [a, b] = await Promise.all([Engine.geocode(t).catch(() => []), Engine.places(t, near).catch(() => [])]);
  const seen = new Set(), out = [];
  b.concat(a).forEach(p => { const k = p.name; if (!seen.has(k)) { seen.add(k); out.push(p); } });
  return out.slice(0, 20);
}
function showSugg(list) {
  lastList = list; const t = active.value.trim(); $('qclear').hidden = !q.value.trim();
  const forStart = active === qs;
  let h = forStart ? '<div class="forstart">出発地を選んでいます</div>' : '<div class="forstart">目的地を選んでいます</div>';
  if (forStart && navigator.geolocation) h += '<button data-here="1"><svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" aria-hidden="true"><circle cx="12" cy="12" r="4"/><path d="M12 2v3M12 19v3M2 12h3M19 12h3"/></svg><span>現在地</span></button>';
  h += list.length ? list.map((p, i) => '<button data-p="' + i + '"><svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" aria-hidden="true"><path d="M12 21s-7-7-7-12a7 7 0 0 1 14 0c0 5-7 12-7 12z"/><circle cx="12" cy="9" r="2.5"/></svg><span>' + esc(p.name) + (p.sub ? ' <small>' + esc(p.sub) + '</small>' : '') + '</span></button>').join('') : (t.length >= 2 ? '<button disabled>見つかりません。地図をタップしても選べます</button>' : '<button disabled>住所や地名を2文字以上入れてください（例：沼津市大岡、沼津駅）</button>');
  sugg.innerHTML = h; sugg.hidden = false;
  sugg.querySelectorAll('[data-p]').forEach(b => b.onclick = () => choose(lastList[+b.dataset.p]));
  const here = sugg.querySelector('[data-here]'); if (here) here.onclick = () => useHere(false);
}
function choose(p) {
  const pt = {la: p.la, lo: p.lo, name: p.name.slice(0, 40)};
  if (active === qs) S.start = pt; else S.dest = pt;
  q.value = ''; qs.value = ''; sugg.hidden = true; $('qclear').hidden = true; active.blur(); S.error = null; syncInputs(); go('place');
}
function syncInputs() { qs.placeholder = '出発地：' + (S.start ? S.start.name : '未設定（住所・地名で検索）'); q.placeholder = S.dest ? '目的地：' + S.dest.name : '目的地を住所や地名で検索'; }
function setSearchFor(w) { S.searchFor = w; active = w === 'start' ? qs : q; }
[q, qs].forEach(inp => {
  inp.addEventListener('focus', () => { active = inp; S.searchFor = inp === qs ? 'start' : 'dest'; showSugg(inp.value.trim().length >= 2 ? lastList : []); });
  inp.addEventListener('input', () => {
    active = inp; clearTimeout(timer); const t = inp.value.trim(); $('qclear').hidden = !q.value.trim();
    if (t.length < 2) { showSugg([]); return; }
    timer = setTimeout(async () => { const my = ++seq; try { const res = await search(t); if (my === seq) showSugg(res); } catch (e) { if (my === seq) { sugg.innerHTML = '<button disabled>検索につながりませんでした</button>'; sugg.hidden = false; } } }, 350);
  });
  inp.addEventListener('keydown', e => { if (e.key === 'Escape') { sugg.hidden = true; inp.blur(); } if (e.key === 'Enter') { const b = sugg.querySelector('[data-p]'); if (b) b.click(); } });
});
$('qclear').onclick = () => { q.value = ''; active = q; showSugg([]); q.focus(); };
$('qsHere').onclick = () => useHere(false);
document.addEventListener('pointerdown', e => { if (!e.target.closest('.top') && !e.target.closest('[data-set]')) { sugg.hidden = true; if (S.searchFor === 'start' && !e.target.closest('#map')) setSearchFor('dest'); } });
function refresh() { compute(); if (S.screen === 'navi') { stopWatch(); S.screen = 'route'; } render(); if (S.screen === 'route' && cache.safe) fitRoute(cache.safe); }
$('mWalk').onclick = () => { S.mode = 'walk'; S.target = null; if (G && S.sid != null) { S.sid = nearestNode(S.start.la, S.start.lo, 400); S.did = nearestNode(S.dest.la, S.dest.lo, 400); } refresh(); };
$('mBike').onclick = () => { S.mode = 'bike'; S.target = null; if (G && S.sid != null) { S.sid = nearestNode(S.start.la, S.start.lo, 400); S.did = nearestNode(S.dest.la, S.dest.lo, 400); } refresh(); };
$('depBtn').onclick = () => { const tb = $('timebox'); tb.hidden = !tb.hidden; $('depBtn').setAttribute('aria-expanded', !tb.hidden); };
$('dep').onchange = () => { if ($('dep').value) { S.dep = $('dep').value; S.target = null; $('timebox').hidden = true; $('depBtn').setAttribute('aria-expanded', 'false'); refresh(); } };
document.querySelectorAll('[data-t]').forEach(b => b.onclick = () => { let t = b.dataset.t; if (t === 'now') { const d = new Date(); t = String(d.getHours()).padStart(2, '0') + ':' + String(d.getMinutes()).padStart(2, '0'); } S.dep = t; S.target = null; $('timebox').hidden = true; $('depBtn').setAttribute('aria-expanded', 'false'); refresh(); });
$('grab').onclick = () => sheet.classList.toggle('min');
// 別画面
const modal = $('modal'), mbody = $('mbody'); let lastFocus = null, critOpen = false;
function openModal(t, html) { lastFocus = document.activeElement; $('mtitle').textContent = t; mbody.innerHTML = html; modal.hidden = false; $('mclose').focus(); }
$('mclose').onclick = () => { modal.hidden = true; if (lastFocus) lastFocus.focus(); if (critOpen) { critOpen = false; refresh(); } };
document.addEventListener('keydown', e => { if (e.key === 'Escape' && !modal.hidden) $('mclose').click(); });
function openCrit() {
  critOpen = true;
  const opt = v => [3, 2, 1, 0].map(n => '<option value="' + n + '"' + (n === v ? ' selected' : '') + '>' + WNAME[n] + '</option>').join('');
  openModal('評価のしかた', '<h1>同じ道でも、移動手段と時間帯で評価が変わります</h1><p class="sub">道を区間ごとに9項目で見て、移動手段ごとの重みで安心スコアを出します。いちばん安全なルートは、スコアの高い道を選び、事故の多い交差点と、信号のない場所で大きな道を渡ることを避けるように探します。街灯は夜（17:00〜6:30）だけ数えます。舗装状態と信号の種類は、班の判断で外しています。</p><table><thead><tr><th scope="col" style="width:50%">項目</th><th scope="col">徒歩</th><th scope="col">自転車</th></tr></thead><tbody>' + CRIT.map(c => '<tr><th scope="row" style="font-weight:500">' + c.full + '</th><td><select data-k="' + c.k + '" data-m="walk" aria-label="' + c.label + '・徒歩の重み">' + opt(W[c.k].walk) + '</select></td><td><select data-k="' + c.k + '" data-m="bike" aria-label="' + c.label + '・自転車の重み">' + opt(W[c.k].bike) + '</select></td></tr>').join('') + '</tbody></table><p class="sub" style="font-size:12px">重みを変えると、閉じたときにルートとスコアを計算し直します。この端末のブラウザにだけ保存されます。</p><button class="btn2" id="wReset">初期の重みに戻す</button><div class="panel"><h3>自転車レーンと自転車専用道路の違い</h3><ul><li>自転車レーン：車道に青い線などで区切ってある部分</li><li>自転車専用道路：車道と分かれた、自転車だけが通る道</li></ul></div>');
  mbody.querySelectorAll('select').forEach(s => s.onchange = () => { W[s.dataset.k][s.dataset.m] = +s.value; try { localStorage.setItem(WKEY, JSON.stringify(W)); } catch (e) {} });
  $('wReset').onclick = () => { W = JSON.parse(JSON.stringify(DEF)); try { localStorage.removeItem(WKEY); } catch (e) {} openCrit(); };
}
function openData() {
  const m = G ? G.meta : null;
  openModal('使っているデータ', '<h1>出発地と目的地の周りのデータを、その場で取って計算します</h1><p class="sub">ルートを出すたびに、2地点の周りの道路データを取得し、事故・道幅のデータと組み合わせて道ごとに評価します。' + (m ? '直近の計算では、道' + m.edges.toLocaleString() + '区間、事故' + m.acc.toLocaleString() + '件（うち道に結びつけたもの' + m.snapped.toLocaleString() + '件）、信号' + m.sigs + 'か所を使いました。' : '') + '</p><table><thead><tr><th scope="col" style="width:34%">項目</th><th scope="col">データ</th></tr></thead><tbody>'
    + '<tr><th scope="row" style="font-weight:500">背景の地図</th><td>国土地理院 地理院タイル（淡色地図）</td></tr>'
    + '<tr><th scope="row" style="font-weight:500">道路網・信号</th><td>OpenStreetMap（Overpass APIで取得）</td></tr>'
    + '<tr><th scope="row" style="font-weight:500">住所検索</th><td>国土地理院 住所検索・逆ジオコーダ</td></tr>'
    + '<tr><th scope="row" style="font-weight:500">事故</th><td>警察庁 交通事故統計オープンデータ 2023〜2025年（全国の人身事故88.6万件を約10km四方の区画に分けて保存）</td></tr>'
    + '<tr><th scope="row" style="font-weight:500">道幅・歩道・交通量</th><td>国交省 令和3年度道路交通センサス（国道・都道府県道）とOSM。市町村道は道の種類から推定</td></tr>'
    + '<tr><th scope="row" style="font-weight:500">車との距離</th><td>歩道の幅、車道から車線分を引いた余白、交通量から計算。制限速度は使っていません</td></tr>'
    + '<tr><th scope="row" style="font-weight:500">人通り</th><td>駅・学校・店などどうしを結ぶ上位の経路が、それぞれの道を何本通るかから推定。夜は駅・店・病院だけで数え直し</td></tr>'
    + '<tr><th scope="row" style="font-weight:500">街灯</th><td>OSMの登録がほぼないため、道の種類から推定</td></tr>'
    + '<tr><th scope="row" style="font-weight:500">ソースコード</th><td><a href="https://github.com/maki235719/anshin-route" target="_blank" rel="noopener">GitHub</a>で公開（AGPL-3.0）</td></tr>'
    + '</tbody></table><div class="panel"><h3>この試作でわかること・わからないこと</h3><ul><li>わかる：実際の道の上で、事故・歩道・車との距離などを重みづけすると、最短とは違う安全寄りのルートが出せるか</li><li>わからない：人通りや街灯の本当の量。市町村道の歩道と幅（センサスにない）</li><li>出発地と目的地は20km以内にしてください</li></ul></div>');
}
function openSpot(h) {
  if (!h) return;
  const types = Object.entries(h.type).map(([k, v]) => k + ' ' + v + '件').join('、');
  const yrs = Object.entries(h.yr).sort().map(([y, v]) => y + '年 ' + v + '件').join('、');
  const f = ['3年間（2023〜2025年）の人身事故が' + h.n + '件あります'];
  if (h.bike) f.push('うち自転車が関わる事故が' + h.bike + '件あります'); if (h.ped) f.push('うち歩行者が関わる事故が' + h.ped + '件あります');
  if (h.night) f.push('夜の事故が' + h.night + '件あります'); if (h.dead) f.push('亡くなった方が出た事故が' + h.dead + '件あります'); if (h.sepnone) f.push('歩道と車道の区分がない場所での事故が' + h.sepnone + '件あります');
  openModal('事故の多い交差点', '<span class="badge">事故の多い交差点</span><h1>' + esc(h.name) + '</h1><p class="sub">' + (h.named ? '交差点名はOpenStreetMapの信号の名前です。' : '近くの道の名前で表しています。') + '</p><div class="panel"><h3>データからわかること</h3><ul>' + f.map(t => '<li>' + esc(t) + '</li>').join('') + '</ul></div><table><tbody><tr><th scope="row" style="width:34%;font-weight:500">事故の種類</th><td>' + esc(types) + '</td></tr><tr><th scope="row" style="font-weight:500">年ごと</th><td>' + esc(yrs) + '</td></tr></tbody></table><div class="panel"><h3>データの出どころ</h3><p class="sub">警察庁 交通事故統計オープンデータ（2023〜2025年）。交差点から30m以内の交差点事故を、この交差点の件数として数えています。物損事故は含みません。</p></div>');
}
const LOCKEY = 'anshin-loc-asked';
const DENIED_HELP = '<div class="panel"><h3>位置情報を許可する方法（iPhone）</h3><ul><li>Safari：アドレスバー左の「ぁあ」→「Webサイトの設定」→「位置情報」を「許可」または「確認」にする</li><li>それでも出ないとき：「設定」→「プライバシーとセキュリティ」→「位置情報サービス」→「Safariのサイト」を「使用中のみ」にする</li><li>Chromeを使っているとき：「設定」→「Chrome」→「位置情報」を「使用中のみ」にする</li></ul><p class="sub">許可したら、ページを開き直してください。</p></div>';
function askLocation(denied) {
  openModal('現在地の利用', '<h1>現在地を出発地に使います</h1><p>いまいる場所から、いちばん安全なルートを出すために使います。現在地の座標は、周りの道路データや住所を取るために、地図データのサイト（OpenStreetMap、国土地理院）に送られます。このアプリが保存することはありません。</p>' + (denied ? '<div class="warnbox">位置情報が許可されていないため、現在地を取得できませんでした。</div>' + DENIED_HELP : '<button class="btn" id="locYes">現在地を使う</button>') + '<button class="btn2" id="locNo">' + (denied ? '閉じる' : 'あとで（住所で入れる）') + '</button>');
  const y = $('locYes'); if (y) y.onclick = () => { try { localStorage.setItem(LOCKEY, '1'); } catch (e) {} $('mclose').click(); useHere(false); };
  $('locNo').onclick = () => { try { localStorage.setItem(LOCKEY, '1'); } catch (e) {} $('mclose').click(); };
}
async function initLocation() {
  if (!navigator.geolocation) return;
  let state = 'prompt';
  try { if (navigator.permissions) state = (await navigator.permissions.query({name: 'geolocation'})).state; } catch (e) {}
  if (state === 'granted') { useHere(true); return; }
  let asked = null; try { asked = localStorage.getItem(LOCKEY); } catch (e) {}
  if (state === 'denied') { if (!asked) askLocation(true); return; }
  askLocation(false);
}
function useHere(auto) {
  if (!navigator.geolocation) return;
  if (!auto) { S.error = null; S.hereMsg = '現在地を取得しています…'; render(); }
  navigator.geolocation.getCurrentPosition(pos => {
    S.start = {la: pos.coords.latitude, lo: pos.coords.longitude, name: '現在地'}; S.hereMsg = null;
    if (S.dest && hav(S.start, S.dest) > 20000) S.dest = null;
    if (S.screen === 'route' || S.screen === 'goal') { go('route'); return; }
    if (S.screen === 'place') { render(); fitLL([S.start, S.dest].filter(Boolean).map(p => [p.la, p.lo])); }
  }, err => { S.hereMsg = null; if (!auto) { if (err && err.code === 1) askLocation(true); else S.error = '現在地を取得できませんでした。電波のよい場所でもう一度試すか、住所で入れてください。'; } render(); }, {enableHighAccuracy: true, timeout: 12000, maximumAge: 60000});
}
render(); fitLL([[S.start.la, S.start.lo], [S.dest.la, S.dest.lo]]); initLocation();
window.__anshin = {S, route, buildSteps, get G() { return G; }, computeRoute, cache};
}
