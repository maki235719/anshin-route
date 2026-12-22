/* 安心ルート（仮） エンジン：道路データの取得・評価・経路探索
   データ: OpenStreetMap (Overpass API) / 警察庁 交通事故統計オープンデータ / 国交省 道路交通センサス / 国土地理院 */
'use strict';
const Engine = (() => {
  const OVERPASS = ['https://overpass-api.de/api/interpreter', 'https://overpass.kumi.systems/api/interpreter'];
  const HW = 'trunk|trunk_link|primary|primary_link|secondary|secondary_link|tertiary|tertiary_link|unclassified|residential|living_street|service|pedestrian|footway|path|cycleway|steps|track|road';
  const CLS = {trunk:'trunk',trunk_link:'trunk',primary:'primary',primary_link:'primary',secondary:'secondary',secondary_link:'secondary',tertiary:'tertiary',tertiary_link:'tertiary',unclassified:'minor',road:'minor',residential:'res',living_street:'res',service:'service',track:'service',pedestrian:'foot',footway:'foot',path:'foot',steps:'steps',cycleway:'cycle'};
  const DEF_W = {trunk:12,primary:9,secondary:7,tertiary:6,minor:4.5,res:4,service:3.5};
  const DEF_SW = {trunk:2.5,primary:2.0,secondary:1.5,tertiary:1.0};
  const DEF_LN = {trunk:4,primary:2,secondary:2,tertiary:2};
  const DEF_VOL = {trunk:30000,primary:12000,secondary:8000,tertiary:4000,minor:1500,res:600,service:200};
  const LIGHT = {trunk:.85,primary:.85,secondary:.75,tertiary:.6,minor:.4,res:.45,service:.35,foot:.4,steps:.4,cycle:.35};
  const GENERIC = {res:'住宅街の道',minor:'細い道',service:'細い道',foot:'歩行者用の道',steps:'階段',cycle:'自転車専用道路',tertiary:'通り',secondary:'通り',primary:'通り',trunk:'国道'};
  const CAR_FREE = c => c === 'foot' || c === 'steps' || c === 'cycle';
  const num = v => { const n = parseFloat(String(v == null ? '' : v).replace(/[^0-9.]/g, '')); return isFinite(n) ? n : null; };

  async function fetchJSON(url, opt) { const r = await fetch(url, opt); if (!r.ok) throw new Error(r.status + ' ' + url); return r.json(); }
  async function overpass(b) {
    const bb = `${b.s},${b.w},${b.n},${b.e}`;
    const q = `[out:json][timeout:60];(way["highway"~"^(${HW})$"](${bb}););out body;>;out skel qt;(node["highway"="traffic_signals"](${bb});node["crossing"="traffic_signals"](${bb}););out body qt;(nwr["amenity"~"^(school|college|university|hospital|townhall|library)$"]["name"](${bb});nwr["shop"~"^(supermarket|mall|department_store|convenience)$"]["name"](${bb});nwr["railway"="station"]["name"](${bb}););out center tags qt;`;
    let err;
    for (const u of OVERPASS) {
      try { return await fetchJSON(u, {method: 'POST', body: 'data=' + encodeURIComponent(q), headers: {'Content-Type': 'application/x-www-form-urlencoded'}}); }
      catch (e) { err = e; }
    }
    throw err;
  }
  // 2次メッシュ（約10km四方）
  function mesh2(la, lo) { const p = Math.floor(la * 1.5), r = Math.floor((la * 1.5 - p) * 8), q = Math.floor(lo - 100), s = Math.floor((lo - 100 - q) * 8); return String(p).padStart(2, '0') + String(q).padStart(2, '0') + r + s; }
  async function accidents(b) {
    const codes = new Set();
    for (let la = b.s; la <= b.n + 0.0001; la += 0.04) for (let lo = b.w; lo <= b.e + 0.0001; lo += 0.06) codes.add(mesh2(Math.min(la, b.n), Math.min(lo, b.e)));
    [[b.s, b.w], [b.s, b.e], [b.n, b.w], [b.n, b.e]].forEach(p => codes.add(mesh2(p[0], p[1])));
    const out = [];
    await Promise.all([...codes].map(async c => { try { const d = await fetchJSON('data/acc/' + c + '.json'); d.forEach(a => { if (a[0] >= b.s && a[0] <= b.n && a[1] >= b.w && a[1] <= b.e) out.push(a); }); } catch (e) { /* その区画に事故データなし */ } }));
    return out;
  }
  async function reverse(la, lo) {
    try { const d = await fetchJSON(`https://mreversegeocoder.gsi.go.jp/reverse-geocoder/LonLatToAddress?lat=${la}&lon=${lo}`); return d && d.results ? d.results : null; } catch (e) { return null; }
  }
  async function census(muni) {
    if (!muni) return {};
    try { return await fetchJSON('data/census/' + String(muni).slice(0, 2) + '.json'); } catch (e) { return {}; }
  }
  async function geocode(q) {
    const d = await fetchJSON('https://msearch.gsi.go.jp/address-search/AddressSearch?q=' + encodeURIComponent(q));
    return (d || []).slice(0, 15).map(f => ({name: f.properties.title, la: f.geometry.coordinates[1], lo: f.geometry.coordinates[0]}));
  }

  // 施設名・地名（Photon / OpenStreetMap）
  async function places(q, near) {
    const u = 'https://photon.komoot.io/api/?limit=8&q=' + encodeURIComponent(q) + (near ? '&lat=' + near.la + '&lon=' + near.lo : '') + '&bbox=122,20,154,46';
    const d = await fetchJSON(u);
    return (d.features || []).map(f => { const p = f.properties; const sub = [p.state, p.city || p.county, p.district || p.locality].filter(Boolean).join(' '); return {name: p.name || [p.city, p.street].filter(Boolean).join(' '), sub, la: f.geometry.coordinates[1], lo: f.geometry.coordinates[0]}; }).filter(p => p.name);
  }
  function build(osm, acc, cen, munis, onStep) {
    const la0 = (osm.bbox.s + osm.bbox.n) / 2, lo0 = (osm.bbox.w + osm.bbox.e) / 2;
    const KX = 111320 * Math.cos(la0 * Math.PI / 180), KY = 110540;
    const xy = (la, lo) => [(lo - lo0) * KX, (la - la0) * KY];
    const P = new Map(); const ways = []; const sigs = []; const pois = [];
    for (const el of osm.elements) {
      const t = el.tags || {};
      if (el.type === 'node') {
        if (el.lat != null) P.set(el.id, [el.lat, el.lon]);
        if (t.highway === 'traffic_signals' || t.crossing === 'traffic_signals') sigs.push({la: el.lat, lo: el.lon, name: t.name || null});
      } else if (el.type === 'way' && t.highway && CLS[t.highway] && !el.center) ways.push(el);
      if (t.name && (t.amenity || t.shop || t.railway === 'station')) {
        const c = el.center || (el.lat != null ? {lat: el.lat, lon: el.lon} : null);
        if (c) pois.push({name: t.name, la: c.lat, lo: c.lon, kind: t.railway === 'station' ? 'station' : t.shop || t.amenity});
      }
    }
    // 交差点で分割
    const use = [];
    for (const w of ways) {
      const t = w.tags;
      if ((t.access === 'private' || t.access === 'no') && !(t.foot === 'yes' || t.foot === 'designated')) continue;
      if (t.highway === 'service' && /^(parking_aisle|driveway|drive-through)$/.test(t.service || '')) continue;
      if (t.area === 'yes') continue;
      const nd = w.nodes.filter(n => P.has(n)); if (nd.length >= 2) use.push([w, nd]);
    }
    const cnt = new Map(); const inc = n => cnt.set(n, (cnt.get(n) || 0) + 1);
    use.forEach(([w, nd]) => { nd.forEach(inc); inc(nd[0]); inc(nd[nd.length - 1]); });
    const nid = new Map(); const NODES = []; const EDGES = [];
    const gid = o => { if (!nid.has(o)) { const p = P.get(o), q = xy(p[0], p[1]); nid.set(o, NODES.length); NODES.push({la: p[0], lo: p[1], x: q[0], y: q[1], adj: [], sig: 0, an: null, major: false, vol: 0, hot: null}); } return nid.get(o); };
    const muni = munis[0] || null;
    const cenFor = t => {
      if (!t.ref) return null; const ref = String(t.ref).split(';')[0].replace(/[^0-9]/g, ''); if (!ref) return null;
      const order = {trunk: ['3', '4', '6'], primary: ['4', '3', '6'], secondary: ['6', '4', '3']}[CLS[t.highway]] || ['6', '4', '3'];
      for (const ty of order) { for (const m of munis) { const k = ty + '|' + ref + '|' + m; if (cen[k]) return cen[k]; } if (cen[ty + '|' + ref]) return cen[ty + '|' + ref]; }
      return null;
    };
    for (const [w, nd] of use) {
      const t = w.tags, hw = t.highway, c = CLS[hw];
      const cs = ['trunk', 'primary', 'secondary', 'tertiary'].includes(c) ? cenFor(t) : null; // [車道幅員, 歩道幅(最大), 歩道設置率, 車線数, 自転車レーン等設置率, 12h交通量, 路線名]
      const src = {};
      const wd = num(t.width); let lanes = num(t.lanes); let width;
      if (CAR_FREE(c)) { width = wd || 2.5; src.w = wd ? 'o' : 'e'; lanes = 0; }
      else if (wd) { width = wd; src.w = 'o'; }
      else if (cs && cs[0]) { width = cs[0]; src.w = 'c'; }
      else if (lanes) { width = lanes * 3 + 0.5; src.w = 'o'; }
      else { width = DEF_W[c]; src.w = 'e'; }
      if (!lanes && !CAR_FREE(c)) lanes = (cs && cs[3]) || DEF_LN[c] || 1;
      let sw; const swt = t.sidewalk || t['sidewalk:both'];
      if (CAR_FREE(c)) { sw = 0; src.s = 'f'; }
      else if (/^(both|left|right|yes|separate)$/.test(swt || '')) { sw = 2; src.s = 'o'; }
      else if (/^(no|none)$/.test(swt || '')) { sw = 0; src.s = 'o'; }
      else if (cs && cs[2] != null) { sw = cs[2] >= 50 ? cs[1] : cs[1] * cs[2] / 100; src.s = 'c'; }
      else { sw = DEF_SW[c] || 0; src.s = 'e'; }
      const vol = (cs && cs[5]) || DEF_VOL[c] || 0; src.v = cs && cs[5] ? 'c' : 'e';
      const cyc = ['cycleway', 'cycleway:both', 'cycleway:left', 'cycleway:right'].map(k => t[k] || '').join(' ');
      const bikeroad = (hw === 'cycleway' || (hw === 'path' && t.bicycle === 'designated')) ? 1 : 0; let bikelane;
      if (bikeroad) { bikelane = 1; src.b = 'o'; }
      else if (/lane|track/.test(cyc)) { bikelane = /shared/.test(cyc) ? .5 : .9; src.b = 'o'; }
      else if (cs && cs[4] > 0) { bikelane = Math.min(1, cs[4] / 100); src.b = 'c'; }
      else { bikelane = 0; src.b = 'n'; }
      let dW, dB;
      if (CAR_FREE(c)) dW = dB = 3;
      else {
        const shoulder = width < 5.5 ? Math.max(.15, (width - 2) / 2 * .6) : Math.max(.3, (width - lanes * 3) / 2 + .3);
        dW = sw >= .75 ? sw / 2 + .6 : shoulder; dB = shoulder + 1.2 * bikelane;
      }
      const vf = Math.max(.35, Math.min(1, .35 + .65 * Math.log10(Math.max(vol, 100) / 100) / Math.log10(300)));
      const rDistW = 1 - (1 - Math.min(1, dW / 2)) * vf, rDistB = 1 - (1 - Math.min(1, dB / 1.5)) * vf;
      const light = t.lit === 'yes' ? .9 : t.lit === 'no' ? .1 : LIGHT[c]; src.l = (t.lit === 'yes' || t.lit === 'no') ? 'o' : 'e';
      const walk = (t.foot !== 'no') || t.foot === 'yes';
      const bike = t.bicycle !== 'no' && (!/^(footway|pedestrian|steps)$/.test(hw) || /^(yes|designated)$/.test(t.bicycle || '')) && c !== 'steps';
      let name = t.name || (t.ref ? (c === 'trunk' ? '国道' : '県道') + String(t.ref).split(';')[0] + '号' : '') || GENERIC[c] || '道';
      const r = [0, light, CAR_FREE(c) ? .7 : Math.min(1, Math.max(0, (width - 3) / 6)), c === 'foot' || c === 'cycle' ? 1 : c === 'steps' ? .9 : Math.min(1, sw / 2), rDistW, rDistB, bikelane, bikeroad, 0, 0];
      let seg = [nd[0]];
      for (let k = 1; k < nd.length; k++) {
        seg.push(nd[k]);
        if (cnt.get(nd[k]) >= 2 || k === nd.length - 1) {
          const a = gid(seg[0]), b = gid(seg[seg.length - 1]);
          if (a !== b) {
            let L = 0; const g = seg.map(s => P.get(s));
            for (let i = 0; i < g.length - 1; i++) { const p = xy(g[i][0], g[i][1]), q = xy(g[i + 1][0], g[i + 1][1]); L += Math.hypot(p[0] - q[0], p[1] - q[1]); }
            const e = {i: EDGES.length, a, b, c, n: name, L, g, r: r.slice(), acc_m: (walk ? 1 : 0) + (bike ? 2 : 0), major: ['trunk', 'primary', 'secondary'].includes(c) || (c === 'tertiary' && width >= 6), w: width, sw, vol, acc: [0, 0, 0, 0], src};
            EDGES.push(e); NODES[a].adj.push(e.i); NODES[b].adj.push(e.i);
          }
          seg = [nd[k]];
        }
      }
    }
    onStep && onStep('信号と事故を道に結びつけています');
    // 空間インデックス
    const G = new Map(); const key = (x, y) => Math.floor(x / 50) + ',' + Math.floor(y / 50);
    NODES.forEach((n, i) => { const k = key(n.x, n.y); if (!G.has(k)) G.set(k, []); G.get(k).push(i); });
    const near = (x, y, rad) => { const gx = Math.floor(x / 50), gy = Math.floor(y / 50), out = []; for (let dx = -1; dx <= 1; dx++) for (let dy = -1; dy <= 1; dy++) (G.get((gx + dx) + ',' + (gy + dy)) || []).forEach(i => { const d = Math.hypot(NODES[i].x - x, NODES[i].y - y); if (d <= rad) out.push([d, i]); }); return out.sort((a, b) => a[0] - b[0]); };
    const sigNamed = [];
    sigs.forEach(s => { const [x, y] = xy(s.la, s.lo); if (s.name) sigNamed.push([x, y, s.name]); near(x, y, 22).forEach(([d, i]) => { if (NODES[i].adj.length >= 3 || d < 3) { NODES[i].sig = 1; if (s.name && !NODES[i].nm) NODES[i].nm = s.name; } }); });
    const EG = new Map();
    EDGES.forEach(e => e.g.forEach(p => { const [x, y] = xy(p[0], p[1]); const k = key(x, y); if (!EG.has(k)) EG.set(k, new Set()); EG.get(k).add(e.i); }));
    const segDist = (px, py, ax, ay, bx, by) => { const dx = bx - ax, dy = by - ay, L2 = dx * dx + dy * dy; const t = L2 ? Math.max(0, Math.min(1, ((px - ax) * dx + (py - ay) * dy) / L2)) : 0; return Math.hypot(px - (ax + t * dx), py - (ay + t * dy)); };
    const NA = new Map();
    let snapped = 0;
    for (const a of acc) {
      const [x, y] = xy(a[0], a[1]); const fl = a[2]; const ped = fl & 1 ? 1 : 0, bk = fl & 2 ? 1 : 0, night = fl & 4 ? 1 : 0;
      if (fl & 16) {
        const cand = near(x, y, 30).filter(([d, i]) => NODES[i].adj.length >= 3);
        if (cand.length) {
          const i = cand[0][1]; let s = NA.get(i); if (!s) { s = {n: 0, ped: 0, bike: 0, night: 0, dead: 0, sepnone: 0, type: {}, yr: {}}; NA.set(i, s); }
          s.n++; s.ped += ped; s.bike += bk; s.night += night; s.dead += fl & 8 ? 1 : 0; s.sepnone += fl & 32 ? 1 : 0;
          const ty = ['人対車両', '車両相互', '車両単独', '列車'][a[3]] || 'その他'; s.type[ty] = (s.type[ty] || 0) + 1; const yr = 2000 + a[4]; s.yr[yr] = (s.yr[yr] || 0) + 1;
          snapped++; continue;
        }
      }
      const gx = Math.floor(x / 50), gy = Math.floor(y / 50); let best = null;
      for (let dx = -1; dx <= 1; dx++) for (let dy = -1; dy <= 1; dy++) for (const ei of (EG.get((gx + dx) + ',' + (gy + dy)) || [])) {
        const g = EDGES[ei].g;
        for (let k = 0; k < g.length - 1; k++) { const p = xy(g[k][0], g[k][1]), q = xy(g[k + 1][0], g[k + 1][1]); const d = segDist(x, y, p[0], p[1], q[0], q[1]); if (d < 25 && (!best || d < best[0])) best = [d, ei]; }
      }
      if (best) { const ac = EDGES[best[1]].acc; ac[0]++; ac[1] += ped; ac[2] += bk; ac[3] += night; snapped++; }
    }
    NA.forEach((s, i) => NODES[i].an = [s.n, s.ped, s.bike, s.night]);
    // 事故の多い交差点（40m以内をまとめる）
    const HOT = []; const done = new Set();
    [...NA.keys()].sort((a, b) => NA.get(b).n - NA.get(a).n).forEach(i => {
      if (done.has(i)) return; const gm = [i]; done.add(i);
      near(NODES[i].x, NODES[i].y, 40).forEach(([d, j]) => { if (NA.has(j) && !done.has(j)) { done.add(j); gm.push(j); } });
      const s = {n: 0, ped: 0, bike: 0, night: 0, dead: 0, sepnone: 0, type: {}, yr: {}};
      gm.forEach(j => { const t = NA.get(j); ['n', 'ped', 'bike', 'night', 'dead', 'sepnone'].forEach(k => s[k] += t[k]); for (const k in t.type) s.type[k] = (s.type[k] || 0) + t.type[k]; for (const k in t.yr) s.yr[k] = (s.yr[k] || 0) + t.yr[k]; });
      if (s.n < 5) return;
      const n = NODES[i]; let nm = n.nm; let named = !!nm;
      if (!nm) { let b = null; sigNamed.forEach(([sx, sy, sn]) => { const d = Math.hypot(sx - n.x, sy - n.y); if (d < 45 && (!b || d < b[0])) b = [d, sn]; }); if (b) { nm = b[1]; named = true; } }
      if (!nm) { const names = {}; gm.forEach(j => NODES[j].adj.forEach(ei => { const en = EDGES[ei].n; if (!/住宅街の道|細い道|^道$|通り$|歩行者用の道|階段/.test(en) || /.+通り$/.test(en) && en !== '通り') names[en] = (names[en] || 0) + 1; })); const top = Object.entries(names).sort((a, b) => b[1] - a[1]).slice(0, 2).map(x => x[0]); nm = top.length ? top.join('・') + 'の交差点' : '名前のない交差点'; }
      const h = Object.assign({i, gm, name: nm, named}, s); HOT.push(h); gm.forEach(j => NODES[j].hot = h);
    });
    EDGES.forEach(e => [e.a, e.b].forEach(k => { const n = NODES[k]; if (e.major) { n.major = true; n.vol = Math.max(n.vol, e.vol); } }));
    // 目印（人通りの推定用）
    const KINDP = {station: 0, school: 1, college: 1, university: 1, supermarket: 2, mall: 2, department_store: 2, hospital: 3, townhall: 3, library: 3, convenience: 4};
    const seen = new Set(); const LM = [];
    pois.filter(p => p.kind !== 'convenience').sort((a, b) => (KINDP[a.kind] ?? 5) - (KINDP[b.kind] ?? 5)).forEach(p => {
      if (seen.has(p.name) || LM.length >= 70) return; seen.add(p.name);
      const [x, y] = xy(p.la, p.lo); const nb = near(x, y, 150).filter(([d, i]) => NODES[i].adj.some(ei => EDGES[ei].acc_m & 1));
      if (nb.length) LM.push({i: nb[0][1], night: ['station', 'supermarket', 'mall', 'department_store', 'hospital'].includes(p.kind)});
    });
    return {NODES, EDGES, HOT, LM, POIS: pois, xy, meta: {acc: acc.length, snapped, sigs: sigs.length, census: EDGES.filter(e => e.src.w === 'c').length, edges: EDGES.length, lm: LM.length}};
  }
  // 人通り：目印どうしを結ぶ上位の経路の重なり（非同期で少しずつ）
  async function flow(G, onProgress) {
    const {NODES, EDGES, LM} = G;
    const run = async (lms, slot) => {
      const f = new Float64Array(EDGES.length); const ids = lms.map(l => l.i);
      for (let si = 0; si < ids.length; si++) {
        const s = ids[si]; const wl = new Float64Array(EDGES.length); EDGES.forEach((e, i) => wl[i] = e.L);
        for (let rnd = 0; rnd < 2; rnd++) {
          const dist = new Map([[s, 0]]), prev = new Map(), heap = [[0, s]];
          while (heap.length) {
            const [d, u] = Heap.pop(heap); if (d > (dist.get(u) ?? Infinity)) continue; if (d > 4000) break;
            for (const ei of NODES[u].adj) { const e = EDGES[ei]; if (!(e.acc_m & 1)) continue; const v = e.a === u ? e.b : e.a; const nd = d + wl[ei]; if (nd < (dist.get(v) ?? Infinity)) { dist.set(v, nd); prev.set(v, ei); Heap.push(heap, [nd, v]); } }
          }
          const used = new Set();
          for (const t of ids) { if (t === s || !prev.has(t)) continue; let v = t; let guard = 0; while (v !== s && guard++ < 5000) { const ei = prev.get(v); f[ei] += 1 / (1 + rnd); used.add(ei); const e = EDGES[ei]; v = e.a === v ? e.b : e.a; } }
          used.forEach(ei => wl[ei] *= 1.35);
        }
        if (si % 4 === 3) { onProgress && onProgress(slot, si + 1, ids.length); await new Promise(r => setTimeout(r, 0)); }
      }
      const nz = [...f].filter(x => x > 0).sort((a, b) => a - b);
      const rank = x => { let lo = 0, hi = nz.length; while (lo < hi) { const m = (lo + hi) >> 1; if (nz[m] < x) lo = m + 1; else hi = m; } return lo; };
      return [...f].map(x => x <= 0 ? .05 : Math.round((.15 + .85 * rank(x) / Math.max(1, nz.length)) * 100) / 100);
    };
    const day = await run(LM, '昼');
    const nightL = LM.filter(l => l.night);
    const night = nightL.length >= 2 ? await run(nightL, '夜') : day.map(x => Math.max(.05, x * .5));
    EDGES.forEach((e, i) => { e.r[8] = day[i]; e.r[9] = night[i]; });
  }
  const Heap = {
    push(h, x) { h.push(x); let i = h.length - 1; while (i > 0) { const p = (i - 1) >> 1; if (h[p][0] <= h[i][0]) break; [h[p], h[i]] = [h[i], h[p]]; i = p; } },
    pop(h) { const top = h[0], last = h.pop(); if (h.length) { h[0] = last; let i = 0; for (;;) { const l = 2 * i + 1, r = l + 1; let m = i; if (l < h.length && h[l][0] < h[m][0]) m = l; if (r < h.length && h[r][0] < h[m][0]) m = r; if (m === i) break; [h[m], h[i]] = [h[i], h[m]]; i = m; } } return top; }
  };
  return {overpass, accidents, reverse, census, geocode, places, build, flow, Heap, mesh2};
})();
