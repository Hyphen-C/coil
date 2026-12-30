// ==UserScript==
// @name         525 Micros
// @namespace    hyphen-c
// @version      1.4.1
// @description  Order-flow desk for day trading MES and MNQ: big-trade bubbles, a rolling heat map, absorption, delta, VWAP, volume profile, gamma levels, a 10-point score for longs and shorts, and a practice account.
// @author       Hyphen-C
// @match        https://trader.tradovate.com/*
// @match        https://web.ninjatrader.com/*
// @grant        unsafeWindow
// @grant        GM_xmlhttpRequest
// @grant        GM_getValue
// @grant        GM_setValue
// @connect      api.tradier.com
// @connect      hyphen-c.github.io
// @run-at       document-start
// @noframes
// @updateURL    https://hyphen-c.github.io/coil/micros/525-micros.user.js
// @downloadURL  https://hyphen-c.github.io/coil/micros/525-micros.user.js
// ==/UserScript==

/*  525 Micros: the day-trading sister of 525, for the Micro E-mini S&P 500 (MES) and Micro E-mini Nasdaq-100 (MNQ).
 *  One file, two homes: the web page (micros/index.html loads it) and a Tampermonkey script on Tradovate's own web page,
 *  where it draws the futures tape that page is already receiving. It never places a real order: its Buy and Sell buttons
 *  trade a practice account kept on this device. Keys stay in the device's own storage, never in this file.
 */
(function () {
'use strict';
const VERSION = '1.4.1';

/* ============================================================
 * ENGINE: pure calculations, no page and no network
 * ============================================================ */
const E = (function () {
  const isNum = (x) => typeof x === 'number' && isFinite(x);
  const clamp = (x, a, b) => Math.max(a, Math.min(b, x));
  const mean = (a) => { let s = 0; for (const x of a) s += x; return a.length ? s / a.length : NaN; };
  function pctl(a, q) { if (!a.length) return NaN; const s = Array.from(a).sort((x, y) => x - y); return s[clamp(Math.floor(q * s.length), 0, s.length - 1)]; }

  // tick: the smallest move. tv: dollars a tick, one contract. day: Tradovate's day margin. etf/idx: the stand-ins on Tradier.
  const SPEC = {
    MES: { sym: 'MES', name: 'Micro S&P 500', big: 'ES', tick: 0.25, tv: 1.25, pt: 5, day: 50, etf: 'SPY', idx: 'SPX', ratio: 10, stop: 8, tgt: 16, minStop: 5, base: 7000, step: 1, depth: 46, abs: 3 },
    MNQ: { sym: 'MNQ', name: 'Micro Nasdaq-100', big: 'NQ', tick: 0.25, tv: 0.5, pt: 2, day: 100, etf: 'QQQ', idx: 'NDX', ratio: 41, stop: 40, tgt: 80, minStop: 24, base: 25000, step: 4, depth: 17, abs: 20 }
  };
  const roundTick = (p, tick) => +(Math.round(p / tick) * tick).toFixed(4);

  // ── New York time, fast: the zone's offset is looked up once an hour
  const dtf = new Intl.DateTimeFormat('en-US', { timeZone: 'America/New_York', hourCycle: 'h23', year: 'numeric', month: '2-digit', day: '2-digit', hour: '2-digit', minute: '2-digit', second: '2-digit' });
  const offC = new Map();
  function etOff(ms) {
    const k = Math.floor(ms / 9e5); let o = offC.get(k);
    if (o === undefined) {
      const q = {}; dtf.formatToParts(new Date(k * 9e5)).forEach(p => { q[p.type] = +p.value; });
      o = Date.UTC(q.year, q.month - 1, q.day, q.hour, q.minute, q.second) - k * 9e5;
      if (offC.size > 6000) offC.clear(); offC.set(k, o);
    }
    return o;
  }
  const etMin = (ms) => { const x = ms + etOff(ms); return Math.floor((x - Math.floor(x / 864e5) * 864e5) / 6e4); };
  const etDay = (ms) => Math.floor((ms + etOff(ms)) / 864e5);
  const dayStr = (n) => new Date(n * 864e5).toISOString().slice(0, 10);
  const dow = (n) => new Date(n * 864e5).getUTCDay();
  const dayNum = (s) => Math.round(Date.UTC(+s.slice(0, 4), +s.slice(5, 7) - 1, +s.slice(8, 10)) / 864e5);
  // the days U.S. stocks and options are shut
  const HOL = new Set('2026-01-01 2026-01-19 2026-02-16 2026-04-03 2026-05-25 2026-06-19 2026-07-03 2026-09-07 2026-11-26 2026-12-25 2027-01-01 2027-01-18 2027-02-15 2027-03-26 2027-05-31 2027-06-18 2027-07-05 2027-09-06 2027-11-25 2027-12-24 2028-01-17 2028-02-21 2028-04-14 2028-05-29 2028-06-19 2028-07-04 2028-09-04 2028-11-23 2028-12-25'.split(' '));
  const mktDay = (n) => dow(n) > 0 && dow(n) < 6 && !HOL.has(dayStr(n));
  function etMs(day, min) { const g = day * 864e5 + min * 6e4; let ms = g - etOff(g + 5 * 36e5); ms = g - etOff(ms); return ms; }
  // the futures day starts at 6 PM New York time the evening before
  const tradeDay = (ms) => { let d = etDay(ms) + (etMin(ms) >= 1080 ? 1 : 0); while (dow(d) === 6 || dow(d) === 0) d++; return d; };
  const RTH0 = 570, RTH1 = 960;
  const isRth = (ms) => { const m = etMin(ms); return m >= RTH0 && m < RTH1; };
  // Pacific is New York less three hours, all year
  const ptMin = (ms) => (etMin(ms) + 1260) % 1440;
  const hm = (m) => { m = ((m % 1440) + 1440) % 1440; const h = Math.floor(m / 60), x = m % 60; return ((h + 11) % 12 + 1) + ':' + String(x).padStart(2, '0'); };
  const hmA = (m) => hm(m) + (((m % 1440) + 1440) % 1440 < 720 ? ' AM' : ' PM');

  // ── the front contract: the quarterly month, rolled on the Thursday of the week before it expires (the third Friday)
  function frontMonth(ms) {
    const x = new Date(etDay(ms) * 864e5); let y = x.getUTCFullYear(), m = x.getUTCMonth();
    for (let i = 0; i < 16; i++) {
      if ((m + 1) % 3 === 0) {
        const f = new Date(Date.UTC(y, m, 1)).getUTCDay(), third = 1 + ((5 - f + 7) % 7) + 14, roll = Date.UTC(y, m, third) / 864e5 - 8;
        if (etDay(ms) < roll) return 'HMUZ'[(m + 1) / 3 - 1] + String(y).slice(-1);
      }
      m++; if (m > 11) { m = 0; y++; }
    }
    return '';
  }

  // ── bars. hist: 1-minute bars read at the start. sec: 5-second bars built from trades, each with its volume by price.
  // side: +1 a buyer lifted the offer, -1 a seller hit the bid
  function mkBase(tick) { return { tick, hist: [], sec: [], cut: 0, first: 0, last: NaN, lastT: 0, lastSide: 1 }; }
  function setHist(B, bars, at) { B.hist = bars; B.histAt = at || 0; if (bars.length && !isNum(B.last)) { B.last = bars[bars.length - 1].c; B.lastT = bars[bars.length - 1].t; } }
  const newBar = (t, p) => ({ t, o: p, h: p, l: p, c: p, v: 0, d: 0, n: 0, pv: 0, fp: new Map() });
  function putTick(b, tick, p, s, side) {
    if (p > b.h) b.h = p; if (p < b.l) b.l = p; b.c = p; b.v += s; b.d += s * side; b.n++; b.pv += p * s;
    if (b.fp) { const k = Math.round(p / tick); let r = b.fp.get(k); if (!r) { r = [0, 0]; b.fp.set(k, r); } r[side > 0 ? 0 : 1] += s; }
  }
  function addTick(B, t, p, s, side) {
    if (!B.first) { B.first = t; const m = Math.floor(t / 6e4) * 6e4; B.cut = B.hist.length && B.hist[B.hist.length - 1].t >= m ? m + 6e4 : m; }
    if (t < B.cut) {
      const h = B.hist[B.hist.length - 1], m = Math.floor(t / 6e4) * 6e4;
      if (h && h.t === m && t > B.histAt) putTick(h, B.tick, p, s, side);
    }
    let b = B.sec[B.sec.length - 1]; const k = Math.floor(t / 5e3) * 5e3;
    if (!b || k > b.t) { b = newBar(k, p); B.sec.push(b); }
    putTick(b, B.tick, p, s, side); B.last = p; B.lastT = t; B.lastSide = side;
  }
  function mergeBar(a, b) {
    if (b.h > a.h) a.h = b.h; if (b.l < a.l) a.l = b.l; a.c = b.c; a.v += b.v; a.d += b.d; a.n += b.n || 0; a.pv += b.pv || 0; if (b.est) a.est = 1;
    if (a.fp) { if (!b.fp) a.fp = null; else b.fp.forEach((r, k) => { const q = a.fp.get(k); if (q) { q[0] += r[0]; q[1] += r[1]; } else a.fp.set(k, [r[0], r[1]]); }); }
  }
  const cloneBar = (b, t) => ({ t, o: b.o, h: b.h, l: b.l, c: b.c, v: b.v, d: b.d, n: b.n || 0, pv: b.pv || 0, est: b.est, fp: b.fp ? new Map(Array.from(b.fp, ([k, r]) => [k, [r[0], r[1]]])) : null });
  function buildTf(B, tf) {
    const out = [], ms = tf * 1e3; let cur = null;
    const add = (b) => { const k = Math.floor(b.t / ms) * ms; if (!cur || cur.t !== k) { cur = cloneBar(b, k); out.push(cur); } else mergeBar(cur, b); };
    if (tf >= 60) { const cut = B.first ? B.cut : Infinity; for (const b of B.hist) if (b.t < cut) add(b); for (const b of B.sec) if (b.t >= B.cut) add(b); }
    else for (const b of B.sec) add(b);
    return out;
  }
  // one trade into bars already built (the same answer buildTf gives, without the rebuild)
  function tickTf(bars, B, tf, t, p, s, side) {
    const ms = tf * 1e3, k = Math.floor(t / ms) * ms; let b = bars[bars.length - 1];
    if (tf >= 60 && t < B.cut && t <= B.histAt) return false;
    if (!b || k > b.t) { b = newBar(k, p); bars.push(b); putTick(b, B.tick, p, s, side); return true; }
    putTick(b, B.tick, p, s, side); return false;
  }

  function sma(bars, n) { const out = new Array(bars.length).fill(NaN); let s = 0; for (let i = 0; i < bars.length; i++) { s += bars[i].c; if (i >= n) s -= bars[i - n].c; if (i >= n - 1) out[i] = s / n; } return out; }

  // VWAP and its bands, started over at the 6:30 AM PT open (or at the evening open, when anchor is 'day')
  function vwap(bars, anchor) {
    const n = bars.length, w = new Array(n).fill(NaN), sd = new Array(n).fill(NaN); let pv = 0, v = 0, pp = 0, key = null;
    for (let i = 0; i < n; i++) {
      const b = bars[i], r = isRth(b.t), k = anchor === 'day' ? tradeDay(b.t) : tradeDay(b.t) + (r ? 0.5 : etMin(b.t) >= RTH1 && etMin(b.t) < 1080 ? 0.5 : 0);
      if (k !== key) { key = k; pv = v = pp = 0; }
      const tp = b.pv && b.v && b.n ? b.pv / b.v : (b.h + b.l + b.c) / 3; pv += tp * b.v; v += b.v; pp += tp * tp * b.v;
      if (v > 0) { w[i] = pv / v; sd[i] = Math.sqrt(Math.max(0, pp / v - w[i] * w[i])); }
    }
    return { w, sd };
  }
  // running delta, started over with each session
  function cvd(bars) { const o = new Array(bars.length); let s = 0, key = null; for (let i = 0; i < bars.length; i++) { const k = tradeDay(bars[i].t) + (isRth(bars[i].t) ? 0.5 : 0); if (k !== key) { key = k; s = 0; } s += bars[i].d; o[i] = s; } return o; }

  // ── volume by price. A 1-minute bar with no trades behind it spreads its volume evenly over its range (an estimate)
  function profile(bars, tick) {
    const m = new Map(); let tot = 0;
    for (const b of bars) {
      if (b.fp && b.fp.size) { b.fp.forEach((r, k) => { const q = m.get(k); if (q) { q[0] += r[0]; q[1] += r[1]; } else m.set(k, [r[0], r[1]]); tot += r[0] + r[1]; }); continue; }
      const a = Math.round(b.l / tick), z = Math.round(b.h / tick), n = z - a + 1, bv = (b.v + b.d) / 2 / n, sv = (b.v - b.d) / 2 / n;
      for (let k = a; k <= z; k++) { const q = m.get(k); if (q) { q[0] += bv; q[1] += sv; } else m.set(k, [bv, sv]); } tot += b.v;
    }
    if (!m.size || !(tot > 0)) return null;
    let lo = Infinity, hi = -Infinity; m.forEach((r, k) => { if (k < lo) lo = k; if (k > hi) hi = k; });
    const N = hi - lo + 1, V = new Float64Array(N); m.forEach((r, k) => { V[k - lo] = r[0] + r[1]; });
    let pk = 0; for (let i = 1; i < N; i++) if (V[i] > V[pk]) pk = i;
    let a = pk, z = pk, s = V[pk]; while (s < tot * 0.7 && (a > 0 || z < N - 1)) {
      const up = z < N - 1 ? V[z + 1] + (z < N - 2 ? V[z + 2] : 0) : -1, dn = a > 0 ? V[a - 1] + (a > 1 ? V[a - 2] : 0) : -1;
      if (up >= dn) { for (let j = 0; j < 2 && z < N - 1; j++) s += V[++z]; } else { for (let j = 0; j < 2 && a > 0; j++) s += V[--a]; }
    }
    // thin spots: a dip, smoothed, well under the peaks either side of it
    const w = Math.max(2, Math.round(N / 40)), S = new Float64Array(N); for (let i = 0; i < N; i++) { let x = 0, c = 0; for (let j = -w; j <= w; j++) if (i + j >= 0 && i + j < N) { x += V[i + j]; c++; } S[i] = x / c; }
    const lvn = []; for (let i = w; i < N - w; i++) {
      let isMin = true; for (let j = -w; j <= w; j++) if (S[i + j] < S[i]) { isMin = false; break; } if (!isMin) continue;
      let L = 0, R = 0; for (let j = 0; j < i; j++) if (S[j] > L) L = S[j]; for (let j = i + 1; j < N; j++) if (S[j] > R) R = S[j];
      const d = S[i] / Math.min(L, R); if (d < 0.45 && (!lvn.length || i - lvn[lvn.length - 1].i > w * 2)) lvn.push({ i, d, p: +((i + lo) * tick).toFixed(4) });
    }
    return { m, lo, hi, V, tot, max: V[pk], poc: +((pk + lo) * tick).toFixed(4), vah: +((z + lo) * tick).toFixed(4), val: +((a + lo) * tick).toFixed(4), lvn: lvn.sort((x, y) => x.d - y.d).slice(0, 3) };
  }

  // ── the day's levels, from the 1-minute bars
  function dayLevels(bars, tick, now) {
    const out = { list: [] }; if (!bars.length) return out;
    const td = tradeDay(now || bars[bars.length - 1].t), by = new Map(); for (const b of bars) { const k = tradeDay(b.t); let a = by.get(k); if (!a) { a = []; by.set(k, a); } a.push(b); }
    const hiOf = (a) => a.reduce((x, b) => Math.max(x, b.h), -Infinity), loOf = (a) => a.reduce((x, b) => Math.min(x, b.l), Infinity);
    const days = Array.from(by.keys()).sort((a, b) => a - b), today = by.get(td) || [], pd = days.filter(k => k < td && by.get(k).some(b => isRth(b.t))).pop();
    const add = (k, p, name, w, col) => { if (isNum(p) && p > 0) out.list.push({ k, p: roundTick(p, tick), name, w, col }); };
    if (pd != null) {
      const a = by.get(pd).filter(b => isRth(b.t)), P = profile(a, tick);
      add('PDH', hiOf(a), 'Prior day high', 1.5, 'pd'); add('PDL', loOf(a), 'Prior day low', 1.5, 'pd'); add('PDC', a[a.length - 1].c, 'Prior close', 1, 'pd');
      if (P) { add('pPOC', P.poc, 'Prior day POC', 1, 'pp'); add('pVAH', P.vah, 'Prior day value high', 1, 'pp'); add('pVAL', P.val, 'Prior day value low', 1, 'pp'); }
      out.prior = P;
    }
    const on = today.filter(b => { const m = etMin(b.t); return m < RTH0 || m >= 1080; }), r = today.filter(b => isRth(b.t));
    if (on.length) { add('ONH', hiOf(on), 'Overnight high', 1.5, 'on'); add('ONL', loOf(on), 'Overnight low', 1.5, 'on'); }
    if (r.length) {
      add('OPEN', r[0].o, 'Today\'s open', 0.5, 'op');
      const orb = r.filter(b => etMin(b.t) < RTH0 + 15), ib = r.filter(b => etMin(b.t) < RTH0 + 60), m = etMin(now || r[r.length - 1].t);
      if (m >= RTH0 + 15) { add('ORH', hiOf(orb), 'Opening range high (15 min)', 1, 'or'); add('ORL', loOf(orb), 'Opening range low (15 min)', 1, 'or'); }
      if (m >= RTH0 + 60) { add('IBH', hiOf(ib), 'First-hour high', 1, 'ib'); add('IBL', loOf(ib), 'First-hour low', 1, 'ib'); }
    }
    const src = r.length >= 5 ? r : today; out.today = src.length ? profile(src, tick) : null; out.rth = r.length >= 5;
    if (out.today) { add('POC', out.today.poc, 'Today\'s POC', 1, 'tp'); add('VAH', out.today.vah, 'Today\'s value high', 1, 'tp'); add('VAL', out.today.val, 'Today\'s value low', 1, 'tp'); out.today.lvn.forEach(x => add('LVN', x.p, 'Thin volume (LVN)', 0.5, 'lv')); }
    return out;
  }

  // ── BUBBLES. Prints on one side within a few hundredths of a second are one order sweeping the book, so they are added
  // up first. The size that earns a bubble sets itself: whatever has shown up about `rate` times a minute over the last 45.
  function mkBig(gap) { return { gap: gap || 60, cur: null, sizes: [], si: 0, n: 0, thr: NaN, rate: 3, man: 0, list: [], floor: 2 }; }
  function bigTick(G, t, p, s, side, onNew) {
    const c = G.cur; if (c && c.side === side && t - c.t <= G.gap) { c.t = t; c.s += s; c.pv += p * s; c.n++; return; }
    if (c) bigEnd(G, onNew); G.cur = { t0: t, t, side, s, pv: p * s, n: 1 };
  }
  function bigEnd(G, onNew) {
    const c = G.cur; if (!c) return; G.cur = null;
    if (G.sizes.length < 4000) G.sizes.push(c.s); else { G.sizes[G.si] = c.s; G.si = (G.si + 1) % 4000; }
    if (++G.n % 150 === 0) { G.floor = Math.max(2, pctl(G.sizes, 0.95)); G.thr = bigAt(G, G.rate); }
    if (c.s >= G.floor) { const b = { t: c.t0, p: c.pv / c.s, s: c.s, side: c.side, abs: 0 }; G.list.push(b); if (G.list.length > 9000) G.list.splice(0, 3000); if (onNew && c.s >= bigThr(G)) onNew(b); }
  }
  function bigAt(G, rate) {
    const L = G.list, n = L.length; if (n < 20) return NaN; const t1 = L[n - 1].t, a = []; let t0 = t1; for (let i = n - 1; i >= 0 && L[i].t > t1 - 45 * 6e4; i--) { if (!L[i].syn) a.push(L[i].s); t0 = L[i].t; }
    a.sort((x, y) => y - x); const k = Math.max(1, Math.round(rate * Math.max(1, (t1 - t0) / 6e4))); return Math.max(2, k <= a.length ? a[k - 1] : a[a.length - 1]);
  }
  const bigThr = (G) => (G.man > 0 ? G.man : isNum(G.thr) ? G.thr : Infinity);
  function bigRate(G, r) { G.rate = r; G.thr = bigAt(G, r); }

  // ── ABSORPTION. Fifteen seconds of heavy trading that is two-thirds or more one side, and price doesn't go their way:
  // someone is standing there taking all of it. Selling absorbed leans up (dir +1); buying absorbed leans down (-1).
  function mkAbs(progress, tick) { return { q: [], b: 0, s: 0, smp: [], at: 0, sAt: 0, cool: { 1: 0, '-1': 0 }, prog: progress * tick, tick, sens: 0.95, ev: [] }; }
  function absTick(A, t, p, s, side, onEv) {
    A.q.push([t, p, s, side]); if (side > 0) A.b += s; else A.s += s;
    let i = 0; while (i < A.q.length && A.q[i][0] < t - 15e3) { const x = A.q[i++]; if (x[3] > 0) A.b -= x[2]; else A.s -= x[2]; } if (i) A.q.splice(0, i);
    if (t - A.sAt >= 5e3) { A.sAt = t; A.smp.push(Math.max(A.b, A.s)); if (A.smp.length > 720) A.smp.shift(); }
    if (t - A.at < 500 || A.smp.length < 60) return; A.at = t;
    const agg = A.b >= A.s ? 1 : -1, big = Math.max(A.b, A.s), tot = A.b + A.s; if (big / tot < 0.66 || t - A.cool[agg] < 45e3) return;
    if (t - (A.thrAt || 0) > 15e3) { A.thr = pctl(A.smp, A.sens); A.thrAt = t; } if (big < A.thr) return;
    const h = A.q.length >> 1; let hi = -Infinity, lo = Infinity, p0 = 0, v0 = 0; for (let j = 0; j < A.q.length; j++) { const x = A.q[j]; if (x[1] > hi) hi = x[1]; if (x[1] < lo) lo = x[1]; if (j < h) { p0 += x[1] * x[2]; v0 += x[2]; } }
    const went = agg * (p - p0 / v0); if (went > A.prog / 2 || hi - lo > A.prog * 2.5) return;
    A.cool[agg] = t; const ev = { t, p: agg > 0 ? hi : lo, agg, dir: -agg, vol: big, share: big / tot }; A.ev.push(ev); if (A.ev.length > 400) A.ev.shift(); if (onEv) onEv(ev);
  }

  // ── dealer gamma, the same model as 525's: dealers long the calls, short the puts, on open interest
  const npdf = (x) => Math.exp(-x * x / 2) / 2.5066282746310002;
  function bsGamma(S, K, T, v) { if (!(S > 0 && K > 0 && T > 0 && v > 0)) return 0; const sq = v * Math.sqrt(T), d1 = (Math.log(S / K) + (0.04 + v * v / 2) * T) / sq; return npdf(d1) / (S * sq); }
  function gex(opts, spot) {
    const st = new Map(); let net = 0, n = 0;
    const g$ = (S, o) => bsGamma(S, o.K, o.T, o.iv) * o.oi * 100 * S * S * 0.01;
    for (const o of opts) { if (!(o.iv > 0 && o.oi > 0 && o.T > 0)) continue; const g = g$(spot, o); let r = st.get(o.K); if (!r) { r = { K: o.K, c: 0, p: 0 }; st.set(o.K, r); } if (o.type === 'C') { r.c += g; net += g; } else { r.p += g; net -= g; } n++; }
    if (!n) return null;
    let cw = null, pw = null; st.forEach(r => { if (Math.abs(r.K / spot - 1) > 0.06) return; if (!cw || r.c > cw.c) cw = r; if (!pw || r.p > pw.p) pw = r; });
    let flip = null, best = Infinity, last = null; for (let i = 0; i <= 80; i++) { const S = spot * (0.95 + 0.1 * i / 80); let g = 0; for (const o of opts) if (o.iv > 0 && o.oi > 0 && o.T > 0) g += (o.type === 'C' ? 1 : -1) * g$(S, o);
      if (last && ((last.g <= 0 && g > 0) || (last.g >= 0 && g < 0))) { const x = last.S + (S - last.S) * (0 - last.g) / (g - last.g); if (Math.abs(x - spot) < best) { best = Math.abs(x - spot); flip = x; } } last = { S, g }; }
    return { net, flip, cw: cw && cw.K, pw: pw && pw.K, strikes: Array.from(st.values()).sort((a, b) => a.K - b.K), n };
  }

  // ── the clock: the trade windows, in Pacific time, as "6:35-9:30, 11:00-12:45"
  function parseWins(s) {
    return String(s || '').split(',').map(x => { const m = /^\s*(\d{1,2}):(\d\d)\s*-\s*(\d{1,2}):(\d\d)\s*$/.exec(x); if (!m) return null; const f = (h, q) => { h = +h; if (h < 5) h += 12; return h * 60 + +q; }; return [f(m[1], m[2]), f(m[3], m[4])]; }).filter(x => x && x[1] > x[0]);
  }

  // ── THE SCORE, out of 10, for each side. Regime 2, location 3, trigger 3, 5/25 1, clock 1. Two plays: the fade (turn at a
  // level) and the break (go with a level that gave way); the better one counts. x: everything it reads, already worked out.
  function score(x) {   // came: where price has been the last ten minutes, so a level it is under can't pass for support
    const { last, tick, spec } = x, atr = Math.max(x.atr || 0, 4 * tick), zone = Math.max(3 * tick, 0.6 * atr), P = x.today, w = x.vw, out = {};
    const inVal = P ? last <= P.vah && last >= P.val : null, stretched = w && isNum(w.sd) && w.sd > 0 ? (last - w.p) / w.sd : 0, slope = w ? w.slope : 0, trending = Math.abs(slope) > 0.35;
    const nearNews = x.news && Math.abs(x.news.t - x.now) < 5 * 60e3, inWin = x.wins && x.wins.length ? x.wins.some(q => x.pt >= q[0] && x.pt < q[1]) : true;
    for (const dir of [1, -1]) {
      const plays = [];
      for (const kind of ['fade', 'break']) {
        const rows = [], L = x.levels.filter(l => { const d = dir * (last - l.p); return kind === 'fade' ? d > -zone * 0.35 && d <= zone && (!x.came || dir * (x.came - l.p) > 0) : d > 0 && d <= zone * 1.6 && x.crossed(l.p, dir); });
        // regime: gamma, and how the day is trading
        let r = 0; const why = [];
        if (x.gex && isNum(x.gex.flip)) { const pos = last > x.gex.flip; if (kind === 'fade' ? pos : !pos) { r++; why.push(pos ? 'above the gamma flip: moves get damped' : 'under the gamma flip: moves run'); } else why.push(pos ? 'above the gamma flip favors fades' : 'under the gamma flip favors breaks'); }
        else why.push('no gamma read');
        if (kind === 'fade') { if (!trending && (inVal || Math.abs(stretched) >= 1)) { r++; why.push(inVal ? 'trading inside value' : 'stretched from VWAP'); } else if (trending && dir * slope > 0) { r++; why.push('a pullback with the VWAP\'s slope'); } else why.push(trending ? 'the VWAP is sloping against it' : 'not balanced, not stretched'); }
        else if (w && dir * (last - w.p) > 0 && dir * slope > 0.15) { r++; why.push('on the right side of a sloping VWAP'); } else why.push('the VWAP isn\'t behind it');
        rows.push({ k: 'Regime', got: r, of: 2, why: why.join('; ') });
        // location
        const uniq = []; L.sort((a, b) => b.w - a.w).forEach(l => { if (!uniq.some(u => u.k === l.k)) uniq.push(l); }); const lw = uniq.reduce((s, l) => s + l.w, 0), loc = clamp(Math.floor(lw + 0.5), 0, 3);
        rows.push({ k: 'Location', got: loc, of: 3, why: uniq.length ? (kind === 'fade' ? 'at ' : 'just broke ') + uniq.slice(0, 3).map(l => l.k).join(', ') : 'no level here' });
        // trigger: what the tape is doing right now
        let tr = 0; const tw = [], ab = x.abs.filter(a => a.dir === dir && x.now - a.t < 180e3 && Math.abs(a.p - last) <= zone * 1.5).pop();
        if (ab) { tr += 2; tw.push((dir > 0 ? 'selling' : 'buying') + ' absorbed at ' + ab.p.toFixed(2)); }
        const bt = x.big.b + x.big.s, sh = bt > 0 ? (dir > 0 ? x.big.b : x.big.s) / bt : 0; if (bt > 0 && sh >= 0.6) { tr++; tw.push(Math.round(sh * 100) + '% of big trades ' + (dir > 0 ? 'bought' : 'sold')); }
        const lb = x.lastBar; if (lb && dir * lb.d > 0 && dir * (lb.c - lb.o) > 0) { tr++; tw.push('last 1-minute bar closed ' + (dir > 0 ? 'up on buying' : 'down on selling')); }
        rows.push({ k: 'Trigger', got: Math.min(3, tr), of: 3, why: tw.length ? tw.join('; ') : 'nothing from the tape yet' });
        const m = x.ma, ma = m && (dir * m.side5 > 0 || (m.x1 && m.x1.dir === dir && m.x1.ago <= 5)); rows.push({ k: '5/25', got: ma ? 1 : 0, of: 1, why: m ? 'the 5 is ' + (m.side5 > 0 ? 'over' : 'under') + ' the 25 on 5m' + (m.x1 && m.x1.ago <= 5 ? '; 1m crossed ' + (m.x1.dir > 0 ? 'up' : 'down') + ' ' + m.x1.ago + ' bars ago' : '') : 'not enough bars' });
        rows.push({ k: 'Clock', got: inWin && !nearNews ? 1 : 0, of: 1, why: nearNews ? x.news.title + ' within 5 minutes' : inWin ? 'inside your window' : 'outside your windows' });
        plays.push({ kind, rows, L: uniq, raw: rows.reduce((s, q) => s + q.got, 0) });
      }
      const pl = plays[0].raw >= plays[1].raw ? plays[0] : plays[1];
      // the plan: the stop past the level (or the last few minutes' low), the target the next level that pays at least 1 to 1
      const buf = Math.max(2 * tick, 0.3 * atr), base = pl.L.length ? (dir > 0 ? Math.min(...pl.L.map(l => l.p)) : Math.max(...pl.L.map(l => l.p))) : dir > 0 ? x.swingLo : x.swingHi;
      let stopT = Math.ceil(dir * (last - (base - dir * buf)) / tick); if (!isNum(stopT)) stopT = spec.stop; stopT = Math.max(spec.minStop, stopT);
      const stop = roundTick(last - dir * stopT * tick, tick), ahead = x.levels.filter(l => l.w >= 1 && dir * (l.p - last) > 2 * tick).sort((a, b) => dir * (a.p - b.p)), wall = ahead.find(l => l.w >= 1.5) || null;
      const tg = ahead.find(l => dir * (l.p - last) / tick >= stopT * 1.5), tgtP = tg ? roundTick(tg.p - dir * tick, tick) : roundTick(last + dir * stopT * 2 * tick, tick), rr = dir * (tgtP - last) / tick / stopT;
      const risk = stopT * spec.tv * x.qty + x.fee * 2 * x.qty, veto = [];
      if (wall && dir * (wall.p - last) / tick < stopT * 0.8) veto.push(wall.k + ' is only ' + Math.round(dir * (wall.p - last) / tick) + ' ticks away, less than the stop');
      if (risk > x.maxRisk + 0.005) veto.push('the stop it needs risks $' + risk.toFixed(0) + ', over your $' + x.maxRisk + ' limit');
      const tot = veto.length ? Math.min(pl.raw, 5) : pl.raw;
      out[dir > 0 ? 'long' : 'short'] = { dir, kind: pl.kind, rows: pl.rows, raw: pl.raw, total: tot, grade: tot >= 8 ? 'A' : tot >= 6 ? 'B' : 'Wait', veto, stop, stopT, target: tgtP, tgtT: Math.round(dir * (tgtP - last) / tick), tgtName: tg ? tg.k : '2 to 1', rr, risk, entry: last };
    }
    return out;
  }

  // ── the practice account. Market and stop orders pay the spread plus a tick; a limit fills only when price trades
  // through it, not just at it. Fees come off both ways.
  function mkPaper(spec, fee) { return { spec, fee, pos: null, ord: null, done: [] }; }
  function paperOpen(P, dir, qty, px, t, stopT, tgtT, meta) {
    const k = P.spec.tick; P.pos = { dir, qty, px, t, stop: stopT > 0 ? roundTick(px - dir * stopT * k, k) : null, tgt: tgtT > 0 ? roundTick(px + dir * tgtT * k, k) : null, stopT0: stopT, mfe: 0, mae: 0, meta: meta || {} }; P.ord = null; return P.pos;
  }
  function paperClose(P, px, t, how) {
    const o = P.pos; if (!o) return null; const k = P.spec.tick, ticks = Math.round(o.dir * (px - o.px) / k), gross = ticks * P.spec.tv * o.qty, fees = 2 * P.fee * o.qty, risk = o.stopT0 > 0 ? o.stopT0 * P.spec.tv * o.qty : NaN;
    const r = { sym: P.spec.sym, dir: o.dir, qty: o.qty, t0: o.t, t1: t, in: o.px, out: px, ticks, gross, fees, net: +(gross - fees).toFixed(2), r: isNum(risk) ? +((gross - fees) / risk).toFixed(2) : null, how, mfe: o.mfe, mae: o.mae, meta: o.meta };
    P.pos = null; P.done.push(r); return r;
  }
  // one trade on the tape against the practice account; answers what it did, if anything
  function paperTick(P, t, p, q) {
    const k = P.spec.tick;
    if (P.ord && !P.pos) {
      const o = P.ord, hit = o.type === 'limit' ? o.dir * (o.px - p) >= k - 1e-9 : o.dir * (p - o.px) >= -1e-9;
      if (hit) { const px = o.type === 'limit' ? o.px : roundTick(Math.max(o.dir * p, o.dir * o.px) * o.dir + o.dir * k, k); paperOpen(P, o.dir, o.qty, px, t, o.stopT, o.tgtT, o.meta); return { open: P.pos }; }
      return null;
    }
    const o = P.pos; if (!o) return null; const go = o.dir * (p - o.px) / k; if (go > o.mfe) o.mfe = Math.round(go); if (go < o.mae) o.mae = Math.round(go);
    if (o.stop != null && o.dir * (p - o.stop) <= 1e-9) return { close: paperClose(P, roundTick(Math.min(o.dir * p, o.dir * o.stop) * o.dir - o.dir * k, k), t, 'stop') };
    if (o.tgt != null && o.dir * (p - o.tgt) >= k - 1e-9) return { close: paperClose(P, o.tgt, t, 'target') };
    return null;
  }
  function stats(T) {
    const n = T.length, w = T.filter(x => x.net > 0), l = T.filter(x => x.net <= 0), sum = (a) => a.reduce((s, x) => s + x.net, 0), gw = sum(w), gl = -sum(l); let eq = 0, pk = 0, dd = 0; const curve = T.map(x => { eq += x.net; pk = Math.max(pk, eq); dd = Math.max(dd, pk - eq); return eq; });
    const rs = T.map(x => x.r).filter(isNum); return { n, wins: w.length, rate: n ? w.length / n : NaN, net: sum(T), avgW: w.length ? gw / w.length : NaN, avgL: l.length ? gl / l.length : NaN, pf: gl > 0 ? gw / gl : NaN, exp: n ? sum(T) / n : NaN, avgR: rs.length ? mean(rs) : NaN, dd, curve, fees: T.reduce((s, x) => s + x.fees, 0) };
  }

  // ── Tradovate's tick chart: each trade is an offset from the packet's base time and base price; a print at the ask was a
  // buyer, at the bid a seller
  function tvTicks(c, tick, prev) {
    const out = [], ts = c.ts > 0 ? c.ts : tick; let lp = prev;
    for (const x of c.tks || []) {
      if (!x || !isNum(+x.p) || !isNum(+c.bp) || !isNum(+c.bt)) continue; const p = roundTick((+c.bp + +x.p) * ts, tick), t = +c.bt + (+x.t || 0), s = +x.s || 1; if (!(p > 0)) continue;
      let side = 0; if (x.a != null && +x.p >= +x.a) side = 1; else if (x.b != null && +x.p <= +x.b) side = -1; if (!side) side = !isNum(lp) || p >= lp ? 1 : -1; lp = p; const o = [t, p, s, side]; if (x.b != null && x.a != null) o.push(roundTick((+c.bp + +x.b) * ts, tick), roundTick((+c.bp + +x.a) * ts, tick), +x.bs || 0, +x.as || 0); out.push(o);
    }
    return out;
  }
  function tvBars(c) {
    return (c.bars || []).map(b => { const t = typeof b.timestamp === 'number' ? b.timestamp : Date.parse(b.timestamp), up = +b.upVolume || 0, dn = +b.downVolume || 0, bv = +b.bidVolume || 0, ov = +b.offerVolume || 0, v = up + dn || bv + ov; return { t, o: +b.open, h: +b.high, l: +b.low, c: +b.close, v, d: bv + ov > 0 ? ov - bv : up - dn, est: bv + ov > 0 ? 0 : 1, fp: null }; }).filter(b => b.t > 0 && b.h >= b.l && b.l > 0);
  }
  // a plain bar's buying and selling, guessed from where it closed in its range
  const estDelta = (o, h, l, c, v) => (h > l ? Math.round(v * (2 * (c - l) / (h - l) - 1) * 0.35) : 0);

  return { isNum, clamp, mean, pctl, SPEC, roundTick, etMin, etDay, dayStr, dayNum, dow, mktDay, etMs, tradeDay, isRth, ptMin, hm, hmA, RTH0, RTH1, frontMonth, mkBase, setHist, addTick, buildTf, tickTf, sma, vwap, cvd, profile, dayLevels, mkBig, bigTick, bigEnd, bigThr, bigAt, bigRate, mkAbs, absTick, bsGamma, gex, parseWins, score, mkPaper, paperOpen, paperClose, paperTick, stats, tvTicks, tvBars, estDelta };
})();
if (typeof module !== 'undefined' && module.exports) { module.exports = E; return; }

/* ============================================================
 * HOME: the web page, or a Tampermonkey script on Tradovate's page
 * ============================================================ */
const { isNum, clamp } = E;
const PAGE = typeof unsafeWindow !== 'undefined' ? unsafeWindow : window;
const TV = /(^|\.)(tradovate|ninjatrader)\.com$/i.test(location.hostname) || !!PAGE.__HC_MIC_TV_TEST;
const hasGM = typeof GM_getValue === 'function' && typeof GM_setValue === 'function';
const store = {
  get(k, d) { try { if (hasGM) { const v = GM_getValue(k); return v === undefined || v === null ? d : v; } const s = localStorage.getItem(k); return s == null ? d : JSON.parse(s); } catch (e) { return d; } },
  set(k, v) { try { if (hasGM) GM_setValue(k, v); else localStorage.setItem(k, JSON.stringify(v)); return true; } catch (e) { return false; } }
};
// the Tradier token: this app's own if one was typed here, else the one 525 already saved on this device (the same site)
const token = () => String(store.get('hc_mic_tradier_key', '') || store.get('hc_coil_tradier_key', '') || '').trim();
const sleep = (ms) => new Promise(r => setTimeout(r, ms));

function http(url, opt) {
  opt = opt || {};
  if (typeof GM_xmlhttpRequest === 'function') return new Promise((res, rej) => GM_xmlhttpRequest({ method: opt.method || 'GET', url, headers: opt.headers || {}, timeout: 25000, onload: r => res({ status: r.status, text: r.responseText }), onerror: () => rej(new Error('Couldn\'t connect')), ontimeout: () => rej(new Error('Timed out')) }));
  const c = new AbortController(), to = setTimeout(() => c.abort(), 25000);
  return fetch(url, { method: opt.method || 'GET', headers: opt.headers || {}, signal: c.signal, cache: 'no-store' }).then(async r => ({ status: r.status, text: await r.text() })).catch(e => { throw new Error(e && e.name === 'AbortError' ? 'Timed out' : 'Couldn\'t connect'); }).finally(() => clearTimeout(to));
}
async function tradier(path, params, method) {
  const tk = token(); if (!tk) throw new Error('Add your Tradier token in Settings');
  const u = 'https://api.tradier.com/v1' + path + (params ? '?' + new URLSearchParams(params) : '');
  for (let i = 0; ; i++) {
    let r; try { r = await http(u, { method, headers: { Authorization: 'Bearer ' + tk, Accept: 'application/json' } }); } catch (e) { if (i < 1) { await sleep(1200); continue; } throw new Error('Couldn\'t reach Tradier: ' + e.message.toLowerCase()); }
    if (r.status === 401 || r.status === 403) throw new Error('Tradier turned the token down');
    if ((r.status === 429 || r.status >= 500) && i < 2) { await sleep(1500 * (i + 1)); continue; }
    if (r.status < 200 || r.status >= 300) throw new Error('Tradier answered ' + r.status);
    try { return JSON.parse(r.text); } catch (e) { throw new Error('Tradier\'s answer couldn\'t be read'); }
  }
}
const arr = (x) => (Array.isArray(x) ? x : x == null || x === 'null' ? [] : [x]);

/* ============================================================
 * FEEDS. Each one calls: H.hist(bars, at), H.back(ticks), H.tick(t, p, size, side), H.quote({bid, ask, bs, as}), H.state(kind, words)
 * and answers now() (its own clock) and stop()
 * ============================================================ */

// ── PRACTICE: a made-up tape with a made-up order book behind it. Nothing in it is steered toward the score: what follows
// an absorption or a big trade is a coin flip, so it teaches the screen, not an edge
function simFeed(inst, H, opt) {
  const sp = E.SPEC[inst], tk = sp.tick; let seed = (opt.seed || Date.now()) >>> 0;
  const R = () => { seed = (seed + 0x6D2B79F5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
  const G = () => Math.sqrt(-2 * Math.log(1 - R())) * Math.cos(6.283185307 * R());
  let day = E.etDay(Date.now()); while (!E.mktDay(day)) day--;
  const startMin = opt.start === 'open' ? 570 : 690, t0 = E.etMs(day, startMin), pre = opt.start === 'open' ? 5 : 45;
  // how busy and how jumpy each minute of the day usually is
  const act = (m) => (m >= 570 && m < 960 ? (m < 600 ? 1.9 : m < 660 ? 1.25 : m < 720 ? 0.9 : m < 840 ? 0.62 : m < 900 ? 0.85 : 1.3) : m >= 480 && m < 570 ? 0.32 : 0.14);
  const bars = []; let p = sp.base * (1 + (R() - 0.5) * 0.02), days = [], d = day; while (days.length < 5) { if (E.mktDay(d)) days.unshift(d); d--; }
  const base1 = inst === 'MNQ' ? 26 : 5.2; let drift = 0, anchor = p;
  for (const dd of days) for (let m = -360; m < 1020; m++) {
    const t = E.etMs(dd, 0) + m * 6e4; if (t >= t0 - pre * 6e4) break; const a = act(((m % 1440) + 1440) % 1440), sg = base1 * Math.sqrt(a) * tk * 1.6;
    if (R() < 0.012) drift = G() * sg * 0.22; if (R() < 0.01) anchor = p; const o = p; let h = o, l = o, c = o; for (let i = 0; i < 6; i++) { c += G() * sg * 0.41 + drift / 6 - (c - anchor) * 0.0011; h = Math.max(h, c); l = Math.min(l, c); }
    p = c; const v = Math.round(4300 * a * (0.6 + R() * 0.9) * (0.7 + 0.5 * (h - l) / (sg * 1.6))), dl = Math.round(v * clamp((c - o) / (h - l + tk) * 0.22 + G() * 0.05, -0.5, 0.5));
    bars.push({ t, o: E.roundTick(o, tk), h: E.roundTick(h, tk), l: E.roundTick(l, tk), c: E.roundTick(c, tk), v, d: dl, est: 0, fp: null });
  }
  // the book: a queue at the bid and the ask; when one is used up, price steps
  let k = Math.round(p / tk), bq = sp.depth, aq = sp.depth, bias = 0, mood = 0, moodLeft = 0, clock = t0 - pre * 6e4, side0 = 1, iceT = 0, ice = 0, burst = 0, slowK = k, iceLeft = 0, iceAt = 0; const iceOff = () => { iceT = 0; ice = 0; iceLeft = 0; };
  const q0 = () => Math.max(2, Math.round(sp.depth * (0.35 + 1.3 * R())));
  const size = () => { const u = R(); if (u < 0.58) return 1; if (u < 0.78) return 2; if (u < 0.92) return 3 + Math.floor(R() * 5); if (u < 0.988) return 8 + Math.floor(R() * 14); return Math.round(22 * Math.pow(R() + 0.0005, -0.42)); };
  function one(emit) {
    const a = act(E.etMin(clock)), rate = (inst === 'MNQ' ? 26 : 23) * a * (burst > 0 ? 2.6 : 1); clock += -Math.log(1 - R()) / rate * 1e3; const dt = 1 / rate;
    burst -= dt; if (R() < dt / 95) burst = 4 + R() * 14; moodLeft -= dt; if (moodLeft <= 0) { moodLeft = 60 + R() * 420; mood = G() * 0.016; }
    slowK += (k - slowK) * dt / 900; bias = bias * 0.998 + G() * 0.0013;
    if (iceT > 0) { iceT -= dt; if (iceT <= 0) iceOff(); } else if (R() < dt / 420) { iceT = 14 + R() * 14; burst = Math.max(burst, iceT * 0.8); const s = R() < 0.5 ? 1 : -1; iceLeft = sp.depth * (50 + R() * 90); iceAt = s > 0 ? k + 1 : k; ice = s * 0.36; }
    side0 = R() < 0.42 ? side0 : R() < 0.5 + clamp(mood + bias + ice - clamp((k - slowK) / (sp.depth > 30 ? 900 : 3600), -0.03, 0.03), -0.45, 0.45) ? 1 : -1; const s = side0; let n = Math.min(size(), 400), left = n; const px = (s > 0 ? k + 1 : k) * tk;
    emit(Math.round(clock), E.roundTick(px, tk), n, s, k * tk, (k + 1) * tk, Math.max(1, Math.round(Math.min(bq, 9e3) + (iceT > 0 && ice < 0 && k <= iceAt ? iceLeft * 0.06 : 0))), Math.max(1, Math.round(Math.min(aq, 9e3) + (iceT > 0 && ice > 0 && k + 1 >= iceAt ? iceLeft * 0.06 : 0))));
    const held = iceT > 0 && s * ice > 0 && (s > 0 ? k + 1 >= iceAt : k <= iceAt); if (held && (s > 0 ? aq : bq) - left <= 0 && iceLeft > 0) { iceLeft -= left; if (s > 0) aq = q0(); else bq = q0(); return; }   // someone standing there refills the queue
    if (s > 0) { aq -= left; while (aq <= 0) { k += sp.step > 1 ? 1 + Math.floor(R() * sp.step) : 1; aq = q0(); bq = q0(); if (iceT > 0 && ice > 0 && k >= iceAt) { if (iceLeft > 0) k = iceAt - 1; else iceOff(); } } } else { bq -= left; while (bq <= 0) { k -= sp.step > 1 ? 1 + Math.floor(R() * sp.step) : 1; bq = q0(); aq = q0(); if (iceT > 0 && ice < 0 && k < iceAt) { if (iceLeft > 0) k = iceAt; else iceOff(); } } }
  }
  H.hist(bars, t0 - pre * 6e4); const back = []; while (clock < t0) one((...a) => back.push(a)); H.back(back);
  let sim = t0, last = performance.now(), on = true, speed = opt.speed || 1, paused = false, end = E.etMs(day, 960);
  const loop = setInterval(() => {
    const w = performance.now(), dt = Math.min(1000, w - last); last = w; if (!on || paused || document.hidden) return; if (sim >= end) { H.state('sim', 'the practice day is over: start another'); return; }
    sim += dt * speed; let g = 0; while (clock < sim && g++ < 6000) one((t, x, n, s, b, a, bs, as) => { H.quote({ bid: b, ask: a, bs, as, t }); H.tick(t, x, n, s); });
  }, 60);
  H.state('sim', 'made-up prices');
  return { kind: 'sim', unit: '', now: () => (paused || sim >= end || document.hidden ? sim : sim + Math.min(90, performance.now() - last) * speed), stop() { on = false; clearInterval(loop); }, speed(v) { if (v != null) speed = v; return speed; }, pause(v) { if (v != null) paused = v; return paused; } };
}

// ── SPY or QQQ from Tradier, scaled to the index: real trades in the fund that tracks it, not the futures tape
const trTime = (x) => { const s = +x.timestamp; if (s > 1e12) return s; if (s > 1e9) return s * 1000; const m = /^(\d{4})-(\d\d)-(\d\d)[T ](\d\d):(\d\d)(?::(\d\d)(\.\d+)?)?/.exec(String(x.time || x.date || '')); if (!m) return NaN; return E.etMs(E.dayNum(m[1] + '-' + m[2] + '-' + m[3]), +m[4] * 60 + +m[5]) + (+m[6] || 0) * 1e3 + Math.round((+m[7] || 0) * 1e3); };
const etS = (ms) => { const m = E.etMin(ms); return E.dayStr(E.etDay(ms)) + ' ' + String(Math.floor(m / 60)).padStart(2, '0') + ':' + String(m % 60).padStart(2, '0'); };
async function etfRatio(sp) {
  const j = await tradier('/markets/quotes', { symbols: sp.etf + ',' + sp.idx }), q = {}; arr(j && j.quotes && j.quotes.quote).forEach(x => { q[x.symbol] = x; });
  const e = q[sp.etf], i = q[sp.idx], pe = e && (+e.prevclose || +e.last), pi = i && (+i.prevclose || +i.last); const r = pe > 0 && pi > 0 ? pi / pe : NaN;
  return { ratio: r > sp.ratio * 0.7 && r < sp.ratio * 1.4 ? r : sp.ratio, exact: isNum(r), last: e ? +e.last : NaN };
}
async function etfBars(sp, ratio, from, to) {
  const j = await tradier('/markets/timesales', { symbol: sp.etf, interval: '1min', start: etS(from), end: etS(to), session_filter: 'all' }), f = (x) => E.roundTick(+x * ratio, sp.tick);
  return arr(j && j.series && j.series.data).map(b => { const o = f(b.open), h = f(b.high), l = f(b.low), c = f(b.close), v = +b.volume || 0; return { t: Math.floor(trTime(b) / 6e4) * 6e4, o, h, l, c, v, d: E.estDelta(o, h, l, c, v), est: 1, fp: null }; }).filter(b => b.t > 0 && b.l > 0 && b.v > 0).sort((a, b) => a.t - b.t);
}
async function etfTicks(sp, ratio, a, b) {
  const j = await tradier('/markets/timesales', { symbol: sp.etf, interval: 'tick', start: etS(a), end: etS(b + 6e4), session_filter: 'all' }); let last = NaN, ls = 1;
  return arr(j && j.series && j.series.data).map(x => ({ t: trTime(x), p: +x.price || +x.last || +x.close, v: +x.volume || +x.size || 0, bid: +x.bid || 0, ask: +x.ask || 0 })).filter(x => x.t >= a && x.t < b && x.p > 0 && x.v > 0).sort((x, y) => x.t - y.t)
    .map(x => { let s = x.ask > 0 && x.p >= x.ask ? 1 : x.bid > 0 && x.p <= x.bid ? -1 : 0; if (!s) s = x.p > last ? 1 : x.p < last ? -1 : ls; last = x.p; ls = s; return [x.t, E.roundTick(x.p * ratio, sp.tick), x.v, s]; });
}
const mktOpen = (ms) => { const d = E.etDay(ms), m = E.etMin(ms); return E.mktDay(d) && m >= 240 && m < 1200; };
function etfFeed(inst, H) {
  const sp = E.SPEC[inst]; let on = true, ws = null, tries = 0, timer = 0, ratio = sp.ratio, last = NaN, ls = 1, lastMsg = 0;
  const live = async () => {
    if (!on) return; if (!mktOpen(Date.now())) { H.state('shut', sp.etf + ' isn\'t trading right now: this is the last session'); timer = setTimeout(live, 60e3); return; }
    try {
      H.state('wait', 'connecting to ' + sp.etf); const j = await tradier('/markets/events/session', null, 'POST'), sid = j && j.stream && j.stream.sessionid; if (!sid) throw new Error('Tradier didn\'t open a stream'); if (!on) return;
      ws = new WebSocket('wss://ws.tradier.com/v1/markets/events');
      ws.onopen = () => { tries = 0; lastMsg = Date.now(); ws.send(JSON.stringify({ symbols: [sp.etf], sessionid: sid, filter: ['quote', 'timesale'], linebreak: true, validOnly: true })); H.state('etf', sp.etf + ' × ' + ratio.toFixed(2)); };
      ws.onmessage = (ev) => { lastMsg = Date.now(); String(ev.data || '').split('\n').forEach(line => { if (!line.trim()) return; let m; try { m = JSON.parse(line); } catch (e) { return; }
        if (m.type === 'quote') { const bid = +m.bid, ask = +m.ask; if (bid > 0 && ask > 0) H.quote({ bid: E.roundTick(bid * ratio, sp.tick), ask: E.roundTick(ask * ratio, sp.tick), bs: +m.bidsz || 0, as: +m.asksz || 0 }); return; }
        if (m.type !== 'timesale' || String(m.cancel) === 'true' || String(m.correction) === 'true') return; const p = +m.last, s = +m.size, b = +m.bid, a = +m.ask; if (!(p > 0 && s > 0)) return;
        let sd = a > 0 && p >= a ? 1 : b > 0 && p <= b ? -1 : 0; if (!sd) sd = p > last ? 1 : p < last ? -1 : ls; last = p; ls = sd; H.tick(+m.date || Date.now(), E.roundTick(p * ratio, sp.tick), s, sd); }); };
      ws.onclose = () => { ws = null; if (!on) return; tries++; H.state('wait', 'the stream dropped: reconnecting'); timer = setTimeout(live, Math.min(60e3, 3e3 * Math.pow(2, tries - 1))); };
    } catch (e) { if (!on) return; tries++; H.state('err', e.message); timer = setTimeout(live, Math.min(120e3, 8e3 * tries)); }
  };
  const begin = async () => {
    try {
      H.state('wait', 'reading ' + sp.etf); const r = await etfRatio(sp); if (!on) return; ratio = r.ratio; const now = Date.now(), bars = await etfBars(sp, ratio, now - 8 * 864e5, now); if (!on) return;
      if (!bars.length) throw new Error('Tradier sent no ' + sp.etf + ' bars'); const end = mktOpen(now) ? now : bars[bars.length - 1].t + 6e4, from = Math.floor((end - 15 * 60e3) / 6e4) * 6e4; let tk = [];
      try { tk = await etfTicks(sp, ratio, from, end); } catch (e) { tk = []; } if (!on) return; const cut = tk.length ? from : end; H.hist(bars.filter(b => b.t < cut), now); if (tk.length) H.back(tk); live();
    } catch (e) { if (on) { H.state('err', e.message); H.fail(); if (!/token/i.test(e.message)) timer = setTimeout(begin, 20e3); } }
  };
  begin();
  const wd = setInterval(() => { if (ws && ws.readyState === 1 && Date.now() - lastMsg > 45e3 && E.isRth(Date.now())) { try { ws.close(); } catch (e) { /* gone */ } } }, 15e3);
  return { kind: 'etf', unit: 'sh', now: () => Date.now(), stop() { on = false; clearTimeout(timer); clearInterval(wd); if (ws) { ws.onclose = null; try { ws.close(); } catch (e) { /* gone */ } } }, ratio: () => ratio };
}

// ── REPLAY: one of the last few sessions in SPY or QQQ, trade by trade, as fast or as slow as you like
function replayFeed(inst, H, opt) {
  const sp = E.SPEC[inst], day = E.dayNum(opt.day), t0 = E.etMs(day, opt.min || 570), tEnd = E.etMs(day, 960), Q = []; let qi = 0, on = true, sim = t0, speed = opt.speed || 1, paused = false, got = t0, busy = false, last = performance.now(), ready = false, ratio = sp.ratio, miss = 0;
  const more = async () => { if (busy || got >= tEnd || !on) return; busy = true; try { const b = Math.min(tEnd, got + 10 * 60e3), x = await etfTicks(sp, ratio, got, b); if (!on) return; for (const q of x) Q.push(q); got = b; miss = x.length ? 0 : miss + 1; if (miss >= 3) { got = tEnd; H.state('err', 'Tradier has no trade-by-trade record for that day'); } } catch (e) { if (on) { H.state('err', e.message); await sleep(4000); } } finally { busy = false; } };
  (async () => { try { H.state('wait', 'reading ' + opt.day); ratio = (await etfRatio(sp)).ratio; const bars = await etfBars(sp, ratio, t0 - 7 * 864e5, t0); if (!on) return; const pre = opt.min > 575 ? await etfTicks(sp, ratio, t0 - 20 * 60e3, t0) : []; if (!on) return; H.hist(bars.filter(b => b.t < (pre.length ? t0 - 20 * 60e3 : t0)), t0); if (pre.length) H.back(pre); await more(); if (!on) return; ready = true; last = performance.now(); if (miss < 3) H.state('replay', opt.day + ' in ' + sp.etf); } catch (e) { if (on) { H.state('err', e.message); H.fail && H.fail(e.message); } } })();
  const loop = setInterval(() => { const w = performance.now(), dt = Math.min(1000, w - last); last = w; if (!on || !ready || paused || document.hidden) return; if (got - sim < 6 * 60e3) more(); if (sim + dt * speed > got && got < tEnd) return; sim = Math.min(tEnd, sim + dt * speed);
    let g = 0; while (qi < Q.length && Q[qi][0] <= sim && g++ < 9000) { const x = Q[qi++]; H.tick(x[0], x[1], x[2], x[3]); } if (qi > 60000) { Q.splice(0, qi); qi = 0; } if (sim >= tEnd && qi >= Q.length) H.state('replay', 'that session is over'); }, 60);
  return { kind: 'replay', unit: 'sh', now: () => (paused || !ready || sim >= tEnd || document.hidden ? sim : sim + Math.min(90, performance.now() - last) * speed), stop() { on = false; clearInterval(loop); }, speed(v) { if (v != null) speed = v; return speed; }, pause(v) { if (v != null) paused = v; return paused; }, ratio: () => ratio };
}

// ── TRADOVATE'S OWN PAGE: the page's market-data connection, listened to as it arrives, plus one request on it for the
// recent bars and one for the trades. Nothing leaves this page, and nothing here can place an order
const TVX = { ws: null, id: 525000, wait: new Map(), subs: new Map(), last: null, seen: 0 };
function tvHook() {
  const WS = PAGE.WebSocket; if (!WS || WS.__hcMic) return;
  const W = function (url, prot) { const ws = prot === undefined ? new WS(url) : new WS(url, prot); try { ws.addEventListener('message', (e) => tvFrame(ws, e.data)); ws.addEventListener('close', () => { if (TVX.ws === ws) { TVX.ws = null; if (TVX.lost) TVX.lost(); } }); } catch (e) { /* leave their socket alone */ } return ws; };
  W.prototype = WS.prototype; ['CONNECTING', 'OPEN', 'CLOSING', 'CLOSED'].forEach(k => { W[k] = WS[k]; }); W.__hcMic = true;
  try { PAGE.WebSocket = W; } catch (e) { /* the page locked it */ }
}
function tvFrame(ws, data) {
  if (typeof data !== 'string' || data.charCodeAt(0) !== 97) return; let a; try { a = JSON.parse(data.slice(1)); } catch (e) { return; } if (!Array.isArray(a)) return;
  for (const f of a) {
    if (!f) continue;
    if (f.e === 'md' || f.e === 'chart') { if (TVX.ws !== ws && (!TVX.ws || TVX.ws.readyState !== 1)) { TVX.ws = ws; if (TVX.found) TVX.found(); } }
    if (f.i != null && TVX.wait.has(f.i)) { const w = TVX.wait.get(f.i); TVX.wait.delete(f.i); w(f); }
    if (f.e === 'chart' && f.d) for (const c of arr(f.d.charts)) { const s = TVX.subs.get(c.id); if (s) s(c); else if (c && (c.tks || c.bars)) { TVX.early = TVX.early || []; TVX.early.push(c); if (TVX.early.length > 60) TVX.early.shift(); } }
  }
}
function tvAsk(ep, body) { return new Promise((res, rej) => { const ws = TVX.ws; if (!ws || ws.readyState !== 1) return rej(new Error('Tradovate\'s data connection isn\'t open')); const id = ++TVX.id, to = setTimeout(() => { TVX.wait.delete(id); rej(new Error('Tradovate didn\'t answer')); }, 15e3); TVX.wait.set(id, (f) => { clearTimeout(to); const er = f.d && f.d.errorText; if (f.s !== 200 || er) rej(new Error(er || 'Tradovate answered ' + f.s)); else res(f.d || {}); }); ws.send(ep + '\n' + id + '\n\n' + JSON.stringify(body)); }); }
function tvFeed(inst, H, opt) {
  const sp = E.SPEC[inst], root = opt.flow === 'big' ? sp.big : sp.sym, sym = opt.contract || root + E.frontMonth(Date.now()); let on = true, ids = [], prev = NaN, timer = 0, tries = 0, seenT = 0, got = 0, wd = 0;
  const cancel = () => { ids.forEach(i => { TVX.subs.delete(i); if (TVX.ws && TVX.ws.readyState === 1) try { TVX.ws.send('md/cancelChart\n' + (++TVX.id) + '\n\n' + JSON.stringify({ subscriptionId: i })); } catch (e) { /* gone */ } }); ids = []; };
  const chart = async (desc, n, on1) => { const r = await tvAsk('md/getChart', { symbol: sym, chartDescription: desc, timeRange: { asMuchAsElements: n } }); const my = [r.subscriptionId, r.historicalId, r.realtimeId].filter(x => x != null); my.forEach(i => { ids.push(i); TVX.subs.set(i, on1); }); const e = TVX.early || []; TVX.early = e.filter(c => { if (my.includes(c.id)) { on1(c); return false; } return true; }); return my; };
  const go = async () => {
    if (!on) return; if (!TVX.ws || TVX.ws.readyState !== 1) { H.state('wait', 'open a chart in Tradovate so its data starts'); return; }
    clearTimeout(timer); cancel(); got = 0;
    try {
      H.state('wait', 'reading ' + sym); let bars = [], end = null; const done = new Promise(r => { end = r; });
      await chart({ underlyingType: 'MinuteBar', elementSize: 1, elementSizeUnit: 'UnderlyingUnits', withHistogram: false }, 7000, (c) => { if (c.eoh) end(); const b = E.tvBars(c); if (b.length) { bars = bars.concat(b); if (bars.length > 3000) setTimeout(end, 1500); } });
      await Promise.race([done, sleep(6000)]); if (!on) return; cancel(); const by = new Map(); bars.forEach(b => by.set(b.t, b)); bars = Array.from(by.values()).sort((a, b) => a.t - b.t);
      const hold = []; let open = false; const deal = (c) => { const x = E.tvTicks(c, sp.tick, prev); if (!x.length) return; prev = x[x.length - 1][1]; got += x.length; TVX.seen = Date.now(); if (!open) { for (const q of x) hold.push(q); return; } for (const q of x) if (q[0] >= seenT) { seenT = q[0]; if (q.length > 4) H.quote({ bid: q[4], ask: q[5], bs: q[6], as: q[7], t: q[0] }); H.tick(q[0], q[1], q[2], q[3]); } };
      await chart({ underlyingType: 'Tick', elementSize: 1, elementSizeUnit: 'UnderlyingUnits', withHistogram: false }, 12000, deal); await sleep(2500); if (!on) return;
      hold.sort((a, b) => a[0] - b[0]); const f = hold.length ? Math.ceil(hold[0][0] / 6e4) * 6e4 : 0, back = hold.filter(q => q[0] >= f), at = Date.now(); if (!bars.length && !hold.length) throw new Error('Tradovate sent nothing for ' + sym);
      H.hist(back.length ? bars.filter(b => b.t < f) : bars, back.length ? f : at); if (back.length) { H.back(back); seenT = back[back.length - 1][0]; } open = true; tries = 0; H.state('tv', sym);
    } catch (e) { if (!on) return; tries++; H.state('err', e.message); if (tries < 6) timer = setTimeout(go, 20e3 * tries); }   // a few slow retries only: Tradovate limits how often a page may ask
  };
  TVX.found = () => { if (on) { clearTimeout(timer); timer = setTimeout(go, 1200); } }; TVX.lost = () => { if (on) H.state('wait', 'Tradovate\'s connection dropped: waiting for it to come back'); };
  timer = setTimeout(go, 50); wd = setInterval(() => { if (got && TVX.seen && Date.now() - TVX.seen > 90e3 && E.isRth(Date.now())) H.state('stale', 'no trades for over a minute: reload Tradovate if its own chart is moving'); }, 10e3);
  return { kind: 'tv', unit: '', now: () => Date.now(), stop() { on = false; clearTimeout(timer); clearInterval(wd); cancel(); TVX.found = TVX.lost = null; }, sym: () => sym };
}

// ── gamma: SPY's or QQQ's nearest option expirations, in the fund's prices
async function readGex(inst, n) {
  const sp = E.SPEC[inst], q = await tradier('/markets/quotes', { symbols: sp.etf + ',' + sp.idx }), by = {}; arr(q.quotes && q.quotes.quote).forEach(x => { by[x.symbol] = x; }); const spot = +(by[sp.etf] || {}).last; if (!(spot > 0)) throw new Error('No ' + sp.etf + ' price');
  const ex = await tradier('/markets/options/expirations', { symbol: sp.etf, includeAllRoots: 'true' }), now = Date.now(), today = E.etDay(now), list = arr(ex.expirations && ex.expirations.date).map(String).filter(d => { const k = E.dayNum(d); return k > today || (k === today && E.etMin(now) < 960); }).slice(0, n || 5);
  if (!list.length) throw new Error('No ' + sp.etf + ' expirations'); const opts = [];
  for (const d of list) { const c = await tradier('/markets/options/chains', { symbol: sp.etf, expiration: d, greeks: 'true' }), T = Math.max(0.25 / 365, (E.etMs(E.dayNum(d), 960) - now) / 31536e6);
    arr(c.options && c.options.option).forEach(o => { const K = +o.strike, g = o.greeks || {}; if (Math.abs(K / spot - 1) > 0.1) return; opts.push({ exp: d, type: o.option_type === 'call' ? 'C' : 'P', K, oi: +o.open_interest || 0, vol: +o.volume || 0, iv: +g.mid_iv || +g.smv_vol || +g.ask_iv || 0, T }); }); }
  return { opts, spot, exps: list, at: now, etf: sp.etf };
}
async function readNews() {
  const u = hasGM || TV ? 'https://hyphen-c.github.io/coil/ff/thisweek.json' : '../ff/thisweek.json', r = await http(u); if (r.status !== 200) throw new Error('calendar ' + r.status);
  return JSON.parse(r.text).filter(x => x && x.country === 'USD' && (x.impact === 'High' || x.impact === 'Medium')).map(x => ({ t: Date.parse(x.date), title: String(x.title || '').slice(0, 60), hi: x.impact === 'High', f: String(x.forecast || ''), pv: String(x.previous || '') })).filter(x => x.t > 0).sort((a, b) => a.t - b.t);
}

/* ============================================================
 * STATE
 * ============================================================ */
const DEF = {
  inst: 'MES', tf: 60, feed: '', mode: 'big', span: 300, heat: 'vol', lead: 0, pane: {}, vp: null, lv: null, ls: null, half: 0, page: 'desk', tab: 'flow', mtab: 'chart', side: 'auto', maxRisk: 20, dayLoss: 40, maxLoss: 3, maxQty: 1, fee: 0.94, wins: '6:35-9:30, 11:00-12:45', flat: '12:55',
  vwA: 'rth', bubRate: 3, bubMan: 0, bubSize: 1, absSens: 0.95, cand: 'glow', bub: 'neon', sound: true, volume: 0.5, alBig: false, alAbs: true, alLv: true, alScore: true, flow: 'own', contract: '', start: 'late', speed: 1, gexN: 5, gexBy: 'oi', dock: 'hide', stopT: {}, tgtT: {}, repMin: 510,
  ov: { vwap: 1, vwb: 1, ma: 1, gexb: 1, abs: 1, cvd: 1, dlt: 1, sess: 1, eth: 1 }
};
const saved = store.get('hc_mic_settings', null) || {};
const S = Object.assign({}, DEF, saved, { ov: Object.assign({}, DEF.ov, saved.ov || {}), stopT: Object.assign({}, saved.stopT), tgtT: Object.assign({}, saved.tgtT), pane: Object.assign({}, saved.pane) });
if (!E.SPEC[S.inst]) S.inst = 'MES'; S.page = 'desk'; S.mtab = 'chart';
let saveT = 0; const save = () => { clearTimeout(saveT); saveT = setTimeout(() => store.set('hc_mic_settings', S), 200); };
let TR = store.get('hc_mic_trades', []); if (!Array.isArray(TR)) TR = [];
const spec = () => E.SPEC[S.inst];
const TFS = [[15, '15s'], [30, '30s'], [60, '1m'], [120, '2m'], [180, '3m'], [300, '5m'], [900, '15m']];
const CAND = { glow: ['Blue glow', '#5ec8ff', '#1f4fd6', '#8ad8ff', '#3a6cf0'], teal: ['Teal and red', '#26a69a', '#ef5350', '#26a69a', '#ef5350'], cyan: ['Cyan and magenta', '#00e5ff', '#e040fb', '#00e5ff', '#e040fb'], bw: ['White and black', '#ffffff', '#000000', '#f0f0f0', '#8a94a8'], plain: ['Plain gray', '#b4b8c2', '#4c5568', '#b4b8c2', '#7b8498'] };
const BUB = { neon: ['Neon teal and pink', '#19e3c8', '#ff3d9a'], gr: ['Green and red', '#00e676', '#ff3b4e'], gp: ['Green and purple', '#00e676', '#c04bff'], bo: ['Blue and orange', '#3ea6ff', '#ff9800'] };
const C = { txt: '#e3eeff', dim: '#9db8e6', faint: '#7f97c6', axis: '#9cc4ff', vwap: '#ff9800', abs: '#f7ff3c', m5u: '#6ec6ff', m5d: '#3d6df0', m25u: '#19e3c8', m25d: '#b86bff', up: '#19e3c8', dn: '#ff5ca8' };
const LVC = { pd: '#8fb4ff', pp: '#6f88b8', on: '#b48bff', op: '#c9d3e1', or: '#ffd54f', ib: '#ffb74d', tp: '#ffe08a', lv: '#6b7fb5', cw: '#22e08a', pw: '#ff5ca8', fl: '#facc15', vw: '#ff9800' };

const A = {};   // everything about the market being shown; rebuilt when the ticker or the source changes
function reset() {
  const sp = spec(); Object.assign(A, { inst: S.inst, R: [], ov5: null, B: E.mkBase(sp.tick), full: [], bars: [], m1: [], m5: [], m15: [], G: E.mkBig(60), Ab: E.mkAbs(sp.abs, sp.tick), Fl: [], q: null, dl: { list: [] }, gexRaw: A.gexRaw && A.gexRaw.inst === S.inst && !A.gexRaw.sim ? A.gexRaw : null, gx: null, sc: null, vw: null, atr: NaN, st: ['wait', ''], ready: false, sid: '', tape: [], spd: [], spdAt: 0, scoreHi: { long: 0, short: 0 }, lvAt: {}, ovl: null, chg0: NaN });
  A.G.rate = S.bubRate; A.G.man = S.bubMan; A.Ab.sens = S.absSens; A.P = E.mkPaper(sp, S.fee); A.bars = A.full;
}
const now = () => (A.feed ? A.feed.now() : (A.B && A.B.lastT) || Date.now());
const live = () => A.feed && (A.feed.kind === 'etf' || A.feed.kind === 'tv');

function onTick(t, p, s, side, quiet) {
  E.addTick(A.B, t, p, s, side); rollTick(t, p, s, side);
  if (!quiet) { if (E.tickTf(A.full, A.B, S.tf, t, p, s, side)) { const b = A.full[A.full.length - 1]; if (A.bars === A.full) A.newBar = true; else if (E.isRth(b.t)) { A.bars.push(b); A.newBar = true; } } E.tickTf(A.m1, A.B, 60, t, p, s, side); E.tickTf(A.m5, A.B, 300, t, p, s, side); E.tickTf(A.m15, A.B, 900, t, p, s, side); }
  E.bigTick(A.G, t, p, s, side, quiet ? null : onBig); E.absTick(A.Ab, t, p, s, side, (ev) => { markAbs(ev); if (!quiet) onAbs(ev); });
  const F = A.Fl; F.push([t, s, side]); if (F.length > 400 && F[0][0] < t - 330e3) { let i = 0; while (i < F.length && F[i][0] < t - 300e3) i++; F.splice(0, i); }
  if (!quiet) { const r = E.paperTick(A.P, t, p, A.q); if (r) onPaper(r); V.dirty = true; }
}
// the biggest print of an absorption turns yellow; its rim keeps the side that was swallowed
function markAbs(ev) { let best = null; const L = A.G.list; for (let i = L.length - 1; i >= 0 && L[i].t > ev.t - 16e3; i--) if (L[i].side === ev.agg && Math.abs(L[i].p - ev.p) <= A.Ab.prog && (!best || L[i].s > best.s)) best = L[i]; if (best) { best.abs = 1; best.ev = ev; } else L.push({ t: ev.t, p: ev.p, s: ev.vol, side: ev.agg, abs: 1, ev, syn: 1 }); }
// full: every bar. bars: the ones on the chart, which with overnight off are only 6:30 to 1:00. The averages and VWAP are worked out on all of them
const rebuild = () => { A.full = E.buildTf(A.B, S.tf); A.bars = S.ov.eth ? A.full : A.full.filter(x => E.isRth(x.t)); A.ovl = null; V.dirty = true; };
const rebuildAll = () => { A.m1 = E.buildTf(A.B, 60); A.m5 = E.buildTf(A.B, 300); A.m15 = E.buildTf(A.B, 900); rebuild(); };

const H = {
  hist(b, at) { E.setHist(A.B, b, at); rebuildAll(); A.ready = true; slow(true); },
  back(tk) { for (const x of tk) { if (x.length > 4) rollQuote(x[0], x[4], x[5], x[6], x[7]); onTick(x[0], x[1], x[2], x[3], true); } E.bigRate(A.G, S.bubRate); rebuildAll(); A.ready = true; slow(true); },
  tick(t, p, s, side) { onTick(t, p, s, side, false); }, quote(q) { A.q = q; rollQuote(q.t || now(), q.bid, q.ask, q.bs, q.as); },
  state(k, w) { if (A.st[0] !== k || A.st[1] !== w) { A.st = [k, w]; ui(); } }, fail() { V.dirty = true; }
};
function hooks() { const me = {}; A.tok = me; const w = {}; Object.keys(H).forEach(k => { w[k] = (...a) => { if (A.tok === me) H[k](...a); }; }); return w; }
function startFeed(kind, opt) {
  opt = opt || {}; if (A.P && A.P.pos) finish(E.paperClose(A.P, A.B.last, now(), 'source changed')); if (A.feed) A.feed.stop(); A.feed = null; reset(); V.pan = 0; V.te = null; V.auto = true; const h = hooks(); S.feed = kind; save();
  if (kind === 'etf') { A.feed = etfFeed(S.inst, h); A.sid = 'etf-' + E.dayStr(E.tradeDay(Date.now())); }
  else if (kind === 'tv') { A.feed = tvFeed(S.inst, h, { flow: S.flow, contract: S.contract }); A.sid = 'tv-' + E.dayStr(E.tradeDay(Date.now())); }
  else if (kind === 'replay') { A.repDay = opt.day || A.repDay || lastDays()[0]; A.feed = replayFeed(S.inst, h, { day: A.repDay, min: opt.min || S.repMin + 180, speed: S.speed }); A.sid = 'replay-' + A.repDay + '-' + Date.now(); }
  else { S.feed = 'sim'; A.sid = 'sim-' + Date.now(); A.feed = simFeed(S.inst, h, { start: S.start, speed: S.speed, seed: opt.seed || (PAGE.__HC_MIC_SEED | 0) || undefined }); }
  readG(true); if (A.ready) slow(true); ui(true);
}
function lastDays() { const o = []; let d = E.etDay(Date.now()); if (E.etMin(Date.now()) < 965) d--; while (o.length < 5) { if (E.mktDay(d)) o.push(E.dayStr(d)); d--; } return o; }

/* ---------------- gamma ---------------- */
const GX = { busy: false, at: 0, err: '' };
function simGexRaw() {   // practice only: made-up open interest around the made-up price
  const sp = spec(), spot = A.B.last / sp.ratio, opts = []; if (!(spot > 0)) return null; const c = Math.round(spot); let z = c * 7919; const R = () => { z = (z * 16807) % 2147483647; return z / 2147483647; }; const cw = c + 3 + Math.floor(R() * 3), pw = c - 3 - Math.floor(R() * 4);
  for (let e = 0; e < 5; e++) for (let K = c - 30; K <= c + 30; K++) { const b = (w, s) => Math.exp(-((K - w) * (K - w)) / (2 * s * s)); opts.push({ exp: 'day ' + e, type: 'C', K, T: (0.4 + e) / 365, iv: 0.13 + Math.abs(K / spot - 1), oi: Math.round(400 + 9000 * b(c + 6, 6) * R() + (K === cw ? 21000 : 0)), vol: Math.round(300 + 7000 * b(c + 2, 4) * R()) }); opts.push({ exp: 'day ' + e, type: 'P', K, T: (0.4 + e) / 365, iv: 0.14 + Math.abs(K / spot - 1), oi: Math.round(400 + 9000 * b(c - 6, 7) * R() + (K === pw ? 24000 : 0)), vol: Math.round(300 + 7000 * b(c - 2, 4) * R()) }); }
  return { opts, spot, exps: ['day 0', 'day 1', 'day 2', 'day 3', 'day 4'], at: Date.now(), etf: sp.etf, sim: 1, inst: S.inst };
}
async function readG(force) {
  const kind = A.feed && A.feed.kind; if (kind === 'sim') { if (force) { A.gexRaw = null; } return; }
  if (!token() || GX.busy || (!force && Date.now() - GX.at < 180e3) || (A.gexRaw && !force && !mktOpen(Date.now()))) return; GX.busy = true; GX.at = Date.now(); const inst = S.inst;
  try { const g = await readGex(inst, S.gexN); g.inst = inst; if (S.inst === inst && A.feed && A.feed.kind !== 'sim') { A.gexRaw = g; GX.err = ''; calcG(); } } catch (e) { GX.err = e.message; } finally { GX.busy = false; ui(); }
}
function calcG() {
  if (A.feed && A.feed.kind === 'sim' && !A.gexRaw && A.ready) A.gexRaw = simGexRaw();
  const r = A.gexRaw; if (!r || !A.ready) { A.gx = null; return; } const sp = spec();
  let f = A.feed.ratio ? A.feed.ratio() : r.sim ? sp.ratio : NaN, rough = false;
  if (!isNum(f)) { const k = 'hc_mic_ratio_' + S.inst; if (mktOpen(r.at) && Math.abs(Date.now() - r.at) < 6e4 && A.B.last > 0) { f = A.B.last / r.spot; store.set(k, f); } else if (r.f) f = r.f; else { f = store.get(k, NaN); if (!isNum(f)) { f = A.B.last / r.spot; rough = true; } } r.f = f; }
  const use = r.opts.filter(o => S.gexN !== 1 || o.exp === r.exps[0]).map(o => (S.gexBy === 'vol' ? Object.assign({}, o, { oi: o.vol }) : o)), spot = A.B.last / f, g = E.gex(use, spot); if (!g) { A.gx = null; return; }
  A.gx = { net: g.net, flip: g.flip ? E.roundTick(g.flip * f, sp.tick) : null, cw: g.cw ? E.roundTick(g.cw * f, sp.tick) : null, pw: g.pw ? E.roundTick(g.pw * f, sp.tick) : null, strikes: g.strikes.map(s => ({ K: s.K, p: s.K * f, c: s.c, pt: s.p, net: s.c - s.p })), f, rough, at: r.at, sim: r.sim, etf: r.etf, exps: r.exps };
}

/* ---------------- once a second: levels, score, alerts ---------------- */
let slowAt = 0, lvAt = 0;
function slow(force) {
  if (!A.ready) return; const w = performance.now(); if (!force && w - slowAt < 900) return; slowAt = w; const sp = spec(), t = now(), n1 = A.m1.length; if (!n1) return;
  if (A.G.cur && t - A.G.cur.t > 400) E.bigEnd(A.G, onBig);
  if (force || w - lvAt > 2500) { lvAt = w; A.dl = E.dayLevels(A.m1, sp.tick, t); calcG(); }
  const V1 = E.vwap(A.m1, S.vwA), i = n1 - 1; A.vwS = V1; const tr = A.m1.slice(-21, -1); A.atr = tr.length ? E.mean(tr.map(b => b.h - b.l)) : 4 * sp.tick; const back = Math.max(0, i - 15), same = isNum(V1.w[back]) && E.tradeDay(A.m1[back].t) === E.tradeDay(A.m1[i].t) && E.isRth(A.m1[back].t) === E.isRth(A.m1[i].t);
  A.vw = isNum(V1.w[i]) ? { p: V1.w[i], sd: V1.sd[i], slope: same ? (V1.w[i] - V1.w[back]) / Math.max(A.atr, sp.tick) : 0 } : null;
  A.ma = {}; [['m1', A.m1], ['m5', A.m5], ['m15', A.m15]].forEach(([k, b]) => { const x = b.slice(-80), a5 = E.sma(x, 5), a25 = E.sma(x, 25), j = x.length - 1; if (!isNum(a25[j])) { A.ma[k] = null; return; } let ago = 999, dir = 0; for (let q = j; q > 25; q--) { const s1 = Math.sign(a5[q] - a25[q]), s0 = Math.sign(a5[q - 1] - a25[q - 1]); if (s1 && s0 && s1 !== s0) { ago = j - q; dir = s1; break; } } A.ma[k] = { side: Math.sign(a5[j] - a25[j]), head: Math.sign(a25[j] - a25[j - 3]), ago, dir }; });
  // everything that counts as a level, for the score, the chart and the list
  const L = A.dl.list.slice(), add = (k, p, name, wt, col) => { if (isNum(p)) L.push({ k, p: E.roundTick(p, sp.tick), name, w: wt, col }); };
  if (A.vw) { add('VWAP', A.vw.p, 'VWAP', 1.5, 'vw'); if (A.vw.sd > 0) { add('+1σ', A.vw.p + A.vw.sd, 'VWAP, one deviation up', 0.5, 'vw'); add('−1σ', A.vw.p - A.vw.sd, 'VWAP, one deviation down', 0.5, 'vw'); add('+2σ', A.vw.p + 2 * A.vw.sd, 'VWAP, two deviations up', 1, 'vw'); add('−2σ', A.vw.p - 2 * A.vw.sd, 'VWAP, two deviations down', 1, 'vw'); } }
  if (A.gx) { add('Call wall', A.gx.cw, 'GEX call wall', 1.5, 'cw'); add('Put wall', A.gx.pw, 'GEX put wall', 1.5, 'pw'); add('γ flip', A.gx.flip, 'Gamma flip', 1, 'fl'); } A.lv = L;
  let b = 0, s = 0; const thr = E.bigThr(A.G); for (let q = A.G.list.length - 1; q >= 0 && A.G.list[q].t > t - 90e3; q--) { const x = A.G.list[q]; if (x.s >= thr && !x.syn) { if (x.side > 0) b += x.s; else s += x.s; } }
  const cl = A.m1.slice(-12, -1).map(x => x.c), five = A.m1.slice(-6), m5 = A.ma.m5, m1 = A.ma.m1; const nw = nextNews(t, true);
  A.sc = E.score({ last: A.B.last, tick: sp.tick, spec: sp, atr: A.atr, today: A.dl.today, vw: A.vw, levels: L, gex: A.gx, abs: A.Ab.ev, now: t, pt: E.ptMin(t), wins: E.parseWins(S.wins), news: nw, big: { b, s }, lastBar: A.m1[n1 - 2], crossed: (p, d) => cl.some(c => d * (c - p) < 0), came: cl.length ? E.mean(cl) : NaN, swingLo: Math.min(...five.map(x => x.l)), swingHi: Math.max(...five.map(x => x.h)), ma: m5 && m1 ? { side5: m5.side, x1: { ago: m1.ago, dir: m1.dir } } : null, qty: 1, fee: S.fee, maxRisk: S.maxRisk });
  const sec = A.Fl.filter(x => x[0] > t - 10e3).reduce((q, x) => q + x[1], 0) / 10; if (t - A.spdAt >= 10e3 || t < A.spdAt) { A.spdAt = t; A.spd.push(sec); if (A.spd.length > 180) A.spd.shift(); } A.speed = { now: sec, med: A.spd.length > 5 ? E.pctl(A.spd, 0.5) : NaN };
  const pd = A.dl.list.find(l => l.k === 'PDC'); A.chg0 = pd ? pd.p : NaN;
  if (!force) watch(t); if (A.P.pos && S.flat) { const f = E.parseWins(S.flat + '-13:30')[0]; if (f && E.ptMin(t) >= f[0] && E.ptMin(t) < 840 && E.isRth(t)) { flash('Flat by ' + E.hm(f[0]) + ': the practice trade was closed', 'cau'); finish(E.paperClose(A.P, A.B.last, t, 'end of day')); } }
  ui();
}

/* ---------------- alerts ---------------- */
let AC = null; function beep(f, n) { if (!S.sound) return; try { AC = AC || new (window.AudioContext || window.webkitAudioContext)(); if (AC.state === 'suspended') AC.resume(); for (let i = 0; i < (n || 1); i++) { const o = AC.createOscillator(), g = AC.createGain(), t = AC.currentTime + i * 0.13; o.frequency.value = f; o.type = 'sine'; g.gain.setValueAtTime(0.0001, t); g.gain.exponentialRampToValueAtTime(0.18 * S.volume + 0.0002, t + 0.01); g.gain.exponentialRampToValueAtTime(0.0001, t + 0.12); o.connect(g).connect(AC.destination); o.start(t); o.stop(t + 0.13); } } catch (e) { /* no sound here */ } }
const px = (p) => (isNum(p) ? p.toLocaleString('en-US', { minimumFractionDigits: 2, maximumFractionDigits: 2 }) : '—');
const unit = () => (A.feed && A.feed.unit === 'sh' ? ' sh' : '');
const qf = (s) => (s >= 1e6 ? (s / 1e6).toFixed(1) + 'M' : s >= 1e4 ? Math.round(s / 1e3) + 'K' : s >= 1e3 ? (s / 1e3).toFixed(1) + 'K' : String(Math.round(s)));
const sg = (x, d) => (x > 0 ? '+' : x < 0 ? '−' : '') + Math.abs(x).toFixed(d || 0);
const tks = (n) => sg(n) + (Math.abs(n) === 1 ? ' tick' : ' ticks');
const usd = (x, d) => (x < 0 ? '−$' : '$') + Math.abs(x).toFixed(d == null ? 2 : d);
const T12 = (ms, s) => E.hm(E.ptMin(ms)) + (s ? ':' + String(new Date(ms).getUTCSeconds()).padStart(2, '0') : '');
function onBig(b) { if (S.alBig && b.s >= E.bigThr(A.G) * 3) { beep(b.side > 0 ? 880 : 440); flash((b.side > 0 ? 'Big buy: ' : 'Big sell: ') + qf(b.s) + unit() + ' at ' + px(E.roundTick(b.p, spec().tick)), b.side > 0 ? 'ok' : 'bad'); } }
function onAbs(ev) { if (!S.alAbs) return; beep(ev.dir > 0 ? 1180 : 620, 2); flash('Absorption: ' + qf(ev.vol) + unit() + (ev.agg > 0 ? ' of buying' : ' of selling') + ' taken at ' + px(ev.p) + ' and price didn\'t ' + (ev.agg > 0 ? 'rise' : 'fall') + (ev.dir > 0 ? '. Leans up' : '. Leans down'), 'abs'); }
function watch(t) {
  if (S.alScore && A.sc) ['long', 'short'].forEach(k => { const x = A.sc[k], h = A.scoreHi; if (x.total >= 8 && !(h[k] > t - 180e3)) { h[k] = t; beep(k === 'long' ? 990 : 520, 3); flash((k === 'long' ? 'Long ' : 'Short ') + x.total + ' of 10: ' + (x.kind === 'fade' ? 'a turn at ' : 'a break of ') + (x.rows[1].why.replace(/^(at|just broke) /, '')), k === 'long' ? 'ok' : 'bad'); } });
  if (S.alLv && A.lv) for (const l of A.lv) { if (l.w < 1.5 || l.k === 'VWAP') continue; const d = Math.abs(A.B.last - l.p) / spec().tick, k = l.k; if (d <= 2 && !(A.lvAt[k] > t - 600e3)) { A.lvAt[k] = t; beep(700); flash('At the ' + l.name.toLowerCase().replace('gex', 'GEX') + ', ' + px(l.p), ''); } }
}
let flashT = 0; function flash(m, c) { A.fl = [m, c || '']; const el = $('flash'); if (el) { el.className = 'flash on ' + (c || ''); el.textContent = m; } clearTimeout(flashT); flashT = setTimeout(() => { A.fl = null; const e = $('flash'); if (e) { e.className = 'flash'; e.textContent = ''; } }, 9000); }

/* ---------------- news ---------------- */
let NEWS = [], newsErr = ''; async function loadNews() { try { NEWS = await readNews(); newsErr = ''; } catch (e) { newsErr = 'The calendar couldn\'t be read'; } ui(); }
function nextNews(t, hiOnly) { if (A.feed && A.feed.kind === 'sim') return null; let best = null; for (const x of NEWS) if ((!hiOnly || x.hi) && x.t > t - 5 * 60e3 && (!best || x.t < best.t)) best = x; return best; }

/* ---------------- the practice account ---------------- */
const mine = () => TR.filter(x => x.sid === A.sid);
function dayState() { const T = mine(), net = T.reduce((s, x) => s + x.net, 0), ls = T.filter(x => x.net < 0).length, why = ls >= S.maxLoss ? ls + ' losses: that\'s your limit for the day' : net <= -S.dayLoss ? 'down ' + usd(-net) + ': past your $' + S.dayLoss + ' day limit' : ''; return { T, net, ls, lock: !!why, why }; }
function openPnl() { const o = A.P.pos; if (!o || !isNum(A.B.last)) return null; const tk = Math.round(o.dir * (A.B.last - o.px) / spec().tick); return { ticks: tk, usd: tk * spec().tv * o.qty - 2 * S.fee * o.qty }; }
const stopT = () => { const v = +S.stopT[S.inst]; return v > 0 ? v : spec().stop; }, tgtT = () => { const v = +S.tgtT[S.inst]; return v > 0 ? v : spec().tgt; };
function order(dir, type, at) {
  if (!A.ready || !isNum(A.B.last)) return flash('No price yet', 'cau'); const D = dayState(); if (D.lock) { beep(220, 2); return flash('Done for the day. ' + D.why[0].toUpperCase() + D.why.slice(1), 'bad'); } if (A.P.pos) return flash('You\'re already in a practice trade: flatten it first', 'cau');
  if (A.st[0] === 'shut') return flash('The market is shut. Use Practice or Replay', 'cau');
  const ft = E.parseWins(S.flat + '-13:30')[0]; if (ft && E.isRth(now()) && E.ptMin(now()) >= ft[0]) return flash('It\'s past your flat-by time (' + E.hm(ft[0]) + '), so no new trades', 'cau');
  const sp = spec(), qty = clamp(Math.round(+A.qty || 1), 1, Math.max(1, S.maxQty)), sc = A.sc && A.sc[dir > 0 ? 'long' : 'short'], meta = { score: sc ? sc.raw : null, total: sc ? sc.total : null, play: sc ? sc.kind : '', why: sc ? sc.rows.map(r => r.k + ' ' + r.got + '/' + r.of).join(', ') : '' };
  A.P.fee = S.fee; const t = now(), l = A.B.last;
  if (type === 'market') { const p = dir > 0 ? (A.q && Math.abs(A.q.ask - l) < 8 * sp.tick ? Math.max(A.q.ask, l) : l) : A.q && Math.abs(A.q.bid - l) < 8 * sp.tick ? Math.min(A.q.bid, l) : l; onPaper({ open: E.paperOpen(A.P, dir, qty, E.roundTick(p, sp.tick), t, stopT(), tgtT(), meta) }); }
  else { const p = E.roundTick(+at, sp.tick); if (!(p > 0) || Math.abs(p / l - 1) > 0.05) return flash('Type a price near the market', 'cau'); if (type === 'limit' ? dir * (p - l) > 0 : dir * (p - l) < 0) return flash(type === 'limit' ? 'A limit to ' + (dir > 0 ? 'buy goes under' : 'sell goes over') + ' the price' : 'A stop to ' + (dir > 0 ? 'buy goes over' : 'sell goes under') + ' the price', 'cau'); A.P.ord = { dir, type, px: p, qty, stopT: stopT(), tgtT: tgtT(), meta, t }; flash('Practice ' + type + ' to ' + (dir > 0 ? 'buy' : 'sell') + ' at ' + px(p) + ' is waiting', ''); }
  V.dirty = true; ui(true);
}
function onPaper(r) { if (r.open) { beep(760); flash('Practice ' + (r.open.dir > 0 ? 'long ' : 'short ') + r.open.qty + ' ' + S.inst + ' at ' + px(r.open.px), 'ok'); } if (r.close) finish(r.close); V.dirty = true; ui(true); }
function finish(r) { if (!r) return; r.sid = A.sid; r.src = A.feed ? A.feed.kind : 'sim'; r.id = Date.now().toString(36) + Math.random().toString(36).slice(2, 5); r.pt = E.ptMin(r.t0); r.day = E.dayStr(E.etDay(r.t0)); TR.push(r); if (TR.length > 3000) TR = TR.slice(-3000); if (!store.set('hc_mic_trades', TR)) flash('This device\'s storage is full, so the journal couldn\'t be saved', 'bad'); beep(r.net > 0 ? 1040 : 300, 2); flash((r.how === 'target' ? 'Target: ' : r.how === 'stop' ? 'Stopped: ' : 'Closed: ') + tks(r.ticks) + ', ' + usd(r.net) + ' after fees', r.net > 0 ? 'ok' : 'bad'); V.dirty = true; ui(true); }

/* ============================================================
 * THE ROLLING MAP (Bookmap's way of looking at price): now sits near the right edge and everything slides left behind it.
 * The tape is kept in quarter-second slices for the last 40 minutes: price, what traded at each price, and the best bid and
 * ask with the sizes waiting there. Two heats: what traded (it lights a price and fades), or the last size seen waiting at
 * each price. The deeper book isn't in any of these feeds, so the second one is a memory of the inside, not live depth.
 * ============================================================ */
const RS = 250, RKEEP = 40 * 6e4 / RS;
function rollAt(t) { const R = A.R, k = Math.floor(t / RS) * RS; let b = R[R.length - 1]; if (b && k <= b.t) return b; const p = b ? b.c : NaN; b = { t: k, o: p, h: p, l: p, c: p, m: null, q: null, bb: b ? b.bb : 0, ba: b ? b.ba : 0 }; R.push(b); if (R.length > RKEEP + 1200) R.splice(0, 1200); return b; }
function rollTick(t, p, s, side) { const b = rollAt(t), k = Math.round(p / A.B.tick); if (!b.m) { b.m = new Map(); b.o = b.h = b.l = p; } if (p > b.h) b.h = p; if (p < b.l) b.l = p; b.c = p; const r = b.m.get(k); if (r) r[side > 0 ? 0 : 1] += s; else b.m.set(k, side > 0 ? [s, 0] : [0, s]); }
function rollQuote(t, bid, ask, bs, as) { if (!(bid > 0 && ask > 0)) return; const b = rollAt(t), tk = A.B.tick; if (!b.q) b.q = new Map(); b.bb = Math.round(bid / tk); b.ba = Math.round(ask / tk); if (bs > 0) b.q.set(b.bb, bs); if (as > 0) b.q.set(b.ba, as); }

const SPANS = [[60, '1m'], [180, '3m'], [300, '5m'], [900, '15m'], [1800, '30m']];
const rollNow = () => (A.st[0] === 'shut' && A.B.lastT ? A.B.lastT + 2000 : Math.max(now(), A.B.lastT || 0));
// the right edge of the view: now plus whatever empty room was opened up past it (S.lead, a share of the view), or a moment dragged back to
function rollEdge() { return V.te != null ? V.te : rollNow() + (S.lead || 0) * S.span * 1e3; }
// slide the view so its right edge is at te; close to the edge it snaps back to it
function rollTo(te) { const n = rollNow(), sp = S.span * 1e3, first = A.R.length ? A.R[0].t : 0; if (te < n - sp * 0.025) { V.te = Math.max(Math.min(n, first + sp * 0.3), te); if (S.lead) { S.lead = 0; save(); } } else { V.te = null; const l = clamp((te - n) / sp, 0, 0.75); S.lead = l < 0.025 ? 0 : l; save(); } V.dirty = true; }
const HEAT = (() => { const st = [[0, 8, 26, 84, 0], [0.12, 14, 46, 140, 120], [0.36, 30, 116, 255, 185], [0.6, 25, 227, 200, 215], [0.84, 255, 196, 60, 230], [1, 255, 236, 178, 240]], L = new Uint8ClampedArray(1024); for (let i = 0; i < 256; i++) { const v = i / 255; let j = 1; while (j < st.length - 1 && v > st[j][0]) j++; const a = st[j - 1], b = st[j], f = (v - a[0]) / (b[0] - a[0]); for (let c = 0; c < 4; c++) L[i * 4 + c] = a[c + 1] + (b[c + 1] - a[c + 1]) * f; } return L; })();
const HM = { cv: null, key: '', at: 0, norm: {} };
function heatMap(kind, tA, tB, lo, hi, plotW, mH) {
  const tick = A.B.tick, w = performance.now(), span = tB - tA, rowPx = mH / ((hi - lo) / tick), grp = Math.max(1, Math.ceil(3 / rowPx)), dt = Math.max(RS, Math.ceil(span / Math.min(560, plotW / 2) / RS) * RS), pad = Math.ceil((hi - lo) / tick * 0.25), key = [kind, A.sid, S.inst, dt, grp].join('|');
  const c0 = Math.floor(tA / dt), c1 = Math.floor(tB / dt), k0 = Math.floor((lo / tick - pad) / grp), k1 = Math.ceil((hi / tick + pad) / grp);
  if (HM.cv && HM.key === key && w - HM.at < 240 && c0 >= HM.c0 && lo / tick >= HM.k0 * grp && hi / tick <= (HM.k1 + 1) * grp) return HM;
  const cols = c1 - c0 + 2, rows = k1 - k0 + 1; if (cols < 2 || rows < 2 || rows > 2000) return null; const R = A.R, st = new Float32Array(rows), out = new Float32Array(cols * rows), half = Math.max(2e4, span * (kind === 'vol' ? 0.16 : 0.3)), dec = Math.pow(0.5, dt / half), warm = Math.ceil(half * 4 / dt);
  let i = 0, a = 0, z = R.length; const tS = (c0 - warm) * dt; while (a < z) { const m = (a + z) >> 1; if (R[m].t < tS) a = m + 1; else z = m; } i = a;
  for (let c = -warm; c < cols; c++) {
    const end = (c0 + c + 1) * dt; for (let r = 0; r < rows; r++) st[r] *= dec; 
    for (; i < R.length && R[i].t < end; i++) { const b = R[i];
      if (kind === 'vol') { if (b.m) b.m.forEach((x, k) => { const r = Math.floor(k / grp) - k0; if (r >= 0 && r < rows) st[r] += x[0] + x[1]; }); }
      else if (b.q || b.bb) { const bb = Math.floor(b.bb / grp) - k0, ba = Math.floor(b.ba / grp) - k0; for (let r = Math.max(0, bb + 1); r < Math.min(rows, ba); r++) st[r] = 0; if (b.q) b.q.forEach((s, k) => { const r = Math.floor(k / grp) - k0; if (r >= 0 && r < rows) st[r] = s; }); } }
    if (c >= 0) out.set(st, c * rows);
  }
  const smp = []; for (let j = 0; j < out.length; j += 7) if (out[j] > 0) smp.push(out[j]); const n1 = smp.length > 20 ? E.pctl(smp, 0.985) : 1, n0 = HM.norm[key]; const nm = HM.norm[key] = n0 > 0 ? n0 + (n1 - n0) * 0.2 : n1;
  if (!HM.cv) HM.cv = document.createElement('canvas'); const cv = HM.cv; cv.width = cols; cv.height = rows; const g = cv.getContext('2d'), im = g.createImageData(cols, rows), D = im.data; for (let c = 0; c < cols; c++) for (let r = 0; r < rows; r++) { const v = out[c * rows + r]; if (!(v > 0)) continue; const q = Math.min(255, Math.round(Math.pow(v / nm, 0.62) * 255)) * 4, o = ((rows - 1 - r) * cols + c) * 4; D[o] = HEAT[q]; D[o + 1] = HEAT[q + 1]; D[o + 2] = HEAT[q + 2]; D[o + 3] = HEAT[q + 3]; } g.putImageData(im, 0, 0);
  return Object.assign(HM, { key, at: w, c0, c1: c0 + cols, k0, k1, dt, grp, rows, cols });
}
// the price range on the screen: what's been trading in view, eased so it glides instead of jumping
function rollRange(tA, tB) {
  const R = A.R, tick = A.B.tick, minR = (S.inst === 'MNQ' ? 150 : 44) * tick; let lo = Infinity, hi = -Infinity; for (let i = R.length - 1; i >= 0 && R[i].t >= tA; i--) { const b = R[i]; if (b.t > tB || !isNum(b.h)) continue; if (b.l < lo) lo = b.l; if (b.h > hi) hi = b.h; }
  if (!(hi >= lo)) { lo = hi = A.B.last; } const po = A.P.pos; if (po) [po.px, po.stop, po.tgt].forEach(p => { if (p != null) { lo = Math.min(lo, p); hi = Math.max(hi, p); } }); let h = Math.max(minR, (hi - lo) * 1.34) / 2; const m = (hi + lo) / 2; lo = m - h; hi = m + h;
  if (V.rk !== A.sid + S.inst || !isNum(V.rl)) { V.rk = A.sid + S.inst; V.rl = lo; V.rh = hi; } else { const f = 0.07; V.rl += (lo - V.rl) * f; V.rh += (hi - V.rh) * f; } return [V.rl, V.rh];
}
function rollPath(g, xT, yOf, tA, tB, pxMs) {
  const R = A.R; let a = 0, z = R.length; while (a < z) { const m = (a + z) >> 1; if (R[m].t < tA - 3000) a = m + 1; else z = m; } if (a >= R.length) return; const tick = A.B.tick, st = Math.max(1, Math.floor(1.6 / (pxMs * RS)));
  // the inside market: bid under, ask over
  g.lineWidth = 1; [['bb', 'rgba(25,227,200,.55)'], ['ba', 'rgba(255,92,168,.55)']].forEach(([k, col]) => { g.strokeStyle = col; g.beginPath(); let on = false, ly = 0; for (let i = a; i < R.length && R[i].t <= tB; i += st) { const b = R[i]; if (!b[k]) { on = false; continue; } const x = xT(b.t), y = yOf(b[k] * tick); if (!on) g.moveTo(x, y); else { g.lineTo(x, ly); g.lineTo(x, y); } ly = y; on = true; } g.stroke(); });
  g.save(); g.lineJoin = 'round'; for (const [w, col] of [[5, 'rgba(2,8,22,.55)'], [1.8, '#f2f9ff']]) { g.strokeStyle = col; g.lineWidth = w; g.beginPath(); let on = false, ly = 0; for (let i = a; i < R.length && R[i].t <= tB; i += st) { const b = R[i]; if (!isNum(b.c)) continue; const x = xT(b.t), y = yOf(b.c); if (!on) g.moveTo(x, y); else { g.lineTo(x, ly); g.lineTo(x, y); } ly = y; on = true; } if (on && V.te == null) g.lineTo(xT(tB), ly); g.stroke(); } g.restore();
}
function rollLabels(tA, tB, xT, gap) { const need = gap / ((xT(tB) - xT(tA)) / (tB - tA)) / 1e3, st = [5, 10, 15, 30, 60, 120, 300, 600, 900].find(k => k >= need) || 1800, o = []; for (let t = Math.ceil(tA / (st * 1e3)) * st * 1e3; t <= tB; t += st * 1e3) o.push({ x: xT(t), s: T12(t, st < 60) }); return o; }

/* ============================================================
 * VOLUME PROFILES: today's and the previous day's, each with its own switch, side, width, strength, lines and style. The styles are 525's
 * ============================================================ */
// k: how the rows are drawn; c, o: rows inside and outside the value area; p: the POC; v: the VAH and VAL; ps/pw, vs/vw: those
// lines' type and thickness; a: how strong [POC row, inside, outside]
const VPS = {
  two: { n: 'Buy and Sell', k: 'two', c: '#19e3c8', o: '#19e3c8', p: '#ffe08a', v: '#ffe08a', ps: 'dash', pw: 1, vs: 'dash', vw: 1, a: [0.34, 0.26, 0.13] },
  gold: { n: 'Classic Gold', k: 'bars', c: '#7aa2ff', o: '#8a94a6', p: '#ffd54f', v: '#b9c8f5', ps: 'solid', pw: 2, vs: 'dash', vw: 1, a: [0.75, 0.34, 0.13] },
  ice: { n: 'Ice', k: 'grad', c: '#6fd0ff', o: '#5d7fb8', p: '#ffffff', v: '#9fdcff', ps: 'solid', pw: 1.5, vs: 'dash', vw: 1, a: [0.85, 0.62, 0.26] },
  neon: { n: 'Neon', k: 'curve', c: '#00e5ff', o: '#00e5ff', p: '#ff3df0', v: '#00e5ff', ps: 'solid', pw: 2, vs: 'dot', vw: 1.5, a: [0.95, 0.26, 0.08] },
  violet: { n: 'Violet', k: 'curve', c: '#a97bff', o: '#6d5bb0', p: '#ff8ad4', v: '#c9b0ff', ps: 'solid', pw: 1.5, vs: 'dash', vw: 1, a: [0.9, 0.36, 0.16] },
  emerald: { n: 'Emerald', k: 'grad', c: '#2fd39a', o: '#7d8a97', p: '#ffb74d', v: '#7fe6c1', ps: 'solid', pw: 2, vs: 'dash', vw: 1, a: [0.85, 0.55, 0.2] },
  heat: { n: 'Heat Map', k: 'heat', c: '#35c8c0', o: '#35c8c0', p: '#fff176', v: '#80deea', ps: 'solid', pw: 1.5, vs: 'dash', vw: 1, a: [0.9, 0.6, 0.6], h: ['#1c2f7a', '#1f78b4', '#35c8c0', '#f7e04b'] },
  ember: { n: 'Ember', k: 'heat', c: '#ff7043', o: '#ff7043', p: '#ffe082', v: '#ffab91', ps: 'solid', pw: 1.5, vs: 'dash', vw: 1, a: [0.9, 0.6, 0.6], h: ['#3a1c4a', '#9c2f4f', '#f0643c', '#ffd166'] },
  ghost: { n: 'Ghost Outline', k: 'line', c: '#cfd8e6', o: '#8e99ab', p: '#ffffff', v: '#aab6c8', ps: 'dash', pw: 1.5, vs: 'dot', vw: 1, a: [0.6, 0.07, 0] },
  needle: { n: 'Needles', k: 'comb', c: '#8fb8ff', o: '#66738a', p: '#ff5c8a', v: '#a9c4ff', ps: 'solid', pw: 1.5, vs: 'dot', vw: 1.5, a: [1, 0.8, 0.38] },
  value: { n: 'Value Only', k: 'value', c: '#aebfe6', o: '#aebfe6', p: '#ffeb3b', v: '#dfe7fa', ps: 'solid', pw: 2, vs: 'solid', vw: 1, a: [0.85, 0.36, 0] }
};
const VPDEF = { t: { on: 1, sty: 'two', side: 'right', w: 12, a: 100, c: '#6fd0ff', p: '#ffd54f', v: '#b9c8f5' }, p: { on: 1, sty: 'violet', side: 'left', w: 14, a: 100, c: '#a97bff', p: '#ff8ad4', v: '#c9b0ff' } };
const VPN = { t: 'Today', p: 'Previous day' };
S.vp = { t: Object.assign({}, VPDEF.t, S.vp && S.vp.t), p: Object.assign({}, VPDEF.p, S.vp && S.vp.p) }; ['prof', 'pprof'].forEach(k => delete S.ov[k]);
// every group of levels has its own switch
const LVG = [['Today', [['tva', 'VAH and VAL', 'Today\'s value area, high and low', '#ffe08a'], ['tpoc', 'POC', 'Today\'s most traded price', '#ffe08a'], ['or', 'Opening range, first 15 minutes', 'ORH and ORL', '#ffd54f'], ['ib', 'First hour', 'IBH and IBL', '#ffb74d'], ['op', 'Today\'s open', 'OPEN', '#c9d3e1'], ['lv', 'Thin volume', 'LVN', '#6b7fb5']]],
  ['Previous day and overnight', [['pva', 'Previous VAH and VAL', 'pVAH and pVAL', '#a97bff'], ['ppoc', 'Previous POC', 'pPOC', '#ff8ad4'], ['pd', 'Previous high, low and close', 'PDH, PDL, PDC', '#8fb4ff'], ['on', 'Overnight high and low', 'ONH and ONL', '#b48bff']]],
  ['GEX', [['cw', 'Call wall', 'CALL WALL', '#22e08a'], ['fl', 'Gamma flip', 'γ FLIP', '#facc15'], ['pw', 'Put wall', 'PUT WALL', '#ff5ca8']]]];
{ const old = S.lv && typeof S.lv === 'object' ? S.lv : null, all = S.ov.lv === 0 ? 0 : 1, n = {}; LVG.forEach(g => g[1].forEach(x => { n[x[0]] = all; })); ['t', 'p'].forEach(k => { const q = S.vp[k]; if ('lines' in q) { n[k + 'va'] = n[k + 'poc'] = q.lines ? 1 : 0; delete q.lines; } }); if (S.ov.gex === 0) n.cw = n.fl = n.pw = 0; delete S.ov.gex; S.lv = Object.assign(n, old); delete S.ov.lv; }
const hex6 = (x, d) => (/^#[0-9a-f]{6}$/i.test(x || '') ? x : d);
function vpSty(k) { const q = S.vp[k]; if (q.sty === 'my') return Object.assign({}, VPS.gold, { n: 'My Colors', c: hex6(q.c, '#6fd0ff'), o: hex6(q.c, '#6fd0ff'), p: hex6(q.p, '#ffd54f'), v: hex6(q.v, '#b9c8f5'), a: [0.8, 0.45, 0.18] }); return VPS[q.sty] || VPS.two; }
const hexMix = (a, b, t) => { const h = (x) => { const n = parseInt(x.slice(1), 16); return [n >> 16, (n >> 8) & 255, n & 255]; }, A1 = h(a), B1 = h(b); return '#' + A1.map((v, i) => Math.round(v + (B1[i] - v) * t).toString(16).padStart(2, '0')).join(''); };
// the rows of one profile. R: [{ y0 (top), y1, f (0 to 1 of the widest), z: 2 the POC, 1 inside the value area, 0 outside, b: share bought }],
// low price first; x: the side it stands on; dir: 1 grows right, -1 left; wM: the widest row; m: strength
function vpRows(g, R, x, dir, wM, st, m, two) {
  R = R.filter(q => q.y1 > q.y0); if (!R.length) return; const a = (z, k) => Math.min(1, st.a[z === 2 ? 0 : z === 1 ? 1 : 2] * m * (k || 1)), col = (z) => (z === 2 ? st.p : z === 1 ? st.c : st.o);
  const box = (q, w, off) => { const s = q.y1 - q.y0, hh = Math.max(1, s - (s > 2 ? 1 : 0)), o = off || 0; g.fillRect(dir > 0 ? x + o : x - o - w, (q.y0 + q.y1) / 2 - hh / 2, w, hh); };
  g.save();
  if (st.k === 'curve' || st.k === 'line') {
    const top = R[R.length - 1].y0, bot = R[0].y1, VA = R.filter(q => q.z > 0), vT = VA.length ? Math.min(...VA.map(q => q.y0)) : top, vB = VA.length ? Math.max(...VA.map(q => q.y1)) : bot, P = [];
    if (st.k === 'line') R.forEach(q => { P.push([x + dir * q.f * wM, q.y1], [x + dir * q.f * wM, q.y0]); }); else { P.push([x, bot], [x + dir * R[0].f * wM, bot]); R.forEach((q, i) => { const f = (q.f * 2 + (R[i - 1] || q).f + (R[i + 1] || q).f) / 4; P.push([x + dir * f * wM, (q.y0 + q.y1) / 2]); }); P.push([x + dir * R[R.length - 1].f * wM, top], [x, top]); }
    const path = (close) => { g.beginPath(); g.moveTo(P[0][0], P[0][1]); if (st.k === 'line') P.slice(1).forEach(q => g.lineTo(q[0], q[1])); else { for (let i = 1; i < P.length - 1; i++) g.quadraticCurveTo(P[i][0], P[i][1], (P[i][0] + P[i + 1][0]) / 2, (P[i][1] + P[i + 1][1]) / 2); g.lineTo(P[P.length - 1][0], P[P.length - 1][1]); } if (close) { g.lineTo(x, top); g.lineTo(x, bot); g.closePath(); } };
    if (st.a[2] > 0) { path(true); g.fillStyle = hexA(st.o, a(0)); g.fill(); }
    const part = (y0, y1, f) => { g.save(); g.beginPath(); g.rect(Math.min(x, x + dir * (wM + 4)), y0, wM + 4, y1 - y0); g.clip(); f(); g.restore(); };
    part(vT, vB, () => { path(true); g.fillStyle = hexA(st.c, a(1)); g.fill(); }); g.lineWidth = 1.4; g.lineJoin = 'round'; path(false); g.strokeStyle = hexA(st.o, Math.min(1, 0.5 * m)); g.stroke();
    part(vT, vB, () => { if (st.k === 'curve') { path(false); g.lineWidth = 5; g.strokeStyle = hexA(st.c, Math.min(1, 0.22 * m)); g.stroke(); } path(false); g.lineWidth = 1.6; g.strokeStyle = hexA(st.c, Math.min(1, 0.95 * m)); g.stroke(); });
    const pr = R.find(q => q.z === 2); if (pr) { g.fillStyle = hexA(st.p, a(2)); const y = (pr.y0 + pr.y1) / 2; g.fillRect(dir > 0 ? x : x - pr.f * wM, y - 1.25, pr.f * wM, 2.5); }
  } else R.forEach(q => {
    const w = q.f * wM; if (!(w > 0.3)) return;
    if (st.k === 'two') { const wb = w * (q.b == null ? 0.5 : q.b); g.fillStyle = hexA(two[0], a(q.z)); box(q, wb); g.fillStyle = hexA(two[1], a(q.z)); box(q, w - wb, wb); return; }
    if (st.k === 'value') { if (!q.z) return; g.fillStyle = hexA(col(q.z), a(q.z)); box(q, w); return; }
    if (st.k === 'heat') { const Hq = st.h, t = Math.min(0.9999, q.f) * (Hq.length - 1), i = Math.floor(t); g.fillStyle = q.z === 2 ? hexA(st.p, a(2)) : hexA(hexMix(Hq[i], Hq[i + 1], t - i), Math.min(1, (0.28 + 0.5 * q.f) * m * (q.z ? 1 : 0.7))); box(q, w); return; }
    if (st.k === 'comb') { const y = (q.y0 + q.y1) / 2; g.strokeStyle = g.fillStyle = hexA(col(q.z), a(q.z)); g.lineWidth = q.z === 2 ? 2 : 1; g.beginPath(); g.moveTo(x, y); g.lineTo(x + dir * w, y); g.stroke(); if (q.y1 - q.y0 > 4) { g.beginPath(); g.arc(x + dir * w, y, q.z === 2 ? 2.4 : 1.5, 0, 6.29); g.fill(); } return; }
    if (st.k === 'grad' && q.z < 2) { const Gd = g.createLinearGradient(x, 0, x + dir * Math.max(8, w), 0); Gd.addColorStop(0, hexA(col(q.z), a(q.z, 0.12))); Gd.addColorStop(1, hexA(col(q.z), a(q.z))); g.fillStyle = Gd; box(q, w); return; }
    g.fillStyle = hexA(col(q.z), a(q.z)); box(q, w);
  });
  g.restore();
}
// a profile's rows placed on the chart, a few ticks to a row when a tick is too thin to see
function vpPut(P, yOf, tick, mH, rowPx, need) {
  const grp = Math.max(1, Math.ceil(need / rowPx)), k0 = Math.floor(P.lo / grp), k1 = Math.floor(P.hi / grp), n = k1 - k0 + 1, v = new Float64Array(n), by = new Float64Array(n); P.m.forEach((r, k) => { const i = Math.floor(k / grp) - k0; v[i] += r[0] + r[1]; by[i] += r[0]; }); let mx = 0; for (let i = 0; i < n; i++) if (v[i] > mx) mx = v[i]; if (!(mx > 0)) return [];
  const R = [], pk = Math.floor(Math.round(P.poc / tick) / grp), a = Math.floor(Math.round(P.val / tick) / grp), z = Math.floor(Math.round(P.vah / tick) / grp);
  for (let i = 0; i < n; i++) { const k = i + k0, y0 = yOf(((k + 1) * grp - 0.5) * tick), y1 = yOf((k * grp - 0.5) * tick); if (y1 < -40 || y0 > mH + 40) continue; R.push({ y0, y1, f: v[i] / mx, z: k === pk ? 2 : k >= a && k <= z ? 1 : 0, b: v[i] ? by[i] / v[i] : 0.5 }); } return R;
}
function drawVP(g, yOf, tick, mH, pR, rowPx, two) {
  const used = { left: 0, right: 0 }; ['t', 'p'].forEach(k => { const q = S.vp[k], P = k === 't' ? A.dl.today : A.dl.prior; if (!q.on || !P) return; const st = vpSty(k), w = clamp(pR * q.w / 100, 24, pR * 0.6), sd = q.side === 'left' ? 'left' : 'right', off = used[sd]; used[sd] += w + 8;
    vpRows(g, vpPut(P, yOf, tick, mH, rowPx, st.k === 'comb' ? 4 : 2.2), sd === 'left' ? off : pR - off, sd === 'left' ? 1 : -1, w, st, q.a / 100, two); });
}
const vpDash = (t, w) => (t === 'dash' ? [7, 5] : t === 'dot' ? [Math.max(1, w), 4 + w] : null);
// ── how each group of level lines looks: its color, type, thickness, strength, and whether its name shows on the right. What isn't
// changed follows the profile's style (VAH, VAL, POC) or the group's usual look
S.ls = S.ls && typeof S.ls === 'object' && !Array.isArray(S.ls) ? S.ls : {};
const LSD = { or: ['solid', 1], ib: ['solid', 1], op: ['dot', 1], lv: ['dot', 1], pd: ['solid', 1.2], on: ['solid', 1.2], cw: ['solid', 1.8], pw: ['solid', 1.8], fl: ['dash', 1.5] };
function lineOf(key) {
  const my = S.ls[key] || {}, m = /^([tp])(va|poc)$/.exec(key), st = m ? vpSty(m[1]) : null, d = st ? (m[2] === 'va' ? { c: st.v, st: st.vs, w: st.vw } : { c: st.p, st: st.ps, w: st.pw }) : { c: LVC[key] || C.dim, st: LSD[key][0], w: LSD[key][1] };
  return { c: hex6(my.c, d.c), st: ['solid', 'dash', 'dot'].includes(my.st) ? my.st : d.st, w: isNum(my.w) ? clamp(my.w, 0.5, 8) : d.w, a: isNum(my.a) ? clamp(my.a, 10, 100) : 72, lab: my.lab !== false, mine: ['c', 'st', 'w', 'a'].some(k => k in my) };
}
const lvDraw = (lvl, p, name, key, glow) => { const l = lineOf(key); lvl(p, name, l.c, vpDash(l.st, l.w), l.w, glow || 0, l.a / 100, !l.lab); };
// its POC, value high and value low, across the chart
function vpLines(lvl) { ['p', 't'].forEach(k => { const P = k === 't' ? A.dl.today : A.dl.prior; if (!P) return; const z = k === 'p' ? 'p' : ''; if (S.lv[k + 'va']) { lvDraw(lvl, P.vah, z + 'VAH', k + 'va'); lvDraw(lvl, P.val, z + 'VAL', k + 'va'); } if (S.lv[k + 'poc']) lvDraw(lvl, P.poc, z + 'POC', k + 'poc'); }); }
// the menu: a picture of every style, drawn by the same code on a made-up day
const VPV = new Map();
function vpCard(st, key) {
  const id = key + JSON.stringify([st.c, st.p, st.v, S.bub]); if (VPV.has(id)) return VPV.get(id); const W = 108, Hh = 64, c = document.createElement('canvas'); c.width = W * 2; c.height = Hh * 2; const g = c.getContext('2d'); g.scale(2, 2); const N = 20, v = []; for (let i = 0; i < N; i++) v.push(0.1 + Math.exp(-Math.pow((i - 12) / 3.2, 2)) + 0.55 * Math.exp(-Math.pow((i - 5) / 2, 2)) + 0.07 * Math.sin(i * 2.3));
  const mx = Math.max(...v), poc = v.indexOf(mx), s = (Hh - 8) / N, R = v.map((x, i) => ({ y0: Hh - 4 - (i + 1) * s, y1: Hh - 4 - i * s, f: x / mx, z: i === poc ? 2 : i >= 5 && i <= 16 ? 1 : 0, b: 0.5 + 0.18 * Math.sin(i) })), bc = BUB[S.bub] || BUB.neon;
  [[62, 34, 44], [70, 30, 41], [78, 24, 35], [86, 28, 38], [94, 18, 31]].forEach(([x, a, b], i) => { g.fillStyle = i % 3 === 1 ? 'rgba(60,90,190,.75)' : 'rgba(120,190,255,.75)'; g.fillRect(x, a, 4.5, b - a); g.fillRect(x + 1.8, a - 4, 1, b - a + 8); });
  vpRows(g, R, 4, 1, 54, st, 1.25, [bc[1], bc[2]]); const L = (y, col, t, w) => { g.save(); g.strokeStyle = hexA(col, 0.9); g.lineWidth = w; const d = vpDash(t, w); if (d) g.setLineDash(d); g.beginPath(); g.moveTo(4, y); g.lineTo(W - 3, y); g.stroke(); g.restore(); }; L((R[poc].y0 + R[poc].y1) / 2, st.p, st.ps, st.pw); L(R[16].y0, st.v, st.vs, st.vw); L(R[5].y1, st.v, st.vs, st.vw); const u = c.toDataURL('image/png'); if (VPV.size > 60) VPV.clear(); VPV.set(id, u); return u;
}
const lvSw = (key, l, s) => { const L = lineOf(key), open = V.led === key; return '<div class="lrow"><button class="it t ' + (S.lv[key] ? 'on' : '') + '" data-act="lvt" data-v="' + key + '" aria-pressed="' + !!S.lv[key] + '"><span>' + lnPic(L) + l + (s ? '<small>' + s + '</small>' : '') + '</span><i class="sw"></i></button><button class="btn ed lb ' + (L.lab ? 'on' : '') + '" data-act="lab" data-v="' + key + '" aria-pressed="' + L.lab + '" aria-label="Label for ' + l + '">Label</button><button class="btn ed ' + (open ? 'on' : '') + '" data-act="led" data-v="' + key + '" aria-expanded="' + open + '" aria-label="Change how ' + l + ' looks">Edit</button></div>' + (open ? lnEdit(key, L) : ''); };
// a short piece of the line as it is drawn
const lnPic = (L) => '<svg class="lnp" width="26" height="10" aria-hidden="true"><line x1="0" x2="26" y1="5" y2="5" stroke="' + L.c + '" stroke-width="' + Math.min(6, L.w) + '" stroke-opacity="' + Math.max(0.35, L.a / 100) + '"' + (vpDash(L.st, L.w) ? ' stroke-dasharray="' + vpDash(L.st, L.w).join(' ') + '"' : '') + '/></svg>';
const lnEdit = (key, L) => '<div class="led" data-k="' + key + '"><label><span>Color</span><input type="color" data-ls="c" value="' + L.c + '"></label><div class="lr"><span>Type</span>' + seg('lst', [['solid', 'Solid'], ['dash', 'Dashed'], ['dot', 'Dotted']], L.st, 's b') + '</div><label><span>Thickness <b data-o="w">' + L.w + ' px</b></span><input type="range" data-ls="w" min="0.5" max="6" step="0.5" value="' + L.w + '"></label><label><span>Strength <b data-o="a">' + L.a + '%</b></span><input type="range" data-ls="a" min="10" max="100" step="5" value="' + L.a + '"></label>' + (L.mine ? '<button class="btn" data-act="lsr">Back to the usual look</button>' : '') + '</div>';
function lvMenu() { return '<div class="allr"><span>All lines</span><button class="btn" data-act="lvall" data-v="1">On</button><button class="btn" data-act="lvall" data-v="0">Off</button></div><div class="allr"><span>All labels</span><button class="btn" data-act="laball" data-v="1">On</button><button class="btn" data-act="laball" data-v="0">Off</button></div><hr>' + LVG.map(g => '<div class="fa" style="padding:4px 8px 2px">' + g[0] + '</div>' + g[1].map(x => lvSw(x[0], x[1], x[2])).join('')).join('<hr>') + '<hr><div class="fa" style="padding:0 8px 4px;max-width:270px">This only clears the chart. The score and the Levels list still use them all.</div>'; }
function vpMenu() {
  const k = V.vpk === 'p' ? 'p' : 't', q = S.vp[k], sw = (key, l, s) => '<button class="it t ' + (q[key] ? 'on' : '') + '" data-act="vpt" data-v="' + key + '" aria-pressed="' + !!q[key] + '"><span>' + l + (s ? '<small>' + s + '</small>' : '') + '</span><i class="sw"></i></button>';
  const rng = (key, l, a, b, st) => '<label class="it" style="cursor:default"><span>' + l + '</span><input type="range" data-vpr="' + key + '" min="' + a + '" max="' + b + '" step="' + st + '" value="' + q[key] + '"></label>', colr = (key, l) => '<label class="it" style="cursor:default"><span>' + l + '</span><input type="color" data-vpr="' + key + '" value="' + hex6(q[key], '#6fd0ff') + '"></label>', card = (key, st) => '<button class="vps' + (q.sty === key ? ' on' : '') + '" data-act="vps" data-v="' + key + '" aria-pressed="' + (q.sty === key) + '"><img alt="" src="' + vpCard(st, key) + '"><span>' + st.n + '</span></button>';
  const when = k === 't' ? (A.dl && A.dl.rth ? 'Builds as today trades, from the 6:30 open' : 'Before the open this is the overnight; it starts over at 6:30') : 'The whole last session, 6:30 to 1:00. It doesn\'t change';
  return '<div style="padding:2px 6px 6px">' + seg('vpk', [['t', 'Today'], ['p', 'Previous day']], k, 's b') + '</div><div class="fa" style="padding:0 8px 4px">' + when + '</div>' + sw('on', 'Show the profile') + lvSw(k + 'va', 'VAH and VAL lines') + lvSw(k + 'poc', 'POC line') + '<div class="it" style="cursor:default"><span>Side</span>' + seg('vpside', [['left', 'Left'], ['right', 'Right']], q.side, 's b') + '</div>' + rng('w', 'Width', 5, 45, 1) + rng('a', 'Strength', 30, 250, 10) + '<hr><div class="fa" style="padding:2px 8px 6px">Style</div><div class="vpsg">' + Object.keys(VPS).map(x => card(x, VPS[x])).join('') + card('my', Object.assign({}, VPS.gold, { n: 'My Colors', c: hex6(q.c, '#6fd0ff'), o: hex6(q.c, '#6fd0ff'), p: hex6(q.p, '#ffd54f'), v: hex6(q.v, '#b9c8f5'), a: [0.8, 0.45, 0.18] })) + '</div>' + (q.sty === 'my' ? colr('c', 'Profile') + colr('p', 'Its POC row') : '');
}

/* ============================================================
 * CHART
 * ============================================================ */
const V = { te: null, rk: '', rl: NaN, rh: NaN, bw: 9, pan: 0, auto: true, lo: 0, hi: 0, dirty: true, mx: -1, my: -1, g: null, hit: [], drag: null };
const hexA = (h, a) => { const n = parseInt(h.slice(1), 16); return 'rgba(' + (n >> 16) + ',' + ((n >> 8) & 255) + ',' + (n & 255) + ',' + a + ')'; };
function overlays() {
  const w = performance.now(), n = A.bars.length; if (A.ovl && A.ovl.n === n && w - A.ovl.at < 400) return A.ovl;
  const b = A.full, o = { n, at: w, vw: E.vwap(b, S.vwA), cv: E.cvd(b), a5: E.sma(b, 5), a25: E.sma(b, 25) }; if (A.bars !== b) { const ok = b.map(x => E.isRth(x.t)), f = (a) => a.filter((x, i) => ok[i]); o.vw = { w: f(o.vw.w), sd: f(o.vw.sd) }; o.cv = f(o.cv); o.a5 = f(o.a5); o.a25 = f(o.a25); } A.ovl = o; return o;
}
const idxAt = (t) => { const b = A.bars; let lo = 0, hi = b.length - 1; if (hi < 0 || t < b[0].t) return -1; while (lo < hi) { const m = (lo + hi + 1) >> 1; if (b[m].t <= t) lo = m; else hi = m - 1; } return lo; };
const FONTC = '"Bahnschrift","Barlow Semi Condensed","Segoe UI",system-ui,sans-serif';

// how tall the two lower panes are: their own share of the chart, dragged by the line on top of each
function paneH(Hh, ph) {
  const d = { c: 0.15, d: ph ? 0.09 : 0.1 }, on = { c: S.ov.cvd, d: S.ov.dlt }, h = (k) => (on[k] ? Math.max(26, Math.round(Hh * (isNum(S.pane[k]) ? S.pane[k] : d[k]))) : 0); let c = h('c'), e = h('d'); const mx = Hh - 20 - Math.max(120, Hh * 0.3); if (c + e > mx) { const f = mx / (c + e); c = Math.floor(c * f); e = Math.floor(e * f); } return [c, e];
}
function draw() {
  const cv = $('cv'); if (!cv) return; const W = cv.clientWidth, Hh = cv.clientHeight; if (!(W > 40 && Hh > 40)) return; const dpr = Math.min(2.5, window.devicePixelRatio || 1);
  if (cv.width !== Math.round(W * dpr) || cv.height !== Math.round(Hh * dpr)) { cv.width = Math.round(W * dpr); cv.height = Math.round(Hh * dpr); }
  const g = cv.getContext('2d'); g.setTransform(dpr, 0, 0, dpr, 0, 0); g.clearRect(0, 0, W, Hh);
  g.fillStyle = '#030915'; g.fillRect(0, 0, W, Hh); const rg = g.createRadialGradient(W * 0.5, Hh * 0.45, 0, W * 0.5, Hh * 0.45, Math.max(W, Hh) * 0.62); rg.addColorStop(0, 'rgba(24,64,168,.40)'); rg.addColorStop(0.55, 'rgba(12,34,96,.20)'); rg.addColorStop(1, 'rgba(3,9,21,0)'); g.fillStyle = rg; g.fillRect(0, 0, W, Hh);
  const sp = spec(), tick = sp.tick, roll = S.mode === 'roll', phone = W < 620, axW = phone ? 56 : 66, axH = 20, B = roll ? A.B.sec : A.bars, n = B.length, ov = S.ov;
  if (!A.ready || !n) { g.fillStyle = C.dim; g.font = '14px ' + FONTC; g.textAlign = 'center'; const m = A.st[0] === 'err' ? A.st[1] : A.ready && !n ? (roll ? 'This view starts with the first trades' : 'Bars under a minute start with the first trades') : A.st[1] || 'Loading'; wrapTxt(g, m, W / 2, Hh / 2, W - 60, 20); V.g = null; return; }
  const foot = S.mode === 'foot', [cvdH, dH] = paneH(Hh, phone), pR = W - axW, mH = Hh - axH - cvdH - dH, rm = phone ? 26 : foot ? 60 : 84;
  const tE = roll ? rollEdge() : 0, tA = tE - S.span * 1e3, tN = roll ? Math.min(tE, rollNow()) : 0, pxMs = (pR - rm) / (S.span * 1e3), xT = (t) => pR - rm - (tE - t) * pxMs;
  const bw = roll ? 5e3 * pxMs : V.bw, ms = roll ? 5e3 : S.tf * 1e3, xOf = roll ? (i) => xT(B[i].t + 2500) : (i) => pR - rm - (n - 1 - i) * bw + V.pan; if (!roll) V.pan = clamp(V.pan, -pR * 0.45 + rm, Math.max(0, (n - 4) * bw)); let i1 = clamp(Math.ceil(n - 1 - (V.pan - rm) / bw), 0, n - 1), i0 = clamp(Math.floor(n - 1 - (V.pan + pR - rm) / bw), 0, n - 1);
  if (roll) { const f = (t) => { let a = 0, z = n - 1; while (a < z) { const m = (a + z + 1) >> 1; if (B[m].t <= t) a = m; else z = m - 1; } return a; }; i0 = f(tA); i1 = f(tN); }
  const X = roll ? cvd5() : overlays(); let lo = Infinity, hi = -Infinity; if (roll) [lo, hi] = rollRange(tA, tN); else for (let i = i0; i <= i1; i++) { if (B[i].l < lo) lo = B[i].l; if (B[i].h > hi) hi = B[i].h; }
  if (!(hi >= lo)) return; const po = A.P.pos, od = A.P.ord; if (po && !roll) [po.px, po.stop, po.tgt].forEach(p => { if (p != null && Math.abs(p - A.B.last) < (hi - lo) * 1.6 + 20 * tick) { lo = Math.min(lo, p); hi = Math.max(hi, p); } });
  const minR = 16 * tick; if (!roll && hi - lo < minR) { const m = (hi + lo) / 2; lo = m - minR / 2; hi = m + minR / 2; } const pad = roll ? 0 : (hi - lo) * (phone ? 0.09 : 0.08); lo -= pad; hi += pad; if (V.auto) { V.lo = lo; V.hi = hi; } else { lo = V.lo; hi = V.hi; }
  const yOf = (p) => (hi - p) / (hi - lo) * mH, pOf = (y) => hi - y / mH * (hi - lo), bubC = BUB[S.bub] || BUB.neon, cd = CAND[S.cand] || CAND.glow; V.g = { W, Hh, pR, mH, axW, yOf, pOf, xOf, i0, i1, n, tick, pxMs, tE }; V.hit = [];
  g.save(); g.beginPath(); g.rect(0, 0, pR, mH); g.clip();
  // overnight hours, a shade darker; the 6:30 open and 1:00 close
  if (roll) { const h = heatMap(S.heat, tA - 4 / pxMs, tN, lo, hi, pR, mH); if (h) { g.save(); g.beginPath(); g.rect(0, 0, Math.max(0, Math.min(pR, xT(tN) + 1)), mH); g.clip(); g.imageSmoothingEnabled = false; const y1 = yOf(((h.k1 + 1) * h.grp - 0.5) * tick), y2 = yOf((h.k0 * h.grp - 0.5) * tick); g.drawImage(h.cv, xT(h.c0 * h.dt), y1, h.cols * h.dt * pxMs, y2 - y1); g.restore(); } }
  if (!roll && ov.sess && S.tf <= 900) { let s = -1; for (let i = i0; i <= i1 + 1; i++) { const off = i <= i1 && !E.isRth(B[i].t); if (off && s < 0) s = i; if (!off && s >= 0) { g.fillStyle = 'rgba(0,3,12,.34)'; g.fillRect(xOf(s) - bw / 2, 0, (i - s) * bw, Hh); s = -1; } } }
  // price grid
  const step = niceStep((hi - lo) / Math.max(3, mH / (phone ? 58 : 52)), tick); g.strokeStyle = 'rgba(90,150,255,.075)'; g.lineWidth = 1; g.beginPath(); for (let p = Math.ceil(lo / step) * step; p < hi; p += step) { const y = Math.round(yOf(p)) + 0.5; g.moveTo(0, y); g.lineTo(pR, y); } g.stroke();
  const tl = roll ? rollLabels(tA, tE, xT, phone ? 66 : 90) : timeLabels(B, i0, i1, bw, phone ? 62 : 78), lx = (q) => (roll ? q.x : xOf(q.i)); g.beginPath(); tl.forEach(q => { const x = Math.round(lx(q)) + 0.5; g.moveTo(x, 0); g.lineTo(x, Hh - axH); }); g.stroke();
  // volume by price: today's and the previous day's
  drawVP(g, yOf, tick, mH, pR, mH / ((hi - lo) / tick), [bubC[1], bubC[2]]);
  // gamma by strike, from the left edge: calls over puts reach right in green, puts over calls in pink
  if (ov.gexb && A.gx) { const st = A.gx.strikes.filter(s => s.p > lo && s.p < hi), mx = Math.max(1, ...A.gx.strikes.map(s => Math.abs(s.net))), gw = phone ? 54 : 110, hB = clamp(mH / ((hi - lo) / A.gx.f) * 0.34, 2, 13); st.forEach(s => { const y = yOf(s.p), w = Math.abs(s.net) / mx * gw, col = s.net >= 0 ? LVC.cw : LVC.pw, gr = g.createLinearGradient(0, 0, w + 1, 0); gr.addColorStop(0, hexA(col, 0.10)); gr.addColorStop(1, hexA(col, 0.5)); g.fillStyle = gr; g.fillRect(0, y - hB / 2, w, hB); }); }
  // VWAP and its bands
  const line = (a, col, w, glow, dash) => { g.save(); g.strokeStyle = typeof col === 'string' ? col : col[0]; g.lineWidth = w; g.lineJoin = 'round'; if (glow) { g.shadowColor = g.strokeStyle; g.shadowBlur = glow; } if (dash) g.setLineDash(dash); let on = false; g.beginPath(); for (let i = Math.max(0, i0 - 1); i <= i1; i++) { const v = a(i); if (!isNum(v)) { on = false; continue; } const x = xOf(i), y = yOf(v); if (on === false || (on && Math.abs(i - on) > 1)) g.moveTo(x, y); else g.lineTo(x, y); on = i || 0.5; } g.stroke(); g.restore(); };
  if (roll && ov.vwap && A.vwS) { const w = A.vwS.w, M = A.m1, sd = A.vwS.sd, one = (k, a, d) => { g.save(); g.strokeStyle = hexA(C.vwap, a); g.lineWidth = k ? 1 : 2; if (d) g.setLineDash(d); g.beginPath(); let on = false; for (let i = Math.max(0, M.length - 45); i < M.length; i++) { if (!isNum(w[i]) || sd[i] === 0 || (i > 0 && E.isRth(M[i].t) !== E.isRth(M[i - 1].t))) { on = false; continue; } const x = xT(i === M.length - 1 ? tN : M[i].t + 6e4), y = yOf(w[i] + k * sd[i]); if (on) g.lineTo(x, y); else g.moveTo(x, y); on = true; } g.stroke(); g.restore(); }; one(0, 0.95); if (ov.vwb) [-2, -1, 1, 2].forEach(k => one(k, 0.4, [4, 4])); }
  const brk = (i) => i > 0 && X.vw.sd[i] === 0; if (!roll && ov.vwb && ov.vwap) { [1, 2].forEach(k => { line(i => (brk(i) ? NaN : X.vw.w[i] + k * X.vw.sd[i]), hexA(C.vwap, k === 1 ? 0.45 : 0.28), 1, 0, [4, 4]); line(i => (brk(i) ? NaN : X.vw.w[i] - k * X.vw.sd[i]), hexA(C.vwap, k === 1 ? 0.45 : 0.28), 1, 0, [4, 4]); }); } if (!roll && ov.vwap) line(i => (brk(i) ? NaN : X.vw.w[i]), C.vwap, 1.8, 6);
  // levels, their names kept clear of each other on the right
  const tags = []; const lvl = (p, k, col, dash, w, glow, al, noLab) => { const y = yOf(p); if (y < 2 || y > mH - 2) return; g.save(); g.strokeStyle = hexA(col, al || 0.72); g.lineWidth = w || 1; if (dash) g.setLineDash(dash); if (glow) { g.shadowColor = col; g.shadowBlur = 8; } g.beginPath(); g.moveTo(0, Math.round(y) + 0.5); g.lineTo(pR, Math.round(y) + 0.5); g.stroke(); g.restore(); if (!noLab) tags.push({ y, k, col }); };
  vpLines(lvl); A.dl.list.forEach(l => S.lv[l.col] && lvDraw(lvl, l.p, l.k, l.col));
  if (A.gx && (S.lv.cw || S.lv.pw || S.lv.fl)) { const G1 = A.gx; const band = (p, col) => { const y = yOf(p), h = Math.max(6, (yOf(p - 0.15 * (A.atr || 0)) - y)); const gr = g.createLinearGradient(0, y - h, 0, y + h); gr.addColorStop(0, hexA(col, 0)); gr.addColorStop(0.5, hexA(col, 0.16)); gr.addColorStop(1, hexA(col, 0)); g.fillStyle = gr; g.fillRect(0, y - h, pR, h * 2); }; if (G1.cw && S.lv.cw) { band(G1.cw, lineOf('cw').c); lvDraw(lvl, G1.cw, 'CALL WALL', 'cw', 1); } if (G1.pw && S.lv.pw) { band(G1.pw, lineOf('pw').c); lvDraw(lvl, G1.pw, 'PUT WALL', 'pw', 1); } if (G1.flip && S.lv.fl) lvDraw(lvl, G1.flip, 'γ FLIP', 'fl', 1);
    // the ones off the screen: which way, and how far
    const off = { up: [], dn: [] }; [[G1.cw, 'CALL WALL', 'cw'], [G1.flip, 'γ FLIP', 'fl'], [G1.pw, 'PUT WALL', 'pw']].forEach(([p, k, key]) => { const L1 = lineOf(key), col = L1.c; if (!p || !S.lv[key] || !L1.lab) return; const y = yOf(p); if (y < 2) off.up.push([p, k, col]); else if (y > mH - 2) off.dn.push([p, k, col]); }); g.font = (phone ? '600 9.5px ' : '600 10.5px ') + FONTC; g.textBaseline = 'middle'; g.textAlign = 'left';
    [['up', '▲ ', phone ? 62 : 13], ['dn', '▼ ', mH - 11]].forEach(([d, ar, y]) => { const oh = $('ohlc'); let x = phone ? 8 : d === 'up' && oh ? oh.offsetLeft + oh.offsetWidth + 12 : 8; off[d].forEach(([p, k, col]) => { const s = ar + k + ' ' + px(p).replace('.00', '') + ' (' + sg(p - A.B.last) + ')', w = g.measureText(s).width; g.fillStyle = 'rgba(3,9,21,.8)'; rr(g, x, y - 8, w + 12, 16, 5); g.fill(); g.strokeStyle = hexA(col, 0.55); g.lineWidth = 1; g.stroke(); g.fillStyle = col; g.fillText(s, x + 6, y + 0.5); x += w + 18; if (phone && d === 'up' && off.up.length > 1) { x = 8; y += 19; } }); }); }

  // candles
  const both = S.mode === 'big' || S.mode === 'bar', bars = S.mode !== 'bub' && !roll; if (roll) rollPath(g, xT, yOf, tA, tN, pxMs); if (bars && !foot) { const w = Math.max(1, Math.min(bw * 0.68, 26)); for (let i = i0; i <= i1; i++) { const b = B[i], x = xOf(i), up = b.c >= b.o, yo = yOf(b.o), yc = yOf(b.c); g.globalAlpha = both ? 0.86 : 1; g.fillStyle = up ? cd[3] : cd[4]; const wx = Math.round(x); g.fillRect(wx - 0.5, yOf(b.h), 1, Math.max(1, yOf(b.l) - yOf(b.h))); g.fillStyle = up ? cd[1] : cd[2]; g.fillRect(x - w / 2, Math.min(yo, yc), w, Math.max(1, Math.abs(yc - yo))); } g.globalAlpha = 1; }
  if (S.mode === 'bub') { g.save(); g.strokeStyle = 'rgba(156,196,255,.55)'; g.lineWidth = 1.3; g.beginPath(); for (let i = i0; i <= i1; i++) { const x = xOf(i), y = yOf(B[i].c); if (i === i0) g.moveTo(x, y); else g.lineTo(x, y); } g.stroke(); g.restore(); }
  if (foot) drawFoot(g, B, i0, i1, xOf, yOf, bw, mH, lo, hi, tick, bubC);
  // the 5 and the 25, 525's way: the 25 twice as thick and always glowing, the crosses marked
  if (ov.ma && !roll) { const seg = (a, cu, cdn, w, gl, pick) => { for (let i = Math.max(26, i0); i <= i1; i++) { if (!isNum(a[i - 1]) || !isNum(a[i])) continue; g.strokeStyle = pick(i) ? cu : cdn; g.lineWidth = w; g.beginPath(); g.moveTo(xOf(i - 1), yOf(a[i - 1])); g.lineTo(xOf(i), yOf(a[i])); g.stroke(); } }; g.save(); g.lineCap = 'round'; const p25 = (i) => X.a25[i] >= X.a25[Math.max(0, i - 3)]; g.globalAlpha = 0.2; seg(X.a25, C.m25u, C.m25d, 8, 0, p25); g.globalAlpha = 1; seg(X.a25, C.m25u, C.m25d, 2.8, 0, p25); seg(X.a5, C.m5u, C.m5d, 1.5, 0, (i) => X.a5[i] >= X.a25[i]);
    for (let i = Math.max(27, i0); i <= i1; i++) { const s1 = X.a5[i] - X.a25[i], s0 = X.a5[i - 1] - X.a25[i - 1]; if (!isNum(s0) || s1 * s0 >= 0) continue; const x = xOf(i), y = yOf(X.a25[i]), up = s1 > 0; g.fillStyle = up ? '#3ee8ff' : '#ff5ca8'; g.beginPath(); const h = 5.5; if (up) { g.moveTo(x, y + 6); g.lineTo(x - h, y + 6 + h * 1.6); g.lineTo(x + h, y + 6 + h * 1.6); } else { g.moveTo(x, y - 6); g.lineTo(x - h, y - 6 - h * 1.6); g.lineTo(x + h, y - 6 - h * 1.6); } g.fill(); } g.restore(); }

  // BUBBLES
  const big = roll && !(S.bubMan > 0) ? E.bigAt(A.G, S.bubRate * 3.4 * Math.pow(300 / S.span, 0.7)) : S.bubMan > 0 || S.tf <= 60 ? E.bigThr(A.G) : E.bigAt(A.G, S.bubRate * Math.pow(60 / S.tf, 0.6)), mxR = (phone ? 22 : 30) * Math.sqrt(S.bubSize), ball = (x, y, r, col, abs, txt, a) => {
    g.globalAlpha = a || 1; const hal = g.createRadialGradient(x, y, r * 0.8, x, y, r * 1.55); hal.addColorStop(0, hexA(abs ? C.abs : col, 0.32)); hal.addColorStop(1, hexA(abs ? C.abs : col, 0)); g.fillStyle = hal; g.beginPath(); g.arc(x, y, r * 1.55, 0, 6.2832); g.fill();
    const f = g.createRadialGradient(x - r * 0.35, y - r * 0.4, r * 0.1, x, y, r); if (abs) { f.addColorStop(0, '#ffffe0'); f.addColorStop(0.5, C.abs); f.addColorStop(1, 'rgba(214,222,0,.85)'); } else { f.addColorStop(0, hexA(col, 0.9)); f.addColorStop(0.6, hexA(col, 0.5)); f.addColorStop(1, hexA(col, 0.28)); } g.fillStyle = f; g.beginPath(); g.arc(x, y, r, 0, 6.2832); g.fill(); g.lineWidth = abs ? Math.max(2, r * 0.16) : 1.3; g.strokeStyle = abs ? col : hexA(col, 0.95); g.stroke();
    if (txt && r >= 10.5) { g.fillStyle = abs ? '#101400' : '#fff'; g.font = '600 ' + clamp(Math.round(r * 0.68), 9, 14) + 'px ' + FONTC; g.textAlign = 'center'; g.textBaseline = 'middle'; g.fillText(txt, x, y + 0.5); } g.globalAlpha = 1; };
  if (S.mode === 'big' || S.mode === 'bub' || roll) { const L = A.G.list, t0 = roll ? tA - 2e3 : B[i0].t - ms, t1 = roll ? tN : B[i1].t + ms; let q = L.length - 1, cnt = 0; const vis = []; for (; q >= 0 && cnt < 900; q--) { const b = L[q]; if (b.t < t0) break; if (b.t > t1 || (b.s < big && !b.abs)) continue; vis.push(b); cnt++; } vis.sort((a, b) => a.abs - b.abs || b.s - a.s);
    for (const b of vis) { const i = roll ? 0 : idxAt(b.t); if (i < 0 || (!roll && b.t >= B[i].t + ms)) continue; if (b.abs && !ov.abs && b.syn) continue; const x = roll ? xT(b.t) : xOf(i) + ((b.t - B[i].t) / ms - 0.5) * bw * 0.85, y = yOf(b.p); if (y < -20 || y > mH + 20) continue; const ref = isNum(big) && big < Infinity ? big : b.s, r = clamp(5.2 * Math.sqrt(S.bubSize) * Math.pow(b.s / ref, 0.55), 3.5, mxR) * (b.abs && ov.abs ? 1.12 : 1); ball(x, y, b.abs ? Math.max(8, r) : r, b.side > 0 ? bubC[1] : bubC[2], b.abs && ov.abs, qf(b.s)); V.hit.push({ x, y, r: Math.max(r, 7), b }); } }
  if (S.mode === 'bar') { let mv = 1; for (let i = i0; i <= i1; i++) mv = Math.max(mv, B[i].v); for (let i = i0; i <= i1; i++) { const b = B[i]; if (!b.v) continue; const r = clamp(Math.sqrt(b.v / mv) * Math.min(mxR, bw * 1.5) * (0.55 + 0.6 * Math.min(1, Math.abs(b.d) / b.v * 4)), 2.5, mxR); const y = yOf(b.n && b.pv ? b.pv / b.v : (b.h + b.l + b.c) / 3); ball(xOf(i), y, r, b.d >= 0 ? bubC[1] : bubC[2], 0, sg(b.d).replace('+', '') && qf(Math.abs(b.d)), 0.9); V.hit.push({ x: xOf(i), y, r, bar: b }); } }
  if (roll && V.te == null) { const x = xT(tN), y = yOf(A.B.last), q = A.q, ph = (performance.now() % 1400) / 1400; g.strokeStyle = 'rgba(94,200,255,' + (0.6 * (1 - ph)).toFixed(2) + ')'; g.lineWidth = 2; g.beginPath(); g.arc(x, y, 5 + ph * 11, 0, 6.2832); g.stroke(); g.fillStyle = '#fff'; g.beginPath(); g.arc(x, y, 4, 0, 6.2832); g.fill();
    // the sizes waiting right now at the best bid and ask
    if (q && q.bs + q.as > 0 && Math.abs(q.bid - A.B.last) < 20 * tick) { A.qm = Math.max(q.bs, q.as, (A.qm || 1) * 0.995); const mw = rm - (phone ? 6 : 14), hB = clamp(mH / ((hi - lo) / tick) * 0.8, 6, 15); [[q.ask, q.as, bubC[2]], [q.bid, q.bs, bubC[1]]].forEach(([p, s, col], j) => { let yy = yOf(p); const mid = yOf((q.bid + q.ask) / 2), off = hB / 2 + 1; yy = j ? Math.max(yy, mid + off) : Math.min(yy, mid - off); const w = Math.max(3, s / A.qm * mw); g.fillStyle = hexA(col, 0.5); g.fillRect(x + 9, yy - hB / 2, w, hB); if (!phone) { g.fillStyle = '#fff'; g.font = '600 10.5px ' + FONTC; g.textAlign = 'left'; g.textBaseline = 'middle'; g.fillText(qf(s), x + 13, yy + 0.5); } }); } }
  if (ov.abs && !roll && S.mode !== 'big' && S.mode !== 'bub') A.Ab.ev.forEach(ev => { const i = idxAt(ev.t); if (i < i0 || i > i1 || ev.t >= B[i].t + ms) return; const x = xOf(i), y = yOf(ev.p); ball(x, y, 8, ev.agg > 0 ? bubC[1] : bubC[2], 1, ''); V.hit.push({ x, y, r: 9, b: { t: ev.t, p: ev.p, s: ev.vol, side: ev.agg, abs: 1, ev } }); });

  // level names
  tags.sort((a, b) => a.y - b.y); const mr = []; tags.forEach(t => { const l = mr[mr.length - 1]; if (l && Math.abs(l.y0 - t.y) < 1.2) l.k += ' · ' + t.k; else mr.push({ y: t.y, y0: t.y, k: t.k, col: t.col }); }); for (let it = 0; it < 4; it++) for (let i = 1; i < mr.length; i++) { const d = mr[i].y - mr[i - 1].y; if (d < 12.5) { const m = (12.5 - d) / 2; mr[i].y += m; mr[i - 1].y -= m; } }
  g.font = (phone ? '600 9.5px ' : '600 10.5px ') + FONTC; g.textAlign = 'right'; g.textBaseline = 'middle'; mr.forEach(t => { const w = g.measureText(t.k).width; g.fillStyle = 'rgba(3,9,21,.74)'; g.fillRect(pR - w - 11, t.y - 6.5, w + 9, 13); g.fillStyle = t.col; g.fillText(t.k, pR - 6, t.y + 0.5); });

  // the practice trade: entry, stop and target, dragged to move
  const ys = []; const oline = (p, col, txt, key) => { const y = yOf(p); let ty = y; for (let j = 0; j < 4; j++) ys.forEach(q => { if (Math.abs(ty - q) < 21.5) ty = q + (ty >= q ? 22 : -22); }); ys.push(ty); ty = Math.max(ty, phone ? 58 : 44); g.save(); g.strokeStyle = col; g.lineWidth = 1.6; g.shadowColor = col; g.shadowBlur = 7; if (key === 'px') g.setLineDash([6, 4]); g.beginPath(); g.moveTo(0, y); g.lineTo(pR, y); g.stroke(); g.restore(); g.font = '700 11.5px ' + FONTC; const w = g.measureText(txt).width + 14; const x = Math.round(pR * 0.34); g.fillStyle = col; rr(g, x, ty - 10, w, 20, 5); g.fill(); g.fillStyle = '#04101f'; g.textAlign = 'left'; g.fillText(txt, x + 7, ty + 1); if (key) V.hit.push({ ord: key, y }); };
  if (po) { const u = openPnl(); oline(po.px, '#e3eeff', (po.dir > 0 ? 'LONG ' : 'SHORT ') + po.qty + '  ' + usd(u.usd), 'px'); const m = (p) => Math.round(po.dir * (p - po.px) / tick) * sp.tv * po.qty - 2 * S.fee * po.qty; if (po.stop != null) oline(po.stop, '#ff5ca8', 'STOP ' + usd(m(po.stop), 0), 'stop'); if (po.tgt != null) oline(po.tgt, '#19e3c8', 'TARGET ' + usd(m(po.tgt), 0), 'tgt'); }
  if (od) oline(od.px, '#ffd54f', (od.dir > 0 ? 'BUY ' : 'SELL ') + od.type.toUpperCase() + ' ' + od.qty, 'ord');
  g.restore();

  // lower panes: running delta, then each bar's. The line on top of each has a grip: drag it to make that pane taller or shorter
  V.div = []; if (cvdH) V.div.push({ k: 'c', y: mH, h: cvdH }); if (dH) V.div.push({ k: 'd', y: mH + cvdH, h: dH });
  let y0 = mH; const pane = (h, name) => { g.fillStyle = 'rgba(5,15,36,.86)'; g.fillRect(0, y0, W, h); g.strokeStyle = '#1b3878'; g.beginPath(); g.moveTo(0, y0 + 0.5); g.lineTo(W, y0 + 0.5); g.stroke(); g.fillStyle = C.faint; g.font = '600 10px ' + FONTC; g.textAlign = 'left'; g.textBaseline = 'top'; return () => { g.fillStyle = C.dim; g.fillText(name, 6, y0 + 5); }; };
  if (cvdH) { const nm = pane(cvdH, 'CUMULATIVE DELTA'); let a = Infinity, z = -Infinity; for (let i = i0; i <= i1; i++) { a = Math.min(a, X.cv[i]); z = Math.max(z, X.cv[i]); } if (z - a < 1) z = a + 1; const f = (v) => y0 + 8 + (z - v) / (z - a) * (cvdH - 14); g.save(); g.beginPath(); g.rect(0, y0, pR, cvdH); g.clip(); if (a < 0 && z > 0) { g.strokeStyle = 'rgba(156,196,255,.25)'; g.setLineDash([3, 4]); g.beginPath(); g.moveTo(0, f(0)); g.lineTo(pR, f(0)); g.stroke(); g.setLineDash([]); }
    const up = X.cv[i1] >= X.cv[Math.max(i0, i1 - 10)], col = up ? bubC[1] : bubC[2], gr = g.createLinearGradient(0, y0, 0, y0 + cvdH); gr.addColorStop(0, hexA(col, 0.26)); gr.addColorStop(1, hexA(col, 0)); g.beginPath(); for (let i = i0; i <= i1; i++) { const x = xOf(i), y = f(X.cv[i]); if (i === i0) g.moveTo(x, y); else g.lineTo(x, y); } g.strokeStyle = col; g.lineWidth = 1.7; g.stroke(); g.lineTo(xOf(i1), y0 + cvdH); g.lineTo(xOf(i0), y0 + cvdH); g.fillStyle = gr; g.fill(); g.restore(); nm(); axTag(g, qf(Math.abs(X.cv[i1])) , pR, f(X.cv[i1]), axW, col, X.cv[i1] < 0); y0 += cvdH; }
  if (dH) { const nm = pane(dH, 'DELTA'); let z = 1; for (let i = i0; i <= i1; i++) z = Math.max(z, Math.abs(B[i].d)); const mid = y0 + dH / 2, w = Math.max(1, bw * 0.66); g.save(); g.beginPath(); g.rect(0, y0, pR, dH); g.clip(); for (let i = i0; i <= i1; i++) { const h = Math.abs(B[i].d) / z * (dH / 2 - 3); g.fillStyle = B[i].d >= 0 ? hexA(bubC[1], 0.85) : hexA(bubC[2], 0.85); g.fillRect(xOf(i) - w / 2, B[i].d >= 0 ? mid - h : mid, w, Math.max(0.5, h)); } g.restore(); nm(); y0 += dH; }

  V.div.forEach(q => { const on = V.dv === q.k, x = pR / 2; if (on) { g.strokeStyle = '#5ec8ff'; g.lineWidth = 2; g.beginPath(); g.moveTo(0, q.y); g.lineTo(W, q.y); g.stroke(); } g.fillStyle = on ? '#5ec8ff' : 'rgba(94,140,230,.85)'; rr(g, x - 19, q.y - 3, 38, 6, 3); g.fill(); });
  // axes
  g.fillStyle = '#040c1c'; g.fillRect(pR, 0, axW, mH); g.fillRect(0, Hh - axH, W, axH); g.strokeStyle = '#13285a'; g.lineWidth = 1; g.beginPath(); g.moveTo(pR + 0.5, 0); g.lineTo(pR + 0.5, Hh); g.moveTo(0, Hh - axH + 0.5); g.lineTo(W, Hh - axH + 0.5); g.stroke();
  g.font = (phone ? '10.5px ' : '11.5px ') + FONTC; g.fillStyle = C.axis; g.textAlign = 'left'; g.textBaseline = 'middle'; const dp = step >= 1 ? 0 : 2, ly0 = yOf(A.B.last); for (let p = Math.ceil(lo / step) * step; p < hi; p += step) { const y = yOf(p); if (y > 8 && y < mH - 6 && !(y > ly0 - 17 && y < ly0 + 29)) g.fillText(p.toLocaleString('en-US', { minimumFractionDigits: dp, maximumFractionDigits: 2 }), pR + 5, y); }
  g.textAlign = 'center'; tl.forEach(q => { const x = lx(q); if (x > 24 && x < pR - 12) { g.fillStyle = q.day ? C.txt : C.axis; g.fillText(q.s, x, Hh - axH / 2 + 1); } });
  const lp = A.B.last, ly = yOf(lp), lb = B[n - 1], lc = lb.c >= lb.o ? cd[1] : cd[2] === '#000000' ? '#8a94a8' : cd[4]; if (ly > 0 && ly < mH) { g.save(); g.strokeStyle = hexA('#5ec8ff', 0.7); g.setLineDash([2, 3]); g.beginPath(); g.moveTo(0, Math.round(ly) + 0.5); g.lineTo(pR, Math.round(ly) + 0.5); g.stroke(); g.restore(); g.save(); g.shadowColor = '#2d7dff'; g.shadowBlur = 10; g.fillStyle = '#2d5bd0'; rr(g, pR + 1, ly - 10, axW - 2, 20, 4); g.fill(); g.restore(); g.fillStyle = '#fff'; g.font = '700 ' + (phone ? 11 : 12) + 'px ' + FONTC; g.textAlign = 'center'; g.fillText(px(lp), pR + axW / 2, ly + 1);
    const left = Math.max(0, Math.ceil((lb.t + ms - now()) / 1e3)); if (!roll && left <= S.tf && A.st[0] !== 'shut') { g.font = '10px ' + FONTC; g.fillStyle = C.dim; g.fillText(Math.floor(left / 60) + ':' + String(left % 60).padStart(2, '0'), pR + axW / 2, ly + 18); } }
  // crosshair
  if (V.mx >= 0 && V.mx < pR && V.my < Hh - axH) { g.strokeStyle = 'rgba(156,196,255,.5)'; g.setLineDash([4, 4]); g.beginPath(); let i = clamp(Math.round(n - 1 - (pR - rm + V.pan - V.mx) / bw), 0, n - 1); if (roll) { const t = tE - (pR - rm - V.mx) / pxMs; i = i1; while (i > i0 && B[i].t > t) i--; } const x = Math.round(roll ? V.mx : xOf(i)) + 0.5; g.moveTo(x, 0); g.lineTo(x, Hh - axH); if (V.my < mH) { g.moveTo(0, V.my + 0.5); g.lineTo(pR, V.my + 0.5); } g.stroke(); g.setLineDash([]); if (V.my < mH) { g.fillStyle = '#15295a'; rr(g, pR + 1, V.my - 9, axW - 2, 18, 4); g.fill(); g.fillStyle = '#fff'; g.font = '11.5px ' + FONTC; g.textAlign = 'center'; g.fillText(px(E.roundTick(pOf(V.my), tick)), pR + axW / 2, V.my + 1); } const s = T12(roll ? Math.min(tE, tE - (pR - rm - V.mx) / pxMs) : B[i].t, roll || S.tf < 60), w = g.measureText(s).width + 14; g.fillStyle = '#15295a'; rr(g, clamp(x - w / 2, 0, pR - w), Hh - axH + 1, w, axH - 2, 4); g.fill(); g.fillStyle = '#fff'; g.textAlign = 'center'; g.fillText(s, clamp(x, w / 2, pR - w / 2), Hh - axH / 2 + 1); readout(i); }
  else readout(n - 1); tip();
}
const wrapTxt = (g, s, x, y, w, lh) => { const o = []; let l = ''; String(s).split(' ').forEach(k => { if (g.measureText(l + ' ' + k).width > w && l) { o.push(l); l = k; } else l = l ? l + ' ' + k : k; }); o.push(l); o.forEach((q, i) => g.fillText(q, x, y + (i - (o.length - 1) / 2) * lh)); };
function rr(g, x, y, w, h, r) { g.beginPath(); g.moveTo(x + r, y); g.arcTo(x + w, y, x + w, y + h, r); g.arcTo(x + w, y + h, x, y + h, r); g.arcTo(x, y + h, x, y, r); g.arcTo(x, y, x + w, y, r); g.closePath(); }
function axTag(g, s, x, y, w, col, neg) { g.fillStyle = hexA(col, 0.22); g.fillRect(x + 1, y - 8, w - 1, 16); g.fillStyle = col; g.font = '700 11px ' + FONTC; g.textAlign = 'center'; g.textBaseline = 'middle'; g.fillText((neg ? '−' : '+') + s, x + w / 2, y + 1); }
function niceStep(raw, tick) { const c = [1, 2, 4, 8, 20, 40, 80, 100, 200, 400, 800, 1000, 2000, 4000, 8000]; for (const k of c) if (k * tick >= raw) return k * tick; return 16000 * tick; }
function timeLabels(B, i0, i1, bw, gap) { const out = [], need = gap / bw * S.tf / 60, c = [1, 2, 5, 10, 15, 30, 60, 120, 240, 360, 720, 1440], st = c.find(k => k >= need) || 1440; let lx = -1e9, pd = i0 > 0 ? E.tradeDay(B[i0].t) : null; for (let i = i0; i <= i1; i++) { const m = E.ptMin(B[i].t), d = E.tradeDay(B[i].t), nd = pd != null && d !== pd; pd = d; const x = i * bw; if (nd) { while (out.length && x - out[out.length - 1].x < gap * 0.8) out.pop(); out.push({ i, x, day: 1, s: E.dayStr(d).slice(5).replace(/^0/, '').replace('-0', '/').replace('-', '/') }); lx = x; } else if (m % st === 0 && (i === 0 || E.ptMin(B[i - 1].t) !== m) && x - lx >= gap * 0.8) { out.push({ i, x, s: E.hm(m) }); lx = x; } } return out; }
// footprint: at each price, what was sold into the bid and what was bought at the ask; a side three times its diagonal opposite is lit
function drawFoot(g, B, i0, i1, xOf, yOf, bw, mH, lo, hi, tick, col) {
  const rowPx = mH / ((hi - lo) / tick), grp = Math.max(1, Math.ceil(11 / rowPx)), h = rowPx * grp, fs = clamp(Math.floor(h * 0.8), 8, 12), w = bw * 0.92; g.textBaseline = 'middle';
  for (let i = i0; i <= i1; i++) { const b = B[i], x = xOf(i), up = b.c >= b.o; g.strokeStyle = up ? '#5ec8ff' : '#3a6cf0'; g.lineWidth = 1; g.strokeRect(x - w / 2, yOf(Math.max(b.o, b.c)) - rowPx / 2, w, Math.max(2, yOf(Math.min(b.o, b.c)) - yOf(Math.max(b.o, b.c)) + rowPx));
    g.fillStyle = up ? '#8ad8ff' : '#3a6cf0'; g.fillRect(x - w / 2 - 2, yOf(b.h), 1.5, Math.max(1, yOf(b.l) - yOf(b.h))); if (!b.fp) { g.fillStyle = C.faint; g.font = '9px ' + FONTC; g.textAlign = 'center'; if (bw > 40) g.fillText('no trades kept', x, yOf(b.h) - 8); continue; }
    const R = new Map(); let mx = 1, top = null; b.fp.forEach((r, k) => { const q = Math.floor(k / grp), z = R.get(q) || [0, 0]; z[0] += r[0]; z[1] += r[1]; R.set(q, z); }); R.forEach((r, q) => { if (r[0] + r[1] > mx) { mx = r[0] + r[1]; top = q; } });
    R.forEach((r, q) => { const y = yOf((q * grp + (grp - 1) / 2) * tick), v = r[0] + r[1], d = r[0] - r[1]; if (y < -20 || y > mH + 20) return; g.fillStyle = hexA(d >= 0 ? col[1] : col[2], 0.08 + 0.42 * v / mx); g.fillRect(x - w / 2, y - h / 2 + 0.5, w, h - 1); if (q === top) { g.strokeStyle = '#ffe08a'; g.strokeRect(x - w / 2 + 0.5, y - h / 2 + 0.5, w - 1, h - 1); }
      if (bw < 46) return; const below = R.get(q - 1) || [0, 0], above = R.get(q + 1) || [0, 0], bi = r[0] >= 3 * Math.max(1, below[1]) && r[0] > mx * 0.12, si = r[1] >= 3 * Math.max(1, above[0]) && r[1] > mx * 0.12; g.font = (bi || si ? '700 ' : '') + fs + 'px ' + FONTC; g.textAlign = 'right'; g.fillStyle = si ? '#ffd0e4' : '#b7c8ec'; if (si) { g.shadowColor = col[2]; g.shadowBlur = 6; } g.fillText(qf(r[1]), x - 5, y + 0.5); g.shadowBlur = 0; g.fillStyle = '#6f88b8'; g.textAlign = 'center'; g.fillText('×', x, y); g.textAlign = 'left'; g.fillStyle = bi ? '#d6fff8' : '#b7c8ec'; if (bi) { g.shadowColor = col[1]; g.shadowBlur = 6; } g.fillText(qf(r[0]), x + 5, y + 0.5); g.shadowBlur = 0; }); }
}
// the running delta on five-second bars, for the rolling view's lower pane
function cvd5() { const w = performance.now(), n = A.B.sec.length; if (!A.ov5 || A.ov5.n !== n || w - A.ov5.at > 400) A.ov5 = { n, at: w, cv: E.cvd(A.B.sec) }; return A.ov5; }
function readout(i) { const roll = S.mode === 'roll', el = $('ohlc'), b = (roll ? A.B.sec : A.bars)[i]; if (!el || !b) return; const u = b.c >= b.o; const h = '<b>' + S.inst + '</b> ' + (roll ? T12(b.t, 1) : TFS.find(x => x[0] === S.tf)[1]) + ' <span class="oo">O ' + px(b.o) + ' H ' + px(b.h) + ' L ' + px(b.l) + '</span> <span style="color:' + (u ? '#5ec8ff' : '#7da2ff') + '">C ' + px(b.c) + '</span> <span class="oo">V ' + qf(b.v) + '</span> <span style="color:' + (b.d >= 0 ? C.up : C.dn) + '">Δ ' + (b.d < 0 ? '−' : '+') + qf(Math.abs(b.d)) + (b.est ? '≈' : '') + '</span>'; if (el.__h !== h) { el.innerHTML = h; el.__h = h; } }
function tip() { const el = $('tip'); if (!el) return; let best = null; if (V.mx >= 0 && !V.drag) for (const h of V.hit) { if (h.ord || h.r == null) continue; const d = Math.hypot(h.x - V.mx, h.y - V.my); if (d <= h.r + 3 && (!best || h.r < best.r)) best = h; } if (!best) { el.style.display = 'none'; return; }
  let s; if (best.bar) { const b = best.bar; s = '<b>' + T12(b.t) + '</b><br>' + qf(b.v) + unit() + ' traded<br>Bought ' + qf((b.v + b.d) / 2) + ', sold ' + qf((b.v - b.d) / 2) + (b.est ? '<br><i>split is an estimate</i>' : ''); } else { const b = best.b; s = '<b style="color:' + (b.side > 0 ? C.up : C.dn) + '">' + (b.syn || b.ev ? qf(b.ev ? b.ev.vol : b.s) + unit() + (b.side > 0 ? ' of buying absorbed' : ' of selling absorbed') : qf(b.s) + unit() + (b.side > 0 ? ' bought' : ' sold')) + '</b><br>' + px(E.roundTick(b.p, spec().tick)) + ' at ' + T12(b.t, 1) + (b.ev ? '<br>' + Math.round(b.ev.share * 100) + '% one side in 15 seconds; price didn\'t go' : ''); }
  el.innerHTML = s; el.style.display = 'block'; el.style.left = clamp(best.x + best.r + 8, 4, V.g.W - 190) + 'px'; el.style.top = clamp(best.y - 20, 4, V.g.Hh - 80) + 'px'; }

function chartEvents(cv) {
  const P = new Map(); let pinch = null; const at = (e) => { const r = cv.getBoundingClientRect(); return [e.clientX - r.left, e.clientY - r.top]; };
  cv.addEventListener('pointerdown', (e) => { e.preventDefault(); e.stopPropagation(); const [x, y] = at(e); try { cv.setPointerCapture(e.pointerId); } catch (q) { /* fine */ } P.set(e.pointerId, [x, y]); if (P.size === 2) { const a = Array.from(P.values()); pinch = { span: S.span, d: Math.hypot(a[0][0] - a[1][0], a[0][1] - a[1][1]), bw: V.bw, pan: V.pan, mx: (a[0][0] + a[1][0]) / 2 }; V.drag = null; return; }
    const dv = V.g && (V.div || []).map(q => [Math.abs(q.y - y), q]).filter(q => q[0] <= (e.pointerType === 'touch' ? 14 : 5)).sort((a, b) => a[0] - b[0])[0]; if (dv) { V.dv = dv[1].k; V.drag = { dv: dv[1].k, y, h: dv[1].h, moved: 0 }; V.mx = -1; V.dirty = true; return; }
    const tol = e.pointerType === 'touch' ? 16 : 7, o = V.g && x < V.g.pR && V.hit.filter(h => h.ord && h.ord !== 'px').map(h => [Math.abs(h.y - y), h]).filter(h => h[0] <= tol).sort((a, b) => a[0] - b[0])[0]; V.drag = o ? { ord: o[1].ord } : V.g && x > V.g.pR && y < V.g.mH ? { ax: 1, y, lo: V.lo, hi: V.hi } : { x, y, pan: V.pan, te: S.mode === 'roll' ? rollEdge() : 0, lo: V.lo, hi: V.hi, moved: 0, t: Date.now(), touch: e.pointerType === 'touch' }; });
  cv.addEventListener('pointermove', (e) => { const [x, y] = at(e); if (P.has(e.pointerId)) P.set(e.pointerId, [x, y]); if (pinch && P.size === 2) { const a = Array.from(P.values()), d = Math.hypot(a[0][0] - a[1][0], a[0][1] - a[1][1]); if (S.mode === 'roll') { spanTo(pinch.span * pinch.d / Math.max(20, d)); return; } zoomTo(pinch.bw * d / Math.max(20, pinch.d), pinch.mx, pinch.bw, pinch.pan); return; }
    const D = V.drag; if (!D) { if (e.pointerType !== 'touch') { V.mx = x; V.my = y; const nd = (V.div || []).find(q => Math.abs(q.y - y) <= 5); V.dv = nd ? nd.k : null; cv.style.cursor = nd ? 'row-resize' : V.g && x > V.g.pR ? 'ns-resize' : V.hit.some(h => h.ord && h.ord !== 'px' && Math.abs(h.y - y) <= 7) ? 'grab' : 'crosshair'; V.dirty = true; } return; }
    if (D.ord && V.g) { const p = E.roundTick(V.g.pOf(clamp(y, 0, V.g.mH)), spec().tick), o = A.P.pos; if (D.ord === 'ord' && A.P.ord) A.P.ord.px = p; else if (o && D.ord === 'stop' && o.dir * (A.B.last - p) > 0) o.stop = p; else if (o && D.ord === 'tgt' && o.dir * (p - A.B.last) > 0) o.tgt = p; V.dirty = true; return; }
    if (D.dv) { D.moved = Math.max(D.moved, Math.abs(y - D.y)); if (V.g) S.pane[D.dv] = clamp((D.h + D.y - y) / V.g.Hh, 0.03, 0.62); V.dirty = true; return; }
    if (D.ax) { const f = Math.exp((y - D.y) / 180), m = (D.lo + D.hi) / 2, h = (D.hi - D.lo) / 2 * f; V.auto = false; V.lo = m - h; V.hi = m + h; V.dirty = true; ui(); return; }
    D.moved = Math.max(D.moved, Math.hypot(x - D.x, y - D.y)); if (D.moved > 4) { V.mx = -1; if (S.mode === 'roll' && V.g) { rollTo(D.te - (x - D.x) / V.g.pxMs); } else V.pan = D.pan + (x - D.x); if (!V.auto && V.g) { const s = (D.hi - D.lo) / V.g.mH * (y - D.y); V.lo = D.lo + s; V.hi = D.hi + s; } V.dirty = true; } });
  const up = (e) => { const [x, y] = at(e); P.delete(e.pointerId); if (P.size < 2) pinch = null; const D = V.drag; V.drag = null; if (D && D.dv) { if (e.pointerType === 'touch') V.dv = null; save(); V.dirty = true; return; } if (D && D.moved <= 4 && D.touch) { if (V.mx >= 0 && Math.hypot(V.mx - x, V.my - y) < 24) V.mx = -1; else { V.mx = x; V.my = y; } } V.dirty = true; };
  cv.addEventListener('pointerup', up); cv.addEventListener('pointercancel', up); cv.addEventListener('pointerleave', (e) => { if (e.pointerType !== 'touch') { V.mx = -1; V.dirty = true; } });
  cv.addEventListener('wheel', (e) => { e.preventDefault(); e.stopPropagation(); const [x] = at(e); if (S.mode === 'roll' && V.g) { const side = Math.abs(e.deltaX) > Math.abs(e.deltaY) ? e.deltaX : e.shiftKey ? e.deltaY : 0; if (side) { rollTo(rollEdge() + side / V.g.pxMs); ui(); } else spanTo(S.span * Math.exp(e.deltaY * 0.0014)); } else if (Math.abs(e.deltaX) > Math.abs(e.deltaY)) { V.pan -= e.deltaX; V.dirty = true; } else zoomTo(V.bw * Math.exp(-e.deltaY * 0.0016), x, V.bw, V.pan); }, { passive: false });
  cv.addEventListener('dblclick', (e) => { e.preventDefault(); const y = at(e)[1], q = (V.div || []).find(z => Math.abs(z.y - y) <= 14); if (q) { delete S.pane[q.k]; save(); V.dirty = true; return; } home(); });
}
function zoomTo(bw, mx, bw0, pan0) { if (!V.g) return; const n = clamp(bw, 1.2, 140), rm = V.g.pR - V.g.xOf(V.g.n - 1) + V.pan, k = (V.g.pR - rm + pan0 - mx) / bw0; V.bw = n; V.pan = k * n - (V.g.pR - rm - mx); V.dirty = true; }
function spanTo(s) { S.span = Math.round(clamp(s, 30, 2100)); save(); V.dirty = true; ui(); }
function home() { V.pan = 0; V.te = null; if (S.lead) { S.lead = 0; save(); } V.rk = ''; V.auto = true; V.bw = S.mode === 'foot' ? 78 : V.g && V.g.W < 620 ? 7 : 9; V.dirty = true; ui(); }

/* ============================================================
 * SCREENS
 * ============================================================ */
let ROOT = null; const $ = (id) => (ROOT ? ROOT.querySelector('[data-id="' + id + '"]') : null);
const esc = (s) => String(s == null ? '' : s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
const paint = (id, h) => { const el = $(id); if (el && el.__h !== h) { el.__h = h; el.innerHTML = h; } };
const phone = () => { const r = ROOT && ROOT.getBoundingClientRect(); return !!r && r.width < 860; };
const LOGO = '<svg class="wm" height="21" viewBox="7.6 0 291.3 116.0" role="img" aria-label="5·25"><defs><filter id="lgmic" x="-30%" y="-30%" width="160%" height="160%"><feGaussianBlur in="SourceGraphic" stdDeviation="7" result="b"/><feMerge><feMergeNode in="b"/><feMergeNode in="b"/><feMergeNode in="SourceGraphic"/></feMerge></filter></defs><path d="M64.8 108H20.6Q15.6 108 15.6 103V86.8Q15.6 81.8 20.6 81.8H56.5Q60.2 81.8 60.2 78.6V73.1Q60.2 69.9 56.5 69.9H22Q17 69.9 17 64.9V13Q17 8 22 8H81.9Q86.9 8 86.9 13V29.5Q86.9 34.5 81.9 34.5H48.6V43.6H67.6Q78.8 43.6 85.4 49Q91.9 54.5 91.9 65.6V84.9Q91.9 95.5 84.6 101.8Q77.3 108 64.8 108Z" fill="#2f5fd8"/><circle cx="108.75" cy="58" r="11" fill="#c9d3e1"/><g transform="translate(24 0)"><path d="M172.7 108H106.6Q101.6 108 101.6 103V79.1Q101.6 68.3 104.4 62.4Q107.2 56.6 112.1 53.6Q117 50.6 123.4 48.7L142 42.9Q144.3 42.2 145 41.1Q145.8 40.1 145.8 37.9Q145.8 35.8 145 35Q144.1 34.2 142 34.2H111.9Q106.9 34.2 106.9 29.2V13Q106.9 8 111.9 8H152.9Q164.8 8 171.1 13.9Q177.3 19.8 177.3 31.1V44.1Q177.3 54.7 171.6 60.1Q165.8 65.5 155.6 68.7L136.8 74.7Q134.7 75.2 133.9 75.8Q133.1 76.5 133.1 78.8V81.8H172.7Q177.7 81.8 177.7 86.8V103Q177.7 108 172.7 108Z" fill="#19e3c8" filter="url(#lgmic)"/><path d="M239.8 108H195.7Q190.7 108 190.7 103V86.8Q190.7 81.8 195.7 81.8H231.5Q235.3 81.8 235.3 78.6V73.1Q235.3 69.9 231.5 69.9H197.1Q192.1 69.9 192.1 64.9V13Q192.1 8 197.1 8H256.9Q261.9 8 261.9 13V29.5Q261.9 34.5 256.9 34.5H223.6V43.6H242.6Q253.9 43.6 260.4 49Q266.9 54.5 266.9 65.6V84.9Q266.9 95.5 259.6 101.8Q252.3 108 239.8 108Z" fill="#19e3c8" filter="url(#lgmic)"/></g></svg>';
const FONT = '"Bahnschrift","Barlow Semi Condensed","Barlow","Segoe UI",system-ui,sans-serif';
const CSS = `
#hc-mic{--frame:#050d1c;--surf:#0a1730;--surf2:#0e1f40;--surf3:#15295a;--line:#13285a;--line2:#1b3878;--bd:#02060f;--hdr:#061024;--tool:#09162e;--inp:#08142c;--inp2:#050e20;--knob:#2d5bd0;--txt:#e3eeff;--dim:#9db8e6;--faint:#7f97c6;--cyan:#00bcd4;--teal:#19e3c8;--pink:#ff5ca8;--gold:#ffd54f;--orange:#ff9800;--blue:#5ec8ff;--green:#4caf50;--red:#f23645;
position:fixed;inset:0;z-index:2147483000;background:var(--frame);color:var(--txt);font:13px/1.35 ${FONT};font-variant-numeric:tabular-nums;display:flex;flex-direction:column;overflow:hidden;-webkit-font-smoothing:antialiased;letter-spacing:.1px;text-align:left}
#hc-mic.d23{right:34%}#hc-mic.d12{right:50%}#hc-mic.hide{display:none}
#hc-mic *{box-sizing:border-box}#hc-mic button{font:inherit;color:inherit;cursor:pointer;touch-action:manipulation}#hc-mic h2,#hc-mic h3,#hc-mic p,#hc-mic ul{margin:0}
#hc-mic input,#hc-mic select{font:inherit;color:var(--txt);background:var(--inp);border:1px solid var(--line2);border-radius:5px;padding:5px 8px;outline:none;min-width:0}
#hc-mic input:focus,#hc-mic select:focus{border-color:var(--cyan);box-shadow:0 0 0 2px rgba(0,188,212,.2)}#hc-mic :focus-visible{outline:2px solid var(--cyan);outline-offset:1px}
#hc-mic ::-webkit-scrollbar{width:9px;height:9px}#hc-mic ::-webkit-scrollbar-thumb{background:#21407f;border-radius:6px;border:2px solid var(--frame)}#hc-mic ::-webkit-scrollbar-track{background:transparent}
#hc-mic .top{flex:0 0 auto;min-height:54px;display:flex;align-items:center;gap:12px;padding:0 12px 0 10px;padding-top:env(safe-area-inset-top);background:var(--hdr);border-bottom:1px solid var(--bd)}
#hc-mic .logo{position:relative;flex:0 0 auto;padding-bottom:20px}#hc-mic .logo em{position:absolute;left:0;right:0;bottom:-1px;text-align:center;font-style:normal;font-size:9.5px;line-height:1;font-weight:600;letter-spacing:.3px;color:var(--dim)}#hc-mic .logo svg{display:block}#hc-mic .logo span{position:absolute;left:0;right:0;bottom:10px;line-height:1;text-align:center;font-size:9px;font-weight:700;letter-spacing:2.6px;color:var(--blue);text-shadow:0 0 8px rgba(94,200,255,.7)}
#hc-mic .seg{display:inline-flex;border:1px solid var(--line2);border-radius:7px;overflow:hidden;flex:0 0 auto;background:var(--inp2)}#hc-mic .seg button{border:0;background:transparent;padding:6px 12px;font-weight:600;color:var(--dim)}#hc-mic .seg button.on{background:var(--cyan);color:#021018}#hc-mic .seg.s button{padding:4px 9px;font-size:12px}#hc-mic .seg.b button.on{background:var(--surf3);color:#fff}
#hc-mic .tpx{display:flex;flex-direction:column;line-height:1.05;min-width:104px}#hc-mic .tpx b{font-size:21px;font-weight:600;text-shadow:0 0 14px rgba(94,200,255,.45)}#hc-mic .tpx span{font-size:12px}
#hc-mic .u{color:var(--teal)}#hc-mic .d{color:var(--pink)}#hc-mic .dim{color:var(--dim)}#hc-mic .fa{color:var(--faint)}#hc-mic .go{color:var(--gold)}#hc-mic .bl{color:var(--blue)}
#hc-mic .feed{display:flex;align-items:center;gap:7px;border:1px solid var(--line2);background:var(--inp2);border-radius:16px;padding:5px 12px;font-size:12px;font-weight:600;max-width:270px;flex:0 1 auto;min-width:0}#hc-mic .feed span{white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
#hc-mic .feed i{width:8px;height:8px;border-radius:50%;background:#777;flex:0 0 auto}#hc-mic .feed.tv i{background:#00e676;box-shadow:0 0 9px #00e676}#hc-mic .feed.etf i{background:var(--blue);box-shadow:0 0 9px var(--blue)}#hc-mic .feed.sim i,#hc-mic .feed.replay i{background:var(--gold);box-shadow:0 0 9px var(--gold)}#hc-mic .feed.err i,#hc-mic .feed.stale i{background:var(--red);box-shadow:0 0 9px var(--red)}#hc-mic .feed.sim{border-color:#8a7327;color:#ffe9a6}
#hc-mic .chips{display:flex;gap:6px;flex:1 1 0;min-width:0;height:24px;flex-wrap:wrap;overflow:hidden}#hc-mic .chip{display:inline-flex;align-items:center;gap:5px;height:24px;padding:0 9px;border-radius:12px;background:var(--surf2);font-size:12px;white-space:nowrap}#hc-mic .chip i{font-style:normal;color:var(--dim);font-size:11px}
#hc-mic .clock{font-size:12px;color:var(--dim);white-space:nowrap;text-align:right;line-height:1.2}
#hc-mic .nav{display:flex;gap:2px}#hc-mic .nav button{border:0;background:transparent;padding:7px 10px;border-radius:6px;color:var(--dim);font-weight:600}#hc-mic .nav button.on{background:var(--surf3);color:#fff}
#hc-mic .flash{flex:0 0 auto;max-height:0;overflow:hidden;font-size:12.5px;padding:0 14px;transition:max-height .15s;background:#10264f}#hc-mic .flash.on{max-height:60px;padding:6px 14px;border-bottom:1px solid var(--bd)}#hc-mic .flash.ok{background:#07403c}#hc-mic .flash.bad{background:#4f1436}#hc-mic .flash.cau{background:#4b3a0c}#hc-mic .flash.abs{background:#4a4c08;color:#fcffb0}
#hc-mic .body{flex:1 1 auto;min-height:0;display:flex}#hc-mic .col{flex:1 1 auto;min-width:0;display:flex;flex-direction:column}
#hc-mic .bar{flex:0 0 auto;display:flex;align-items:center;gap:7px;padding:6px 10px;background:var(--tool);border-bottom:1px solid var(--bd);flex-wrap:wrap}
#hc-mic .btn{border:1px solid var(--line2);background:var(--surf2);border-radius:6px;padding:5px 10px;font-size:12.5px;font-weight:600;white-space:nowrap}#hc-mic .btn:hover{background:var(--surf3)}#hc-mic .btn.on{border-color:var(--cyan);color:#c9f6fc;box-shadow:0 0 10px rgba(0,188,212,.25)}#hc-mic .btn.pri{background:var(--cyan);color:#021018;border-color:var(--cyan)}#hc-mic .btn:disabled{opacity:.45;cursor:default}
#hc-mic .cw{flex:1 1 auto;min-height:0;position:relative;overflow:hidden}#hc-mic canvas{position:absolute;inset:0;width:100%;height:100%;display:block;touch-action:none;user-select:none;-webkit-user-select:none}
#hc-mic .ohlc{position:absolute;left:8px;top:6px;font-size:12px;color:var(--dim);pointer-events:none;background:rgba(3,9,21,.55);border-radius:5px;padding:2px 6px;max-width:calc(100% - 90px)}#hc-mic .ohlc b{color:#fff}
#hc-mic .mtf{position:absolute;left:8px;top:30px;font-size:11.5px;pointer-events:none;background:rgba(3,9,21,.55);border-radius:5px;padding:2px 6px;color:var(--dim)}#hc-mic .mtf b{font-weight:700}
#hc-mic .tip{position:absolute;display:none;pointer-events:none;background:#0b1c3e;border:1px solid var(--knob);border-radius:7px;padding:6px 9px;font-size:12px;box-shadow:0 0 18px rgba(45,91,208,.45);max-width:186px;z-index:4}
#hc-mic .rst{position:absolute;right:76px;bottom:30px;z-index:3}
#hc-mic .side{flex:0 0 344px;overflow:auto;background:var(--frame);border-left:1px solid var(--bd);padding:9px;display:flex;flex-direction:column;gap:9px}
#hc-mic .card{background:linear-gradient(180deg,#0b1a37,#081430);border:1px solid var(--line);border-radius:10px;padding:10px 11px;flex:0 0 auto}#hc-mic .card h3{font-size:13px;font-weight:700;display:flex;justify-content:space-between;align-items:center;gap:8px;margin-bottom:7px}#hc-mic .card h3 span{font-weight:500;font-size:11.5px;color:var(--dim)}
#hc-mic .sc{display:grid;grid-template-columns:1fr 1fr;gap:8px}#hc-mic .sc button{border:1px solid var(--line);background:var(--inp2);border-radius:9px;padding:7px 9px;text-align:left}#hc-mic .sc button.on{border-color:var(--knob);box-shadow:0 0 14px rgba(45,91,208,.35)}#hc-mic .sc .n{display:flex;align-items:baseline;justify-content:space-between}#hc-mic .sc .n b{font-size:23px;line-height:1.1}#hc-mic .sc .n em{font-style:normal;font-weight:700;font-size:12px}
#hc-mic .ten{display:flex;gap:2px;margin-top:5px}#hc-mic .ten i{flex:1;height:6px;border-radius:2px;background:#122754}#hc-mic .ten.l i.f{background:var(--teal);box-shadow:0 0 7px rgba(25,227,200,.7)}#hc-mic .ten.s i.f{background:var(--pink);box-shadow:0 0 7px rgba(255,92,168,.7)}
#hc-mic .rw{display:grid;grid-template-columns:62px 30px 1fr;gap:6px;font-size:12px;padding:3.5px 0;border-top:1px solid rgba(27,56,120,.5)}#hc-mic .rw:first-child{border-top:0}#hc-mic .rw b{font-weight:600}#hc-mic .rw span{color:var(--dim)}
#hc-mic .plan{display:grid;grid-template-columns:repeat(4,1fr);gap:6px;margin-top:8px}#hc-mic .plan div{background:var(--inp2);border-radius:7px;padding:5px 7px;font-size:11px;color:var(--dim)}#hc-mic .plan b{display:block;font-size:13px;color:var(--txt);font-weight:600}
#hc-mic .veto{margin-top:7px;font-size:12px;color:#ffd9a0;background:rgba(255,152,0,.12);border-radius:7px;padding:5px 8px}
#hc-mic .bs{display:grid;grid-template-columns:1fr 1fr;gap:8px}#hc-mic .bs button{border:0;border-radius:8px;padding:11px 6px;font-weight:700;font-size:15px}#hc-mic .buy{background:linear-gradient(180deg,#1ff0d3,#0ea995);color:#02201c!important;box-shadow:0 0 16px rgba(25,227,200,.35)}#hc-mic .sell{background:linear-gradient(180deg,#ff6fb3,#d92c7e);color:#2a0417!important;box-shadow:0 0 16px rgba(255,92,168,.35)}#hc-mic .bs button:disabled{opacity:.35;box-shadow:none}
#hc-mic .f3{display:grid;grid-template-columns:repeat(3,1fr);gap:7px;margin:8px 0}#hc-mic .f3 label,#hc-mic .fl{font-size:11px;color:var(--dim);display:flex;flex-direction:column;gap:3px}#hc-mic .f3 input,#hc-mic .f3 select{width:100%}
#hc-mic .pos{background:var(--inp2);border:1px solid var(--knob);border-radius:9px;padding:9px;box-shadow:0 0 14px rgba(45,91,208,.3)}#hc-mic .pos .big{font-size:22px;font-weight:700}#hc-mic .r3{display:grid;grid-template-columns:repeat(3,1fr);gap:6px;margin-top:8px}
#hc-mic .tabs{display:flex;gap:2px;border-bottom:1px solid var(--line);margin-bottom:8px}#hc-mic .tabs button{border:0;background:transparent;padding:6px 9px;color:var(--dim);font-weight:600;border-bottom:2px solid transparent}#hc-mic .tabs button.on{color:#fff;border-color:var(--cyan)}
#hc-mic .pr{height:16px;border-radius:5px;overflow:hidden;display:flex;font-size:10.5px;font-weight:700;color:#02131a;line-height:16px}#hc-mic .pr i{font-style:normal;background:var(--teal);padding-left:6px;white-space:nowrap;overflow:hidden}#hc-mic .pr s{text-decoration:none;background:var(--pink);flex:1;text-align:right;padding-right:6px;white-space:nowrap;overflow:hidden}
#hc-mic table{border-collapse:collapse;width:100%;font-size:12px}#hc-mic td,#hc-mic th{padding:3.5px 5px;text-align:right;border-bottom:1px solid rgba(27,56,120,.45);font-weight:400}#hc-mic th{color:var(--faint);font-size:11px}#hc-mic td:first-child,#hc-mic th:first-child{text-align:left}#hc-mic tr.ab td{background:rgba(247,255,60,.13);color:#fbffb0}#hc-mic tr.nowp td{background:rgba(45,91,208,.35);font-weight:700}
#hc-mic .kv{display:grid;grid-template-columns:repeat(3,1fr);gap:6px;margin-bottom:8px}#hc-mic .kv div{background:var(--inp2);border-radius:7px;padding:6px 8px;font-size:11px;color:var(--dim)}#hc-mic .kv b{display:block;font-size:15px;color:var(--txt);font-weight:600}
#hc-mic .page{flex:1 1 auto;overflow:auto;padding:16px 18px 40px}#hc-mic .in{max-width:1000px;margin:0 auto;display:flex;flex-direction:column;gap:12px}#hc-mic .page h2{font-size:18px;font-weight:700}#hc-mic .page h3{font-size:14px}#hc-mic .page p,#hc-mic .page li{color:#c6d6f5;font-size:13.5px;line-height:1.5;max-width:76ch}#hc-mic .page ul{padding-left:18px}#hc-mic .page li{margin:4px 0}#hc-mic .page a{color:var(--blue)}
#hc-mic .set{display:grid;grid-template-columns:repeat(auto-fill,minmax(270px,1fr));gap:10px 18px}#hc-mic .set label{display:flex;justify-content:space-between;align-items:center;gap:10px;font-size:13px}#hc-mic .set input:not([type=checkbox]){width:132px}#hc-mic .set select{width:172px}#hc-mic input[type=checkbox]{width:18px;height:18px;accent-color:var(--cyan);padding:0}
#hc-mic .pop{position:absolute;z-index:20;background:#0a1935;border:1px solid var(--knob);border-radius:10px;padding:8px;box-shadow:0 8px 40px rgba(0,0,0,.6),0 0 24px rgba(45,91,208,.35);min-width:220px;max-width:calc(100% - 16px);max-height:80%;overflow:auto}#hc-mic .pop .it{display:flex;align-items:center;justify-content:space-between;gap:12px;width:100%;border:0;background:transparent;text-align:left;padding:7px 8px;border-radius:6px}#hc-mic .pop .it:hover{background:var(--surf2)}#hc-mic .pop .it small{display:block;color:var(--dim);font-size:11.5px;font-weight:400;white-space:normal}#hc-mic .pop .it.on{background:var(--surf3)}#hc-mic .pop hr{border:0;border-top:1px solid var(--line);margin:6px 0}#hc-mic .sw{width:30px;height:17px;border-radius:9px;background:#1a3266;position:relative;flex:0 0 auto}#hc-mic .sw:after{content:"";position:absolute;width:13px;height:13px;border-radius:50%;background:#8aa5dc;left:2px;top:2px;transition:left .12s}#hc-mic .on>.sw{background:var(--cyan)}#hc-mic .on>.sw:after{left:15px;background:#fff}#hc-mic .pop .it.on.t{background:transparent}
#hc-mic .mnav,#hc-mic .mstrip{display:none}
#hc-mic.ph .top{gap:9px;min-height:50px;padding-left:9px;padding-right:9px}#hc-mic.ph .chips,#hc-mic.ph .top .nav,#hc-mic.ph .clock{display:none}#hc-mic.ph .feed{margin-left:auto;margin-right:0;padding:5px 10px;max-width:128px}#hc-mic.ph .tpx{min-width:78px}#hc-mic.ph .tpx b{font-size:17px}#hc-mic.ph .tpx span{font-size:11px}#hc-mic.ph .seg.inst button{padding:7px 8px;font-size:12px}#hc-mic.ph .logo svg{height:18px}#hc-mic.ph .logo span{font-size:8px;letter-spacing:1.8px}
#hc-mic.ph .bar{flex-wrap:nowrap;overflow-x:auto;padding:6px 8px;scrollbar-width:none}#hc-mic.ph .bar::-webkit-scrollbar{display:none}#hc-mic.ph .seg.s button{padding:7px 9px}#hc-mic.ph .btn{padding:7px 11px}#hc-mic.ph .side{flex:1 1 auto;border:0;padding:9px 9px 16px}#hc-mic.ph .oo{display:none}#hc-mic.ph .rst{right:64px}
#hc-mic.ph .mnav{display:flex;flex:0 0 auto;background:var(--hdr);border-top:1px solid var(--line);padding-bottom:env(safe-area-inset-bottom)}#hc-mic.ph .mnav button{flex:1;border:0;border-top:2px solid transparent;background:transparent;padding:11px 2px;font-weight:600;color:var(--dim);font-size:12.5px}#hc-mic.ph .mnav button.on{color:#fff;border-color:var(--cyan);background:var(--surf)}
#hc-mic.ph .mstrip{display:grid;grid-template-columns:1fr 1.25fr 1fr;gap:7px;padding:7px 8px;background:var(--tool);flex:0 0 auto}#hc-mic.ph .mstrip .mid{border:1px solid var(--line2);background:var(--inp2);border-radius:8px;font-size:12px;padding:3px 6px;text-align:center;line-height:1.3}#hc-mic.ph .mstrip .mid b{font-size:14px}#hc-mic.ph .mstrip>button.buy,#hc-mic.ph .mstrip>button.sell{border:0;border-radius:8px;font-weight:700;font-size:15px;padding:10px 4px}#hc-mic.ph .mstrip button:disabled{opacity:.35}
#hc-mic.ph .page{padding:12px 11px 26px}#hc-mic.ph input,#hc-mic.ph select{font-size:16px}#hc-mic.ph .tabs{overflow-x:auto}
#hc-mic-pill{position:fixed;left:14px;bottom:14px;z-index:2147483001;background:#061024;border:1px solid #2d5bd0;border-radius:22px;padding:7px 14px;cursor:pointer;color:#5ec8ff;font:700 12px ${FONT};letter-spacing:1.5px;box-shadow:0 0 18px rgba(45,91,208,.6)}
#hc-mic.nar .chips{display:none}#hc-mic.nar .feed{margin-right:auto;min-width:104px}#hc-mic.nar2 .clock{display:none}
#hc-mic .ptop{position:sticky;top:-8px;z-index:2;display:flex;align-items:center;justify-content:space-between;gap:12px;margin:-8px -8px 6px;padding:7px 7px 7px 14px;background:#0d2045;border-bottom:1px solid var(--line2);border-radius:10px 10px 0 0;font-size:14px}#hc-mic .ptop.pg{position:static;margin:0;border-radius:0;flex:0 0 auto;padding:8px 14px 8px 18px;font-size:16px}#hc-mic.ph .ptop.pg{border-radius:0;padding:7px 9px 7px 16px;font-size:17px}#hc-mic .px{width:34px;height:32px;border:1px solid var(--line2);border-radius:8px;background:var(--surf3);color:#fff;font-size:15px;line-height:1;padding:0}#hc-mic .px:hover{background:var(--knob)}#hc-mic .lrow{display:flex;align-items:center;gap:4px}#hc-mic .lrow .it{flex:1 1 auto;min-width:0}#hc-mic .lrow .ed{padding:4px 9px;font-size:12px;flex:0 0 auto}#hc-mic .allr{display:flex;align-items:center;gap:6px;padding:3px 8px;font-size:13px}#hc-mic .allr span{flex:1}#hc-mic .lrow .lb:not(.on){color:var(--faint);text-decoration:line-through}#hc-mic .lnp{vertical-align:middle;margin-right:8px}#hc-mic .led{margin:2px 6px 8px;padding:9px 11px;background:var(--inp2);border:1px solid var(--line2);border-radius:9px;display:flex;flex-direction:column;gap:9px}#hc-mic .led label,#hc-mic .led .lr{display:flex;align-items:center;justify-content:space-between;gap:12px;font-size:12.5px}#hc-mic .led b{color:var(--blue);font-weight:600;margin-left:4px}
#hc-mic.ph .pop{left:0!important;right:0;top:auto!important;bottom:0;max-width:none;max-height:88%;border-radius:14px 14px 0 0;border-width:1px 0 0;padding-bottom:calc(8px + env(safe-area-inset-bottom));overscroll-behavior:contain}#hc-mic.ph .pop.hf{max-height:52%}#hc-mic .half{margin-left:auto}#hc-mic.ph .ptop{border-radius:14px 14px 0 0;font-size:15.5px;padding:8px 9px 8px 16px}#hc-mic.ph .px{width:44px;height:40px;font-size:18px}#hc-mic.ph .lrow .ed{padding:9px 12px;font-size:13px}#hc-mic.ph .led label,#hc-mic.ph .led .lr{font-size:14px;min-height:34px}
#hc-mic .vpsg{display:grid;grid-template-columns:repeat(3,1fr);gap:6px;padding:0 6px 6px}#hc-mic .vps{border:1px solid var(--line);background:#030915;border-radius:8px;padding:4px 3px 5px;font-size:11px;color:var(--dim);display:flex;flex-direction:column;align-items:center;gap:3px;line-height:1.15}#hc-mic .vps img{width:100%;max-width:108px;display:block}#hc-mic .vps.on{border-color:var(--cyan);color:#fff;box-shadow:0 0 12px rgba(0,188,212,.35)}#hc-mic input[type=range]{padding:0;border:0;background:transparent;width:150px;accent-color:var(--cyan)}#hc-mic input[type=color]{width:46px;height:28px;padding:2px}
@media (prefers-reduced-motion:reduce){#hc-mic *{transition:none!important}}
`;

/* ---------------- frame ---------------- */
function mount() {
  if (ROOT) return; if (typeof document === 'undefined' || !document.body) return; const st = document.createElement('style'); st.textContent = CSS; (document.head || document.documentElement).appendChild(st);
  ROOT = document.createElement('div'); ROOT.id = 'hc-mic'; if (TV) { ROOT.className = S.dock === 'full' ? '' : S.dock; }
  ROOT.innerHTML = '<header class="top"><div class="logo" title="525 Micros ' + VERSION + '">' + LOGO + '<span>MICROS</span><em aria-label="Version ' + VERSION + '">' + VERSION + '</em></div><div class="seg inst" data-id="inst"></div><div class="tpx" data-id="tpx"></div><button class="feed" data-id="feed" data-act="pop" data-p="feed"></button><div class="chips" data-id="chips"></div><div class="clock" data-id="clock"></div><nav class="nav" data-id="nav"></nav></header><div class="flash" data-id="flash" role="status"></div><div class="body" data-id="body"></div><nav class="mnav" data-id="mnav"></nav>';
  document.body.appendChild(ROOT);
  if (TV) { const p = document.createElement('button'); p.id = 'hc-mic-pill'; p.textContent = '5·25 MICROS'; p.onclick = () => setDock('full'); document.body.appendChild(p); p.style.display = S.dock === 'hide' ? '' : 'none'; }
  ['wheel', 'mousedown', 'keydown', 'keyup', 'keypress', 'dblclick', 'contextmenu'].forEach(k => ROOT.addEventListener(k, (e) => e.stopPropagation(), k === 'wheel' ? { passive: true } : false));
  ROOT.addEventListener('click', onClick); ROOT.addEventListener('change', onChange); ROOT.addEventListener('keydown', (e) => { if (e.key === 'Escape' && popEl) closePop(); }); document.addEventListener('keydown', (e) => { if (e.key === 'Escape' && popEl && !(TV && S.dock === 'hide')) closePop(); }); ROOT.addEventListener('input', (e) => { if (e.target.dataset && e.target.dataset.ls) { lineSet(e.target); return; } const k = e.target.dataset && e.target.dataset.vpr; if (!k) return; const o = S.vp[V.vpk === 'p' ? 'p' : 't']; o[k] = e.target.type === 'color' ? e.target.value : +e.target.value; save(); V.dirty = true; }); const size = () => { const w = ROOT.getBoundingClientRect().width; ROOT.classList.toggle('nar', w < 1240); ROOT.classList.toggle('nar2', w < 1080); }; size(); new ResizeObserver(() => { size(); const w = phone(); if (w !== A.ph) { A.ph = w; frame(); } V.dirty = true; }).observe(ROOT); A.ph = phone(); frame();
}
function setDock(d) { S.dock = d; save(); if (!ROOT) return; ROOT.classList.remove('d23', 'd12', 'hide'); if (d !== 'full') ROOT.classList.add(d); const p = document.getElementById('hc-mic-pill'); if (p) p.style.display = d === 'hide' ? '' : 'none'; if (d !== 'hide' && !A.feed) startFeed('tv'); V.dirty = true; ui(true); }
let framed = '';
function frame() {
  if (!ROOT) return; const ph = !!A.ph; ROOT.classList.toggle('ph', ph); const key = [ph, S.page, ph ? S.mtab : ''].join('|'), body = $('body'); closePop();
  if (framed !== key) { framed = key; const chart = '<div class="col"><div class="bar" data-id="bar"></div><div class="cw"><canvas data-id="cv" aria-label="Price chart"></canvas><div class="ohlc" data-id="ohlc"></div><div class="mtf" data-id="mtf"></div><div class="tip" data-id="tip"></div><button class="btn rst" data-id="rst" data-act="home" style="display:none">Latest ›</button></div><div class="mstrip" data-id="mstrip"></div></div>';
    const cards = '<div class="card" data-id="score"></div><div class="card" data-id="ticket"></div><div class="card" data-id="lower"></div><div class="card" data-id="dayc"></div>';
    const out = (t) => '<div class="ptop pg"><b>' + t + '</b><button class="px" data-act="out" aria-label="Back to the chart">✕</button></div>', wrap = (t, h) => '<div class="col">' + out(t) + h + '</div>';
    body.innerHTML = S.page !== 'desk' ? wrap({ journal: 'Journal', set: 'Settings', guide: 'Guide', more: 'More' }[S.page] || '', '<div class="page"><div class="in" data-id="page"></div></div>') : !ph ? chart + '<aside class="side">' + cards + '</aside>' : S.mtab === 'chart' ? chart : S.mtab === 'trade' ? wrap('Trade', '<aside class="side"><div class="card" data-id="score"></div><div class="card" data-id="ticket"></div><div class="card" data-id="dayc"></div></aside>') : wrap('Flow', '<aside class="side"><div class="card" data-id="lower"></div></aside>');
    const cv = $('cv'); if (cv) chartEvents(cv); if (S.page !== 'desk') pageHtml(true); }
  V.dirty = true; ui(true);
}
let uiT = 0, uiAt = 0; function ui(nowp) { if (!ROOT) return; if (nowp || performance.now() - uiAt > 280) { clearTimeout(uiT); uiT = 0; uiAt = performance.now(); panels(); } else if (!uiT) uiT = setTimeout(() => { uiT = 0; uiAt = performance.now(); panels(); }, 290); }
const seg = (act, items, on, cls) => '<div class="seg ' + (cls || '') + '">' + items.map(([v, l]) => '<button data-act="' + act + '" data-v="' + v + '" class="' + (String(v) === String(on) ? 'on' : '') + '" aria-pressed="' + (String(v) === String(on)) + '">' + l + '</button>').join('') + '</div>';
const FEEDN = { sim: 'Practice', etf: 'Live', replay: 'Replay', tv: 'Tradovate' };

function panels() {
  const sp = spec(), k = A.feed ? A.feed.kind : '', t = now(), L = A.B ? A.B.last : NaN, ch = L - A.chg0, ph = A.ph;
  paint('inst', ['MES', 'MNQ'].map(x => '<button data-act="inst" data-v="' + x + '" class="' + (x === S.inst ? 'on' : '') + '" title="' + E.SPEC[x].name + '">' + x + '</button>').join(''));
  paint('tpx', '<b>' + px(L) + '</b><span class="' + (ch >= 0 ? 'u' : 'd') + '">' + (isNum(ch) ? sg(ch, 2) + (ph ? '' : ' (' + sg(ch / A.chg0 * 100, 2) + '%)') : '<span class="dim">' + sp.name + '</span>') + '</span>');
  const fc = ['err', 'stale'].includes(A.st[0]) ? 'err' : A.st[0] === 'wait' || A.st[0] === 'shut' ? '' : k, fe = $('feed'); if (fe) { fe.className = 'feed ' + fc; paint('feed', '<i></i><span>' + esc(ph ? (A.st[0] === 'err' ? 'Problem' : FEEDN[k] || 'Source') : (FEEDN[k] || 'Source') + ': ' + A.st[1]) + '</span>'); fe.title = (FEEDN[k] || '') + ': ' + A.st[1]; }
  const G = A.gx, up = A.vw ? L >= A.vw.p : null; paint('chips', (G && G.flip ? '<span class="chip"><i>GEX</i><span class="' + (L > G.flip ? 'u' : 'd') + '">' + (L > G.flip ? 'above flip: damped' : 'under flip: moves run') + '</span></span>' : '') + (A.vw ? '<span class="chip"><i>VWAP</i><span class="' + (up ? 'u' : 'd') + '">' + (up ? 'above' : 'below') + ' by ' + Math.abs(L - A.vw.p).toFixed(2) + '</span></span>' : '') + (A.speed ? '<span class="chip"><i>Tape</i>' + (isNum(A.speed.med) && A.speed.now > A.speed.med * 1.8 ? '<span class="go">fast</span>' : isNum(A.speed.med) && A.speed.now < A.speed.med * 0.5 ? 'slow' : 'normal') + '</span>' : ''));
  const W = E.parseWins(S.wins), pm = E.ptMin(t), inW = W.some(q => pm >= q[0] && pm < q[1]), nx = nextNews(t, false); paint('clock', '<span style="color:#fff">' + T12(t, 1) + ' PT</span><br>' + (E.isRth(t) ? (inW ? '<span class="u">in your window</span>' : 'outside your window') : 'market hours 6:30 to 1:00') + (nx && nx.t - t < 36e5 && nx.t > t ? ' · <span class="go">news in ' + Math.ceil((nx.t - t) / 6e4) + 'm</span>' : ''));
  paint('nav', [['desk', 'Desk'], ['journal', 'Journal'], ['set', 'Settings'], ['guide', 'Guide']].map(([v, l]) => '<button data-act="page" data-v="' + v + '" class="' + (S.page === v ? 'on' : '') + '">' + l + '</button>').join('') + (TV ? '<button data-act="dock" data-v="d23" title="Leave room for Tradovate\'s order ticket">⅔</button><button data-act="dock" data-v="full">Full</button><button data-act="dock" data-v="hide" title="Hide">✕</button>' : ''));
  if (ph) paint('mnav', [['chart', 'Chart'], ['trade', 'Trade'], ['flow', 'Flow'], ['more', 'More']].map(([v, l]) => { const on = S.page === 'desk' ? S.mtab === v : v === 'more'; return '<button data-act="mtab" data-v="' + v + '" class="' + (on ? 'on' : '') + '">' + l + '</button>'; }).join(''));
  if (S.page !== 'desk') { pageHtml(); return; }
  if ($('bar')) { const rl = S.mode === 'roll', tf = rl ? seg('span', SPANS, S.span, 's b') + seg('heat', [['vol', 'Traded'], ['size', 'Waiting']], S.heat, 's b') : seg('tf', TFS, S.tf, 's b'), md = seg('mode', [['big', 'Bubbles'], ['roll', 'Bookmap style'], ['bar', 'Per bar'], ['foot', 'Footprint'], ['cdl', 'Candles'], ['bub', 'Bubbles only']], S.mode, 's b'), sim = k === 'sim' || k === 'replay', nOn = Object.values(S.ov).filter(Boolean).length; paint('bar', (sim ? '<button class="btn" data-act="pause" aria-label="' + (A.feed.pause() ? 'Play' : 'Pause') + '">' + (A.feed.pause() ? '▶' : '❚❚') + '</button>' + seg('speed', [[1, '1×'], [3, '3×'], [10, '10×']], A.feed.speed(), 's b') : '') + (ph ? md + tf : tf + md) + '<button class="btn" data-act="pop" data-p="lv">Levels ▾</button><button class="btn" data-act="pop" data-p="vp">Volume profile ▾</button><button class="btn" data-act="pop" data-p="view">On chart (' + nOn + ') ▾</button><button class="btn" data-act="pop" data-p="bub">Bubble size ▾</button>'); }
  const rst = $('rst'); if (rst) rst.style.display = (S.mode === 'roll' ? V.te != null : V.pan > 40) || !V.auto ? '' : 'none';
  if ($('mtf')) { const m = A.ma || {}, one = (x, l) => (x ? l + ' <b style="color:' + (x.side > 0 ? C.m5u : C.m25d) + '">' + (x.side > 0 ? '▲' : '▼') + '</b>' : l + ' –'); paint('mtf', A.ready && S.ov.ma ? '5/25&nbsp; ' + one(m.m1, '1m') + '&nbsp; ' + one(m.m5, '5m') + '&nbsp; ' + one(m.m15, '15m') : ''); }
  if ($('score')) paint('score', scoreHtml()); ticket(); if ($('lower')) paint('lower', lowerHtml()); if ($('dayc')) paint('dayc', dayHtml());
  if (ph && $('mstrip')) { const s = A.sc, o = openPnl(), D = dayState(), dis = D.lock ? ' disabled' : ''; paint('mstrip', o ? '<button class="btn" data-act="be">Stop to entry</button><div class="mid"><b class="' + (o.usd >= 0 ? 'u' : 'd') + '">' + usd(o.usd) + '</b><br>' + tks(o.ticks) + '</div><button class="btn pri" data-act="flat">Flatten</button>' : '<button class="buy" data-act="mkt" data-v="1"' + dis + '>Buy</button><button class="mid" data-act="mtab" data-v="trade">' + (D.lock ? 'Done for the day' : s ? 'Long <b class="u">' + s.long.total + '</b> · Short <b class="d">' + s.short.total + '</b><br><span class="dim">practice · stop ' + stopT() + ' ticks</span>' : 'Practice') + '</button><button class="sell" data-act="mkt" data-v="-1"' + dis + '>Sell</button>'); }
}

/* ---------------- cards ---------------- */
const sideOf = () => (S.side === 'long' || S.side === 'short' ? S.side : A.sc && A.sc.short.total > A.sc.long.total ? 'short' : 'long');
function scoreHtml() {
  const s = A.sc; if (!s) return '<h3>Setup score</h3><div class="dim">Reads once there\'s price.</div>'; const w = sideOf(), x = s[w];
  const bx = (k, l) => { const q = s[k]; return '<button data-act="side" data-v="' + k + '" class="' + (w === k ? 'on' : '') + '"><div class="n"><span class="' + (k === 'long' ? 'u' : 'd') + '" style="font-weight:700">' + l + '</span><b>' + q.total + '<span class="fa" style="font-size:12px">/10</span></b></div><div class="ten ' + (k === 'long' ? 'l' : 's') + '">' + Array.from({ length: 10 }, (_, i) => '<i class="' + (i < q.total ? 'f' : '') + '"></i>').join('') + '</div><div class="n" style="margin-top:4px"><em class="' + (q.grade === 'A' ? 'u' : q.grade === 'B' ? 'go' : 'fa') + '">' + (q.grade === 'Wait' ? 'Wait' : q.grade + ' setup') + '</em><span class="fa" style="font-size:11px">' + (q.kind === 'fade' ? 'turn at a level' : 'break of a level') + '</span></div></button>'; };
  return '<h3>Setup score <span>8 up is an A, 6 a B</span></h3><div class="sc">' + bx('long', 'LONG') + bx('short', 'SHORT') + '</div><div style="margin-top:8px">' + x.rows.map(r => '<div class="rw"><b>' + r.k + '</b><b class="' + (r.got === r.of ? 'u' : r.got ? 'go' : 'fa') + '">' + r.got + '/' + r.of + '</b><span>' + esc(r.why) + '</span></div>').join('') + '</div>'
    + '<div class="plan"><div>Stop<b>' + px(x.stop) + '</b>' + x.stopT + ' ticks</div><div>Target<b>' + px(x.target) + '</b>' + esc(x.tgtName) + '</div><div>Pays<b>' + x.rr.toFixed(1) + ' to 1</b>' + x.tgtT + ' ticks</div><div>Risk<b>' + usd(x.risk, 0) + '</b>with fees</div></div>' + (x.veto.length ? '<div class="veto">Held to 5 at most: ' + esc(x.veto.join('; ')) + '.</div>' : '') + '<button class="btn" data-act="load" style="width:100%;margin-top:8px">Put this stop and target in the ticket</button>';
}
function ticket() {
  const el = $('ticket'); if (!el) return; const o = A.P && A.P.pos, od = A.P && A.P.ord, D = dayState(), sp = spec(), key = [S.inst, !!o, !!od, D.lock, stopT(), tgtT(), A.qty || 1, A.ot || 'market', S.maxQty].join('|');
  if (o) { const u = openPnl() || { usd: 0, ticks: 0 }; el.__k = ''; paint('ticket', '<h3>Practice trade <span>no real order</span></h3><div class="pos"><div style="display:flex;justify-content:space-between;align-items:baseline"><b class="' + (o.dir > 0 ? 'u' : 'd') + '">' + (o.dir > 0 ? 'LONG ' : 'SHORT ') + o.qty + ' ' + S.inst + '</b><span class="dim">in at ' + px(o.px) + '</span></div><div class="big ' + (u.usd >= 0 ? 'u' : 'd') + '">' + usd(u.usd) + '</div><div class="dim">' + tks(u.ticks) + ', after fees · best ' + sg(o.mfe) + ', worst ' + sg(o.mae) + '</div><div class="dim">Stop ' + (o.stop != null ? px(o.stop) : 'none') + ' · target ' + (o.tgt != null ? px(o.tgt) : 'none') + '. Drag either on the chart.</div><div class="r3"><button class="btn" data-act="be">Stop to entry</button><button class="btn" data-act="trail">Tighten stop</button><button class="btn pri" data-act="flat">Flatten</button></div></div>'); return; }
  if (od) { el.__k = ''; paint('ticket', '<h3>Practice order <span>waiting</span></h3><div class="pos"><b class="' + (od.dir > 0 ? 'u' : 'd') + '">' + (od.dir > 0 ? 'Buy ' : 'Sell ') + od.qty + ' ' + S.inst + ' ' + od.type + ' at ' + px(od.px) + '</b><div class="dim">Drag it on the chart to move it.</div><button class="btn" data-act="cxl" style="margin-top:8px;width:100%">Cancel it</button></div>'); return; }
  if (el.__k === key && el.contains(document.activeElement) || el.__k === key) return; el.__k = key; const ty = A.ot || 'market', q = clamp(A.qty || 1, 1, S.maxQty), r = stopT() * sp.tv * q + 2 * S.fee * q, w = tgtT() * sp.tv * q - 2 * S.fee * q; el.__h = null;
  paint('ticket', '<h3>Practice ticket <span>no real order</span></h3>' + (D.lock ? '<div class="veto" style="margin:0 0 8px">Done for the day: ' + esc(D.why) + '.</div>' : '') + '<div class="bs"><button class="buy" data-act="mkt" data-v="1"' + (D.lock ? ' disabled' : '') + '>Buy</button><button class="sell" data-act="mkt" data-v="-1"' + (D.lock ? ' disabled' : '') + '>Sell</button></div><div class="f3"><label>Order<select data-set="ot"><option value="market"' + (ty === 'market' ? ' selected' : '') + '>Market</option><option value="limit"' + (ty === 'limit' ? ' selected' : '') + '>Limit</option><option value="stop"' + (ty === 'stop' ? ' selected' : '') + '>Stop entry</option></select></label><label>' + (ty === 'market' ? 'Contracts' : 'Price') + (ty === 'market' ? '<input type="number" inputmode="numeric" data-set="qty" min="1" max="' + S.maxQty + '" value="' + q + '">' : '<input type="number" inputmode="decimal" step="' + sp.tick + '" data-id="opx" value="' + (isNum(A.B.last) ? A.B.last : '') + '">') + '</label><label>Risk to pay<b style="padding:6px 0;font-size:13px;color:var(--txt)"><span class="d">' + usd(r, 0) + '</span> / <span class="u">' + usd(w, 0) + '</span></b></label></div><div class="f3" style="margin:0"><label>Stop, ticks<input type="number" inputmode="numeric" data-set="stopT" min="1" value="' + stopT() + '"></label><label>Target, ticks<input type="number" inputmode="numeric" data-set="tgtT" min="0" value="' + tgtT() + '"></label><label>One tick<b style="padding:6px 0;font-size:13px;color:var(--txt)">' + usd(sp.tv * q) + '</b></label></div>');
}
function dayHtml() { const D = dayState(), left = Math.max(0, S.dayLoss + Math.min(0, D.net)); return '<h3>Today\'s practice <span>' + (A.feed ? FEEDN[A.feed.kind] : '') + '</span></h3><div class="kv" style="margin:0"><div>After fees<b class="' + (D.net > 0 ? 'u' : D.net < 0 ? 'd' : '') + '">' + usd(D.net) + '</b></div><div>Trades<b>' + D.T.length + '</b></div><div>Losses<b class="' + (D.ls >= S.maxLoss ? 'd' : '') + '">' + D.ls + ' of ' + S.maxLoss + '</b></div></div><div class="dim" style="margin-top:7px;font-size:12px">' + (D.lock ? 'Trading is locked until ' + (live() ? 'tomorrow' : 'the next practice day') + '.' : usd(left, 0) + ' of loss left before it locks. Tradovate asks $' + spec().day + ' day margin for one ' + S.inst + '; the stop is the real risk.') + '</div>'; }
const LTABS = [['flow', 'Flow'], ['gex', 'GEX'], ['levels', 'Levels'], ['news', 'News']];
function lowerHtml() {
  const tb = '<div class="tabs">' + LTABS.map(([v, l]) => '<button data-act="tab" data-v="' + v + '" class="' + (S.tab === v ? 'on' : '') + '">' + l + '</button>').join('') + '</div>'; if (!A.ready) return tb + '<div class="dim">Waiting for price.</div>';
  return tb + (S.tab === 'gex' ? gexHtml() : S.tab === 'levels' ? levelsHtml() : S.tab === 'news' ? newsHtml() : flowHtml());
}
function flowHtml() {
  const t = now(), sum = (ms) => { let b = 0, s = 0; for (let i = A.Fl.length - 1; i >= 0 && A.Fl[i][0] > t - ms; i--) if (A.Fl[i][2] > 0) b += A.Fl[i][1]; else s += A.Fl[i][1]; return [b, s]; }, m1 = sum(6e4), m5 = sum(3e5), cv = A.ovl ? A.ovl.cv[A.ovl.cv.length - 1] : NaN, dl = (x) => { const d = x[0] - x[1]; return '<b class="' + (d >= 0 ? 'u' : 'd') + '">' + (d < 0 ? '−' : '+') + qf(Math.abs(d)) + '</b>'; }, tot = m1[0] + m1[1], pc = tot ? Math.round(m1[0] / tot * 100) : 50, thr = E.bigThr(A.G);
  const L = []; for (let i = A.G.list.length - 1; i >= 0 && L.length < 14; i--) { const b = A.G.list[i]; if (b.s >= thr || b.abs) L.push(b); }
  return '<div class="kv"><div>Delta, 1 min' + dl(m1) + '</div><div>Delta, 5 min' + dl(m5) + '</div><div>Session<b class="' + (cv >= 0 ? 'u' : 'd') + '">' + (isNum(cv) ? (cv < 0 ? '−' : '+') + qf(Math.abs(cv)) : '—') + '</b></div></div><div class="pr" title="Last minute"><i style="width:' + clamp(pc, 14, 86) + '%">Buyers ' + pc + '%</i><s>' + (100 - pc) + '% Sellers</s></div><div class="dim" style="font-size:11.5px;margin:6px 0 4px">Tape: ' + (A.speed ? qf(A.speed.now) + unit() + ' a second' + (isNum(A.speed.med) && A.speed.med > 0 ? ', ' + (A.speed.now / A.speed.med).toFixed(1) + '× usual' : '') : '—') + ' · a bubble is ' + (thr < Infinity ? qf(thr) + unit() + ' or more' : 'not set yet') + '</div><table><tr><th>Time</th><th>Side</th><th>Size</th><th>Price</th></tr>' + L.map(b => '<tr class="' + (b.abs ? 'ab' : '') + '"><td>' + T12(b.t, 1) + '</td><td class="' + (b.side > 0 ? 'u' : 'd') + '">' + (b.side > 0 ? 'Buy' : 'Sell') + (b.abs ? ', absorbed' : '') + '</td><td>' + qf(b.ev ? b.ev.vol : b.s) + '</td><td>' + px(E.roundTick(b.p, spec().tick)) + '</td></tr>').join('') + '</table>';
}
function levelsHtml() {
  const L = (A.lv || []).slice().sort((a, b) => b.p - a.p), last = A.B.last, tk = spec().tick; let done = false, h = ''; const nowr = () => { done = true; return '<tr class="nowp"><td>Price now</td><td>' + px(last) + '</td><td></td><td></td></tr>'; };
  L.forEach(l => { if (!done && l.p < last) h += nowr(); const d = l.p - last; h += '<tr><td><span style="color:' + (LVC[l.col] || C.dim) + '">●</span> ' + esc(l.name) + '</td><td>' + px(l.p) + '</td><td class="' + (d >= 0 ? 'u' : 'd') + '">' + sg(d, 2) + '</td><td class="fa">' + sg(Math.round(d / tk)) + '</td></tr>'; }); if (!done) h += nowr();
  return '<table><tr><th>Level</th><th>Price</th><th>Points</th><th>Ticks</th></tr>' + h + '</table>';
}
const bn = (x) => { const a = Math.abs(x), s = x < 0 ? '−$' : '$'; return a >= 1e9 ? s + (a / 1e9).toFixed(1) + 'B' : s + Math.round(a / 1e6) + 'M'; };
function gexHtml() {
  const G = A.gx, ctl = '<div style="display:flex;gap:6px;margin-bottom:8px;flex-wrap:wrap">' + seg('gexn', [[1, 'Nearest day'], [5, 'Next 5']], S.gexN, 's b') + seg('gexby', [['oi', 'Open interest'], ['vol', 'Today\'s volume']], S.gexBy, 's b') + '</div>';
  if (!G) return ctl + '<div class="dim">' + (GX.err ? esc(GX.err) + '.' : token() ? 'Reading ' + spec().etf + ' options…' : 'Gamma reads ' + spec().etf + ' options from Tradier. Add your token in Settings.') + '</div>';
  const last = A.B.last, up = G.flip ? last > G.flip : G.net > 0, rows = G.strikes.filter(s => Math.abs(s.p - last) < last * 0.022), step = Math.max(1, Math.ceil(rows.length / 31)), bin = []; rows.forEach((s, i) => { const k = Math.floor(i / step); const b = bin[k] || (bin[k] = { p: 0, n: 0, c: 0, pt: 0, K: s.K }); b.p += s.p; b.n++; b.c += s.c; b.pt += s.pt; }); const mx = Math.max(1, ...bin.map(b => Math.max(b.c, b.pt))), rh = 11, Hh = bin.length * rh + 4, w = 320, mid = 172, hw = 142; let mark = -1; bin.reverse(); bin.forEach((b, i) => { if (mark < 0 && b.p / b.n < last) mark = i; }); if (mark < 0) mark = bin.length;
  const svg = '<svg viewBox="0 0 ' + w + ' ' + Hh + '" width="100%" role="img" aria-label="Gamma by strike" style="display:block">' + bin.map((b, i) => { const y = i * rh + 2, p = b.p / b.n, cw = G.cw && Math.abs(p - G.cw) < 0.6 * G.f * step, pw = G.pw && Math.abs(p - G.pw) < 0.6 * G.f * step; return '<text x="2" y="' + (y + 8.6) + '" font-size="9.5" fill="' + (cw ? LVC.cw : pw ? LVC.pw : '#7f97c6') + '">' + Math.round(p).toLocaleString('en-US') + '</text><rect x="' + (mid - b.pt / mx * hw * 0.85).toFixed(1) + '" y="' + y + '" width="' + (b.pt / mx * hw * 0.85).toFixed(1) + '" height="8.4" rx="1.5" fill="#ff5ca8" opacity="' + (pw ? 1 : 0.62) + '"/><rect x="' + (mid + 1) + '" y="' + y + '" width="' + (b.c / mx * hw).toFixed(1) + '" height="8.4" rx="1.5" fill="#22e08a" opacity="' + (cw ? 1 : 0.62) + '"/>'; }).join('') + '<line x1="42" x2="' + w + '" y1="' + (mark * rh + 1) + '" y2="' + (mark * rh + 1) + '" stroke="#5ec8ff" stroke-width="1.6"/></svg>';
  const dd = (p) => (p ? '<b>' + px(p) + '</b>' + sg(p - last, 1) + ' pts' : '<b>—</b>');
  return ctl + '<div class="kv"><div><span style="color:' + LVC.cw + '">Call wall</span>' + dd(G.cw) + '</div><div><span style="color:' + LVC.fl + '">Gamma flip</span>' + dd(G.flip) + '</div><div><span style="color:' + LVC.pw + '">Put wall</span>' + dd(G.pw) + '</div></div><div style="font-size:12.5px;margin-bottom:8px"><b class="' + (up ? 'u' : 'd') + '">' + (up ? 'Above the flip' : 'Under the flip') + '</b> <span class="dim">' + (up ? 'dealers lean against moves, so turns at levels tend to suit better than breaks.' : 'dealers trade with moves, so they can run; breaks tend to suit better than turns.') + ' Net ' + bn(G.net) + ' per 1%.</span></div>' + svg + '<div style="display:flex;justify-content:space-between;font-size:11px;margin-top:4px"><span class="d">◂ puts</span><span class="bl">price now ―</span><span class="u">calls ▸</span></div><div class="fa" style="font-size:11.5px;margin-top:6px">' + (G.sim ? 'Made up for practice, around the made-up price.' : G.etf + ' options, ' + G.exps.length + ' expiration' + (G.exps.length > 1 ? 's' : '') + ', scaled × ' + G.f.toFixed(2) + ', read at ' + T12(G.at) + '.' + (G.rough ? ' Rough: ' + G.etf + ' is shut, so the scale is a guess until it opens.' : '')) + '</div>';
}
function newsHtml() {
  if (A.feed && A.feed.kind === 'sim') return '<div class="dim">No news in a practice day. With live prices, this week\'s U.S. releases show here, and the score\'s clock point goes away within 5 minutes of a big one.</div>';
  const t = now(), L = NEWS.filter(x => x.t > t - 36e5).slice(0, 12); if (!L.length) return '<div class="dim">' + (newsErr || 'Nothing left on the U.S. calendar this week.') + '</div>'; let pd = ''; return '<table>' + L.map(x => { const d = E.dayStr(E.etDay(x.t)), h = d !== pd ? '<tr><th colspan="3">' + new Date(x.t).toLocaleDateString('en-US', { weekday: 'long', month: 'short', day: 'numeric', timeZone: 'America/Los_Angeles' }) + '</th></tr>' : ''; pd = d; return h + '<tr><td>' + E.hmA(E.ptMin(x.t)) + '</td><td style="text-align:left"><span style="color:' + (x.hi ? '#ff5ca8' : '#ffb74d') + '">●</span> ' + esc(x.title) + '</td><td class="fa">' + esc(x.f) + '</td></tr>'; }).join('') + '</table>';
}

/* ---------------- pages ---------------- */
let pgKey = ''; function pageHtml(force) {
  const el = $('page'); if (!el) return; const key = S.page + '|' + TR.length + '|' + (S.jsrc || 'all') + '|' + (A.st[1] || '') + (GX.err || ''); if (!force && (pgKey === key || (S.page === 'set' && el.contains(document.activeElement)))) return; if (!force && S.page === 'guide' && el.__h) return; pgKey = key; el.__h = null;
  paint('page', S.page === 'journal' ? journalHtml() : S.page === 'set' ? setHtml() : S.page === 'more' ? moreHtml() : guideHtml());
}
function moreHtml() { return '<div class="card"><button class="btn" style="width:100%;padding:13px;margin-bottom:8px" data-act="page" data-v="journal">Journal</button><button class="btn" style="width:100%;padding:13px;margin-bottom:8px" data-act="page" data-v="set">Settings</button><button class="btn" style="width:100%;padding:13px" data-act="page" data-v="guide">Guide</button></div><div class="card"><h3>Next on the calendar</h3>' + newsHtml() + '</div>'; }
function journalHtml() {
  const src = S.jsrc || 'all', T = TR.filter(x => src === 'all' || x.src === src), s = E.stats(T), tile = (l, v, c) => '<div>' + l + '<b class="' + (c || '') + '">' + v + '</b></div>'; const head = '<div style="display:flex;justify-content:space-between;align-items:center;gap:10px;flex-wrap:wrap"><span class="dim">Show</span>' + seg('jsrc', [['all', 'All'], ['sim', 'Practice'], ['replay', 'Replay'], ['etf', 'Live'], ['tv', 'Tradovate']], src, 's b') + '</div>';
  if (!T.length) return head + '<div class="card"><p>Every practice trade lands here by itself: the score it was taken at, ticks, dollars after fees, and how it ended. Nothing yet.</p></div>';
  const grp = (nm, f) => { const m = new Map(); T.forEach(x => { const k = f(x); if (k == null) return; (m.get(k) || m.set(k, []).get(k)).push(x); }); return '<div class="card" style="flex:1 1 230px"><h3>' + nm + '</h3><table><tr><th></th><th>Trades</th><th>Won</th><th>Each</th><th>Total</th></tr>' + Array.from(m.keys()).sort().map(k => { const q = E.stats(m.get(k)); return '<tr><td>' + k.replace(/^\d_/, '') + '</td><td>' + q.n + '</td><td>' + Math.round(q.rate * 100) + '%</td><td class="' + (q.exp >= 0 ? 'u' : 'd') + '">' + usd(q.exp) + '</td><td class="' + (q.net >= 0 ? 'u' : 'd') + '">' + usd(q.net) + '</td></tr>'; }).join('') + '</table></div>'; };
  const c = [0].concat(s.curve), a = Math.min(...c), z = Math.max(...c, a + 1), W = 900, Hh = 150, pt = c.map((v, i) => (i / Math.max(1, c.length - 1) * W).toFixed(1) + ',' + (Hh - 8 - (v - a) / (z - a) * (Hh - 16)).toFixed(1)).join(' '), col = s.net >= 0 ? '#19e3c8' : '#ff5ca8';
  return head + '<div class="kv" style="grid-template-columns:repeat(auto-fit,minmax(112px,1fr))">' + tile('After fees', usd(s.net), s.net >= 0 ? 'u' : 'd') + tile('Trades', s.n) + tile('Won', Math.round(s.rate * 100) + '%') + tile('Average trade', usd(s.exp), s.exp >= 0 ? 'u' : 'd') + tile('Average R', isNum(s.avgR) ? s.avgR.toFixed(2) : '—') + tile('Won $ per lost $', isNum(s.pf) ? s.pf.toFixed(2) : '—') + tile('Worst drop', usd(-s.dd)) + tile('Fees', usd(s.fees)) + '</div>'
    + (s.n < 30 ? '<p class="dim">' + s.n + ' trade' + (s.n > 1 ? 's' : '') + ' is too few to judge by. Give it 30 at least, 100 to believe it.</p>' : '') + '<div class="card"><h3>Running total</h3><svg viewBox="0 0 ' + W + ' ' + Hh + '" width="100%" preserveAspectRatio="none" height="150" role="img" aria-label="Running total"><line x1="0" x2="' + W + '" y1="' + (Hh - 8 - (0 - a) / (z - a) * (Hh - 16)).toFixed(1) + '" y2="' + (Hh - 8 - (0 - a) / (z - a) * (Hh - 16)).toFixed(1) + '" stroke="#1b3878" stroke-dasharray="4 5"/><polyline points="' + pt + '" fill="none" stroke="' + col + '" stroke-width="2.4" vector-effect="non-scaling-stroke" style="filter:drop-shadow(0 0 5px ' + col + ')"/></svg></div>'
    + '<div style="display:flex;gap:12px;flex-wrap:wrap">' + grp('By score', x => (x.meta && x.meta.score != null ? (x.meta.score >= 8 ? '1_8 to 10' : x.meta.score >= 6 ? '2_6 to 7' : '3_under 6') : null)) + grp('By side', x => (x.dir > 0 ? 'Long' : 'Short')) + grp('By time', x => (x.pt < 510 ? '1_before 8:30' : x.pt < 600 ? '2_8:30 to 10' : x.pt < 660 ? '3_10 to 11' : '4_after 11')) + grp('By how it ended', x => ({ stop: 'Stop', target: 'Target' }[x.how] || 'By hand')) + '</div>'
    + '<div class="card" style="overflow-x:auto"><h3>Trades <span style="display:flex;gap:8px"><button class="btn" data-act="csv">Save as a spreadsheet file</button><button class="btn" data-act="jclr">Clear</button></span></h3><table><tr><th>When</th><th>Trade</th><th>Score</th><th>In</th><th>Out</th><th>Ticks</th><th>After fees</th><th>R</th><th>Ended</th></tr>' + T.slice(-150).reverse().map(x => '<tr title="' + esc((x.meta && x.meta.why) || '') + '"><td style="white-space:nowrap">' + x.day.slice(5) + ' ' + E.hm(x.pt) + '</td><td class="' + (x.dir > 0 ? 'u' : 'd') + '">' + (x.dir > 0 ? 'Long ' : 'Short ') + x.qty + ' ' + x.sym + '</td><td>' + (x.meta && x.meta.score != null ? x.meta.score : '—') + '</td><td>' + px(x.in) + '</td><td>' + px(x.out) + '</td><td>' + sg(x.ticks) + '</td><td class="' + (x.net > 0 ? 'u' : 'd') + '">' + usd(x.net) + '</td><td>' + (x.r != null ? x.r.toFixed(1) : '—') + '</td><td class="dim">' + esc(x.how) + '</td></tr>').join('') + '</table></div>';
}
function setHtml() {
  const num = (k, l, a) => '<label>' + l + '<input type="number" inputmode="decimal" data-set="' + k + '" value="' + S[k] + '" ' + (a || '') + '></label>', chk = (k, l) => '<label>' + l + '<input type="checkbox" data-set="' + k + '"' + (S[k] ? ' checked' : '') + '></label>', sel = (k, l, o) => '<label>' + l + '<select data-set="' + k + '">' + o.map(([v, n]) => '<option value="' + v + '"' + (String(S[k]) === String(v) ? ' selected' : '') + '>' + n + '</option>').join('') + '</select></label>', txt = (k, l, p) => '<label>' + l + '<input type="text" data-set="' + k + '" value="' + esc(S[k]) + '" placeholder="' + (p || '') + '"></label>'; const own = store.get('hc_mic_tradier_key', ''), shr = store.get('hc_coil_tradier_key', '');
  return '<div class="card"><h3>Your limits</h3><div class="set">' + num('maxRisk', 'Most to risk on a trade, $') + num('dayLoss', 'Stop for the day when down, $') + num('maxLoss', 'Stop for the day after losses') + num('maxQty', 'Most contracts at once') + num('fee', 'Fees each way, a contract, $', 'step="0.01"') + txt('wins', 'Trade windows, PT', '6:35-9:30, 11:00-12:45') + txt('flat', 'Be flat by, PT', '12:55') + '</div></div>'
    + '<div class="card"><h3>Look</h3><div class="set">' + sel('cand', 'Candles', Object.keys(CAND).map(k => [k, CAND[k][0]])) + sel('bub', 'Bubbles', Object.keys(BUB).map(k => [k, BUB[k][0]])) + sel('vwA', 'VWAP starts at', [['rth', 'the 6:30 open'], ['day', 'the evening open']]) + '</div></div>'
    + '<div class="card"><h3>Alerts</h3><div class="set">' + chk('sound', 'Sound') + num('volume', 'Volume, 0 to 1', 'step="0.1" min="0" max="1"') + chk('alAbs', 'Absorption') + chk('alScore', 'A score of 8 or more') + chk('alLv', 'Price reaches a main level') + chk('alBig', 'Very big trades') + sel('absSens', 'Absorption shows', [[0.9, 'more often'], [0.95, 'normally'], [0.98, 'only the biggest']]) + '</div></div>'
    + '<div class="card"><h3>Prices</h3><div class="set"><label>Tradier token<input type="password" autocomplete="off" data-set="token" placeholder="' + (own ? 'saved, ends ' + esc(String(own).slice(-4)) : shr ? 'using 525\'s' : 'paste it here') + '"></label>' + sel('start', 'A practice day starts at', [['late', '8:30 AM'], ['open', '6:30 AM, the open']]) + (TV ? sel('flow', 'Draw the tape of', [['own', 'the micro (MES, MNQ)'], ['big', 'the full size (ES, NQ)']]) + txt('contract', 'Contract, if not the front one', E.SPEC[S.inst].sym + E.frontMonth(Date.now())) : '') + '</div><p style="margin-top:9px" class="dim">' + (shr && !own ? '525 already saved a Tradier token on this device, and this page is on the same site, so it uses that one.' : 'The token stays on this device. It\'s used for SPY and QQQ prices and for gamma.') + '</p></div>';
}
function guideHtml() {
  return '<div class="card"><h3>Where the prices come from</h3><ul><li><b>Practice</b>: made-up prices. What follows a big trade or an absorption is a coin flip there, so it teaches the screen, never an edge.</li><li><b>Live</b> and <b>Replay</b>: real trades in SPY (for MES) or QQQ (for MNQ) from your Tradier account, scaled up to the index. The fund and the future move together, but it isn\'t the futures tape, the sizes are shares, and futures can trade a few points away from the index.</li><li><b>Tradovate</b>: the real MES or MNQ tape. It only works on Tradovate\'s own web page, on a computer or a tablet with Tampermonkey: <a href="https://hyphen-c.github.io/coil/micros/525-micros.user.js" target="_blank" rel="noopener">install the script</a>, open Tradovate, open a chart, and press the 5·25 MICROS button in the corner.</li></ul></div>'
    + '<div class="card"><h3>Bubbles</h3><ul><li>A bubble is one big order: prints on the same side within a few hundredths of a second, added up. Bigger order, bigger bubble. Teal bought at the ask, pink sold at the bid.</li><li><b>Yellow</b> is absorption: 15 seconds of heavy, one-sided trading that didn\'t move price. The rim keeps the side that got swallowed. Selling absorbed leans up; buying absorbed leans down.</li><li><b>Per bar</b> puts one bubble on each candle instead: size is volume, color is who won the bar. <b>Footprint</b> shows sold × bought at every price.</li></ul></div>'
    + '<div class="card"><h3>Bookmap style</h3><ul><li>The rolling view, like your Bookmap HUD: now stays near the right edge and the past slides left. The white line is price, with the best bid under it and the best ask over it. Pick how much time is on the screen, or pinch or scroll to stretch it; drag right to look at the past, drag left past the edge to open empty room on the right, and <b>Latest</b> returns to now.</li><li><b>Traded</b> heat lights up the prices where contracts are changing hands and fades as trading moves on. Blue is a little, teal more, gold and white the most.</li><li><b>Waiting</b> heat is the last size seen at each price while it was the best bid or ask, fading as it gets old. It\'s a memory, not the live book: real Bookmap shows every order resting away from price, and that needs paid depth data.</li></ul></div>'
    + '<div class="card"><h3>GEX</h3><ul><li>The <b>call wall</b> and <b>put wall</b> are the strikes with the most dealer gamma: price often slows there. Over the <b>flip</b>, dealers trade against moves and damp them; under it, they trade with moves and those can run.</li><li>The bars down the left of the chart are gamma by strike. The GEX tab has calls and puts side by side, by open interest or by today\'s volume, for the nearest day or the next five.</li><li>It\'s an estimate. Real dealer books aren\'t public; this assumes they own the calls and are short the puts, like 525 does.</li></ul></div>'
    + '<div class="card"><h3>Levels and overnight</h3><ul><li><b>Levels</b> in the toolbar has a switch for each group: VAH and VAL, POC, the 15-minute opening range, the first hour, the previous day, overnight and thin volume. <b>Edit</b> beside one changes its color, line type, thickness and strength; <b>Label</b> shows or hides its name. The GEX walls and flip are there too.</li><li><b>On chart</b> has <b>Overnight bars</b>. Keep them on before the open to see what happened; turn them off once you\'re trading if they crowd the chart. VWAP, today\'s profile and cumulative delta start over at 6:30 either way.</li></ul></div>'
    + '<div class="card"><h3>Volume profile and lower panes</h3><ul><li><b>Volume profile</b> in the toolbar has <b>Today</b> and <b>Previous day</b>, each with its own switch, lines, side, width, strength and 525\'s styles. Today\'s builds from the 6:30 open (before that it\'s the overnight). The previous day\'s is finished and doesn\'t change.</li><li>The line on top of <b>Cumulative delta</b> and of <b>Delta</b> has a small grip. Drag it up or down and only that pane changes size; double-click it for the usual size.</li></ul></div>'
    + '<div class="card"><h3>The score</h3><ul><li><b>Regime, 2</b>: gamma, and whether the day is balanced or trending. <b>Location, 3</b>: how many levels meet where price is. <b>Trigger, 3</b>: absorption, big trades, the last 1-minute bar. <b>5/25, 1</b>. <b>Clock, 1</b>.</li><li>It scores two plays for each side, a <b>turn</b> at a level and a <b>break</b> of one, and shows the better one.</li><li>It\'s held to 5 when a main level stands in the way before the trade pays, or the stop it needs risks more than your limit.</li><li>It hasn\'t been tested. It\'s your own three checks, regime, location and trigger, written down so you answer them the same way each time. The journal sorts your trades by score, so you\'ll see whether a high one pays.</li></ul></div>'
    + '<div class="card"><h3>The practice account</h3><ul><li>Buy and Sell trade a practice account, never Tradovate. Market orders and stops pay the spread plus a tick, a limit fills only when price trades through it, and fees come off both ways.</li><li>It locks for the day after your number of losses or your dollar limit.</li><li>One MES tick is $1.25 and a point is $5. One MNQ tick is $0.50 and a point is $2. The day margin ($50 for MES, $100 for MNQ) is only what the broker holds; one MES moves like ' + '$' + (Math.round(5 * (A.B && A.B.last > 0 && S.inst === 'MES' ? A.B.last : 7000) / 1000)) + ',000 of the S&amp;P.</li></ul></div>'
    + '<div class="card"><h3>What isn\'t here</h3><ul><li>Orders resting away from price, the part of Bookmap\'s heat map this can\'t draw. That takes paid depth data.</li><li>Real orders. Place those in Tradovate; the ⅔ button keeps its ticket in view beside this.</li></ul></div><p class="fa">525 Micros ' + VERSION + '</p>';
}

/* ---------------- menus ---------------- */
let popEl = null; function closePop() { if (popEl) { popEl.remove(); popEl = null; } }
function openPop(kind, btn) {
  const was = popEl && popEl.__k === kind; closePop(); if (was) return; const it = (act, v, l, s, on, sw) => '<button class="it ' + (on ? 'on' : '') + (sw ? ' t' : '') + '" data-act="' + act + '" data-v="' + v + '" aria-pressed="' + !!on + '"><span>' + l + (s ? '<small>' + s + '</small>' : '') + '</span>' + (sw ? '<i class="sw"></i>' : '') + '</button>'; let h = ''; const sp = spec(), k = A.feed && A.feed.kind, tk = !!token(), need = tk ? '' : ' Needs your Tradier token (Settings).';
  if (kind === 'feed') h = (A.st[1] ? '<div class="dim" style="padding:2px 8px 7px;max-width:290px">' + esc(A.st[1]) + '</div>' : '') + it('feed', 'sim', 'Practice', 'A new made-up day. Works any time.', k === 'sim') + it('feed', 'etf', 'Live: ' + sp.etf, 'Real ' + sp.etf + ' trades scaled to the index, 1 AM to 5 PM PT.' + need, k === 'etf') + '<hr><div class="fa" style="padding:2px 8px">Replay a real day in ' + sp.etf + (tk ? '' : ' (needs the token)') + '</div>' + '<label class="it" style="cursor:default"><span>Start at</span><select data-set="repMin">' + [[390, '6:30, the open'], [450, '7:30'], [510, '8:30'], [570, '9:30'], [660, '11:00']].map(([v, l]) => '<option value="' + v + '"' + (S.repMin === v ? ' selected' : '') + '>' + l + '</option>').join('') + '</select></label>' + lastDays().map(d => it('replay', d, new Date(d + 'T12:00:00Z').toLocaleDateString('en-US', { weekday: 'long', month: 'short', day: 'numeric', timeZone: 'UTC' }), '', k === 'replay' && A.repDay === d)).join('') + '<hr>' + (TV ? it('feed', 'tv', 'Tradovate: the futures tape', 'Real ' + sp.sym + ' trades from this page.', k === 'tv') : '<div class="fa" style="padding:2px 8px 4px;max-width:290px">The real ' + sp.sym + ' tape runs on Tradovate\'s own page. The Guide has the steps.</div>');
  if (kind === 'view') h = [['gexb', 'Gamma by strike, at the left'], ['vwap', 'VWAP'], ['vwb', 'VWAP bands'], ['ma', '5 and 25 averages'], ['abs', 'Absorption in yellow'], ['cvd', 'Cumulative delta'], ['dlt', 'Delta each bar'], ['eth', 'Overnight bars', 'Off: only 6:30 AM to 1:00 PM PT'], ['sess', 'Shade overnight']].map(([v, l, s]) => it('ov', v, l, s, S.ov[v], 1)).join('');
  if (kind === 'bub') h = '<div class="fa" style="padding:2px 8px">Which trades get a bubble</div>' + [[7, 'More', 'about 7 a minute'], [3, 'Normal', 'about 3 a minute'], [1, 'Fewer', 'about 1 a minute'], [0.3, 'Only the largest', 'one every 3 minutes or so']].map(([v, l, s]) => it('bq', v, l, s, !S.bubMan && S.bubRate === v)).join('') + '<label class="it" style="cursor:default"><span>Or a set size, and up</span><input type="number" inputmode="numeric" data-set="bubMan" style="width:86px" value="' + (S.bubMan || '') + '" placeholder="auto"></label><hr><div class="fa" style="padding:2px 8px 5px">How large they\'re drawn</div><div style="padding:0 8px 4px">' + seg('bsz', [[0.6, 'Small'], [1, 'Medium'], [1.6, 'Large']], S.bubSize, 's b') + '</div>';
  if (kind === 'vp') h = vpMenu(); if (kind === 'lv') h = lvMenu();
  popEl = document.createElement('div'); popEl.className = 'pop' + (S.half ? ' hf' : ''); popEl.__k = kind; popEl.innerHTML = '<div class="ptop"><b>' + { feed: 'Where prices come from', view: 'On Chart', bub: 'Bubble Size', vp: 'Volume Profile', lv: 'Levels' }[kind] + '</b>' + (A.ph ? '<button class="btn half" data-act="half" aria-pressed="' + !!S.half + '">' + (S.half ? 'Full menu' : 'See chart') + '</button>' : '') + '<button class="px" data-act="pclose" aria-label="Close this menu">✕</button></div>' + h; popEl.setAttribute('role', 'dialog'); ROOT.appendChild(popEl); const r = btn.getBoundingClientRect(), R = ROOT.getBoundingClientRect(); popEl.style.left = clamp(r.left - R.left, 8, Math.max(8, R.width - popEl.offsetWidth - 8)) + 'px'; popEl.style.top = Math.min(r.bottom - R.top + 5, Math.max(8, R.height - popEl.offsetHeight - 8)) + 'px';
}
function repop(k) { const b = ROOT.querySelector('[data-p="' + k + '"]'); if (popEl && b) { const s = popEl.scrollTop; closePop(); openPop(k, b); popEl.scrollTop = s; } }

function onClick(e) {
  const b = e.target.closest('[data-act]'); if (popEl && !popEl.contains(e.target) && !(b && b.dataset.act === 'pop')) closePop(); if (!b || b.disabled) return; const a = b.dataset.act, v = b.dataset.v;
  if (a === 'pclose') closePop(); else if (a === 'half') { S.half = S.half ? 0 : 1; save(); repop(popEl.__k); } else if (a === 'out') { S.page = 'desk'; S.mtab = 'chart'; frame(); } else if (a === 'pop') openPop(b.dataset.p, b); else if (a === 'inst') { if (v !== S.inst) { S.inst = v; A.gexRaw = null; const k = A.feed ? A.feed.kind : 'sim'; startFeed(k); } }
  else if (a === 'tf') { S.tf = +v; save(); rebuild(); V.pan = 0; V.auto = true; ui(true); V.dirty = true; } else if (a === 'mode') { const was = S.mode; S.mode = v; save(); if ([v, was].some(m => m === 'foot' || m === 'roll')) home(); V.dirty = true; ui(true); }
  else if (a === 'home') home(); else if (a === 'span') { spanTo(+v); ui(true); } else if (a === 'heat') { S.heat = v; HM.key = ''; save(); V.dirty = true; ui(true); } else if (a === 'page') { S.page = v; frame(); } else if (a === 'mtab') { if (v === 'more') S.page = 'more'; else { S.page = 'desk'; S.mtab = v; } frame(); } else if (a === 'dock') setDock(v);
  else if (a === 'tab') { S.tab = v; save(); ui(true); } else if (a === 'side') { S.side = S.side === v ? 'auto' : v; ui(true); } else if (a === 'gexn') { S.gexN = +v; save(); if (A.gexRaw && !A.gexRaw.sim && S.gexN > A.gexRaw.exps.length) readG(true); calcG(); ui(true); V.dirty = true; } else if (a === 'gexby') { S.gexBy = v; save(); calcG(); ui(true); V.dirty = true; } else if (a === 'jsrc') { S.jsrc = v; pageHtml(true); }
  else if (a === 'ov') { S.ov[v] = S.ov[v] ? 0 : 1; save(); if (v === 'eth') { rebuild(); V.pan = 0; } repop('view'); V.dirty = true; ui(true); } else if (a === 'lab') { S.ls[v] = Object.assign({}, S.ls[v], { lab: !lineOf(v).lab }); save(); repop(popEl.__k); V.dirty = true; } else if (a === 'laball') { Object.keys(S.lv).forEach(k => { S.ls[k] = Object.assign({}, S.ls[k], { lab: !!+v }); }); save(); repop('lv'); V.dirty = true; } else if (a === 'led') { V.led = V.led === v ? '' : v; repop(popEl.__k); } else if (a === 'lst' || a === 'lsr') { const k = b.closest('.led').dataset.k; if (a === 'lsr') S.ls[k] = { lab: lineOf(k).lab }; else S.ls[k] = Object.assign({}, S.ls[k], { st: v }); save(); repop(popEl.__k); V.dirty = true; } else if (a === 'lvt') { S.lv[v] = S.lv[v] ? 0 : 1; save(); repop(popEl ? popEl.__k : 'lv'); V.dirty = true; } else if (a === 'lvall') { Object.keys(S.lv).forEach(k => { S.lv[k] = +v; }); save(); repop('lv'); V.dirty = true; } else if (a === 'vpk') { V.vpk = v; repop('vp'); } else if (a === 'vpt' || a === 'vpside' || a === 'vps') { const o = S.vp[V.vpk === 'p' ? 'p' : 't']; if (a === 'vpt') o[v] = o[v] ? 0 : 1; else if (a === 'vpside') o.side = v; else { o.sty = v; o.on = 1; } save(); repop('vp'); V.dirty = true; } else if (a === 'bq') { S.bubRate = +v; S.bubMan = 0; A.G.man = 0; E.bigRate(A.G, S.bubRate); save(); repop('bub'); V.dirty = true; ui(true); } else if (a === 'bsz') { S.bubSize = +v; save(); repop('bub'); V.dirty = true; }
  else if (a === 'feed') { closePop(); if (v === 'etf' && !token()) { S.page = 'set'; frame(); return flash('Paste your Tradier token here first', 'cau'); } startFeed(v); } else if (a === 'replay') { closePop(); if (!token()) { S.page = 'set'; frame(); return flash('Paste your Tradier token here first', 'cau'); } startFeed('replay', { day: v }); }
  else if (a === 'pause') { A.feed.pause(!A.feed.pause()); ui(true); } else if (a === 'speed') { A.feed.speed(+v); S.speed = +v; save(); ui(true); }
  else if (a === 'mkt') { const ty = !A.ph || S.mtab === 'trade' ? A.ot || 'market' : 'market'; order(+v, ty, ty === 'market' ? 0 : ($('opx') || {}).value); } else if (a === 'flat') finish(E.paperClose(A.P, A.q ? (A.P.pos && A.P.pos.dir > 0 ? Math.min(A.q.bid, A.B.last) : Math.max(A.q.ask, A.B.last)) : A.B.last, now(), 'by hand')); else if (a === 'cxl') { A.P.ord = null; V.dirty = true; ui(true); }
  else if (a === 'be') { const o = A.P.pos; if (o) { if (o.dir * (A.B.last - o.px) > 0) { o.stop = o.px; V.dirty = true; ui(true); } else flash('Price has to be past your entry first', 'cau'); } } else if (a === 'trail') { const o = A.P.pos; if (o) { const p = E.roundTick(A.B.last - o.dir * Math.max(4, Math.round(stopT() / 2)) * spec().tick, spec().tick); if (o.stop == null || o.dir * (p - o.stop) > 0) { o.stop = p; V.dirty = true; ui(true); } else flash('The stop is already closer than that', 'cau'); } }
  else if (a === 'load') { const x = A.sc && A.sc[sideOf()]; if (x) { S.stopT[S.inst] = x.stopT; S.tgtT[S.inst] = x.tgtT; save(); ui(true); flash('Ticket set: stop ' + x.stopT + ' ticks, target ' + x.tgtT, 'ok'); } }
  else if (a === 'csv') { const h = ['date', 'time_pt', 'source', 'symbol', 'side', 'contracts', 'score', 'play', 'in', 'out', 'ticks', 'gross', 'fees', 'net', 'r', 'best_ticks', 'worst_ticks', 'ended', 'why'], q = (x) => '"' + String(x == null ? '' : x).replace(/"/g, '""') + '"'; const s = [h.join(',')].concat(TR.map(x => [x.day, E.hm(x.pt), x.src, x.sym, x.dir > 0 ? 'long' : 'short', x.qty, x.meta && x.meta.score, x.meta && x.meta.play, x.in, x.out, x.ticks, x.gross, x.fees.toFixed(2), x.net, x.r, x.mfe, x.mae, x.how, x.meta && x.meta.why].map(q).join(','))).join('\n'), l = document.createElement('a'); l.href = URL.createObjectURL(new Blob([s], { type: 'text/csv' })); l.download = '525-micros-journal.csv'; ROOT.appendChild(l); l.click(); l.remove(); }
  else if (a === 'jclr') { if (b.dataset.sure) { TR = []; store.set('hc_mic_trades', TR); pageHtml(true); } else { b.dataset.sure = 1; b.textContent = 'Tap again to erase all ' + TR.length; setTimeout(() => { if (b.isConnected) { delete b.dataset.sure; b.textContent = 'Clear'; } }, 4000); } }
}
// one change to a level's line, seen on the chart as it's dragged
function lineSet(f) { const box = f.closest('.led'), k = box.dataset.k, p = f.dataset.ls, v = p === 'c' ? f.value : +f.value; S.ls[k] = Object.assign({}, S.ls[k], { [p]: v }); const o = box.querySelector('[data-o="' + p + '"]'); if (o) o.textContent = p === 'w' ? v + ' px' : v + '%'; const pic = popEl && popEl.querySelector('[data-act=lvt][data-v="' + k + '"] .lnp'); if (pic) pic.outerHTML = lnPic(lineOf(k)); save(); V.dirty = true; }
function onChange(e) {
  if (e.target.dataset && e.target.dataset.ls) { lineSet(e.target); if (popEl) repop(popEl.__k); return; }
  const f = e.target, k = f.dataset && f.dataset.set; if (!k) return; let v = f.type === 'checkbox' ? f.checked : f.value;
  if (k === 'token') { const s = String(v).trim(); store.set('hc_mic_tradier_key', s); f.value = ''; flash(s ? 'Token saved on this device' : 'Token removed', 'ok'); f.blur(); pageHtml(true); GX.at = 0; return; }
  if (k === 'ot') { A.ot = v; ui(true); return; } if (k === 'qty') { A.qty = clamp(Math.round(+v || 1), 1, S.maxQty); ui(true); return; } if (k === 'stopT' || k === 'tgtT') { S[k][S.inst] = Math.max(k === 'stopT' ? 1 : 0, Math.round(+v || 0)); save(); ui(true); return; }
  if (['wins', 'flat', 'contract', 'cand', 'bub', 'vwA', 'start', 'flow'].includes(k)) v = String(v).trim(); else if (typeof v !== 'boolean') { v = +v; if (!isNum(v) || v < 0) v = DEF[k]; }
  if (k === 'wins' && v && !E.parseWins(v).length) { flash('Write windows like 6:35-9:30, 11:00-12:45', 'cau'); f.value = S.wins; return; } if (k === 'maxQty' || k === 'maxLoss') v = Math.max(1, Math.round(v)); if (k === 'contract') v = v.toUpperCase();
  S[k] = v; save(); if (k === 'bubMan') { A.G.man = v; repop('bub'); } if (k === 'absSens') A.Ab.sens = v; if (k === 'vwA') { A.ovl = null; slow(true); } if ((k === 'flow' || k === 'contract') && A.feed && A.feed.kind === 'tv') startFeed('tv'); if (k === 'start' && A.feed && A.feed.kind === 'sim') startFeed('sim'); if (k === 'sound' && v) beep(880); V.dirty = true; ui(true);
}

/* ---------------- start ---------------- */
function boot() {
  reset(); mount(); if (!ROOT) return; loadNews(); setInterval(loadNews, 30 * 60e3); setInterval(() => { slow(false); if (A.feed && (live() || A.feed.kind === 'replay')) readG(false); }, 1000);
  const loop = () => { if (A.newBar) { A.newBar = false; if (V.pan > V.bw * 2) V.pan += V.bw; } if (S.mode === 'roll' && performance.now() - (V.rAt || 0) > 30) { V.rAt = performance.now(); V.dirty = true; } if (V.dirty && !document.hidden && S.page === 'desk' && $('cv') && !(TV && S.dock === 'hide')) { V.dirty = false; try { draw(); } catch (e) { if (!A.derr) { A.derr = 1; console.error('525 Micros chart', e); } } } requestAnimationFrame(loop); }; requestAnimationFrame(loop); setInterval(() => { V.dirty = true; }, 1000);
  if (TV) { if (S.dock !== 'hide') startFeed('tv'); } else startFeed(S.feed === 'etf' && token() ? 'etf' : 'sim'); ui(true);
}
PAGE.__micros = { S, A, V, E, startFeed, order, VERSION, draw, slow, home };
if (TV) tvHook(); if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', boot); else boot();
})();
