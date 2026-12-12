//line bdd.gw:41
package bdd

import (
	"iter"
	"math/big"
	"math/rand/v2"
)

//line bdd.gw:56
type BDD struct{ base }

//line bdd.gw:113
const (
	opAnd       = int32(1)  // $f\land g$
	opButnot    = int32(2)  // $f\land\bar g$
	opNotbut    = int32(4)  // $\bar f\land g$
	opXor       = int32(6)  // $f\oplus g$
	opOr        = int32(7)  // $f\lor g$
	opConstrain = int32(8)  // $f\downarrow g$
	opAll       = int32(9)  // $\forall$
	opNo        = int32(10) // the ``no'' quantifier
	opYes       = int32(12) // the ``yes'' quantifier
	opDiff      = int32(14) // Boolean difference
	opExist     = int32(15) // $\exists$
)

//line bdd.gw:571
const (
	ternMux      = int32(0) // $f{?}\,g{:}\,h$
	ternMed      = int32(1) // $\langle fgh\rangle$
	ternAndAnd   = int32(2) // $f\land g\land h$
	ternAndExist = int32(3) // $(f\land g)\mathbin{\rm E}h$
)

//line bdd.gw:62
func New() *BDD {
	b := new(BDD)
	b.init(false)
	return b
}

//line bdd.gw:77
func (b *BDD) projection(name int32) int32 {
	v := b.level(name)
	b.newLevel(v)
	p := b.vars[v].proj
	if p == null {
		p = b.uniqueFind(v, botsink, topsink)
		b.vars[v].proj, b.vars[v].name = p, name
	}
	b.ref(p)
	return p
}

//line bdd.gw:92
func (b *BDD) Zero() Func { return b.wrap(botsink) }

//line bdd.gw:93
func (b *BDD) One() Func { return b.wrap(topsink) }

func (b *BDD) Var(k int) Func {
	b.drain()
	return b.wrap(b.projection(int32(k)))
}

//line bdd.gw:130
func (b *BDD) binary(op int32, f, g Func) Func {
	p, q := b.node(f), b.node(g)
	b.drain()
	return b.wrap(b.binaryRec(op, p, q))
}

func (b *BDD) binaryRec(op, f, g int32) int32 {
	switch op {
	case opAnd:
		return b.andRec(f, g)
	case opButnot:
		return b.muxRec(g, botsink, f) // $f\land\bar g=(g{?}\,0{:}\,f)$
	case opNotbut:
		return b.muxRec(f, botsink, g) // $\bar f\land g=(f{?}\,0{:}\,g)$
	case opXor:
		return b.xorRec(f, g)
	case opOr:
		return b.orRec(f, g)
	case opConstrain:
		return b.constrainRec(f, g)
	case opAll:
		return b.allRec(f, g)
	case opNo, opYes:
		return b.yesNoRec(op, f, g)
	case opDiff:
		return b.diffRec(f, g)
	}
	return b.existRec(f, g)
}

//line bdd.gw:164
func (b *BDD) And(f, g Func) Func { return b.binary(opAnd, f, g) }

//line bdd.gw:165
func (b *BDD) Or(f, g Func) Func { return b.binary(opOr, f, g) }

//line bdd.gw:166
func (b *BDD) Xor(f, g Func) Func { return b.binary(opXor, f, g) }

func (b *BDD) Butnot(f, g Func) Func { return b.binary(opButnot, f, g) }

//line bdd.gw:169
func (b *BDD) Notbut(f, g Func) Func { return b.binary(opNotbut, f, g) }

//line bdd.gw:174
func (b *BDD) Not(f Func) Func {
	p := b.node(f)
	b.drain()
	return b.wrap(b.xorRec(topsink, p))
}

//line bdd.gw:188
func (b *BDD) andRec(f, g int32) int32 {
	if f == g {
		b.ref(f)
		return f // $f\land f=f$
	}
	if f > g {
		f, g = g, f
	}
	if f <= topsink {
		if f == topsink {
			b.ref(g)
			return g // $1\land g=g$
		}
		return botsink // $0\land g=0$
	}
	if r := b.cacheLookup(f, g, opAnd); r != null {
		return r
	}

//line bdd.gw:226
	v := min(b.mem[f].lvl, b.mem[g].lvl)
	f0, f1, g0, g1 := f, f, g, g
	if b.mem[f].lvl == v {
		f0, f1 = b.mem[f].lo, b.mem[f].hi
	}
	if b.mem[g].lvl == v {
		g0, g1 = b.mem[g].lo, b.mem[g].hi
	}

//line bdd.gw:216
	r0 := b.andRec(f0, g0)
	r1 := b.andRec(f1, g1)
	r := b.uniqueFind(v, r0, r1)
	b.cacheInsert(f, g, opAnd, r)
	return r

//line bdd.gw:207
}

//line bdd.gw:239
func (b *BDD) orRec(f, g int32) int32 {
	if f == g {
		b.ref(f)
		return f // $f\lor f=f$
	}
	if f > g {
		f, g = g, f
	}
	if f <= topsink {
		if f == topsink {
			return topsink // $1\lor g=1$
		}
		b.ref(g)
		return g // $0\lor g=g$
	}
	if r := b.cacheLookup(f, g, opOr); r != null {
		return r
	}

//line bdd.gw:226
	v := min(b.mem[f].lvl, b.mem[g].lvl)
	f0, f1, g0, g1 := f, f, g, g
	if b.mem[f].lvl == v {
		f0, f1 = b.mem[f].lo, b.mem[f].hi
	}
	if b.mem[g].lvl == v {
		g0, g1 = b.mem[g].lo, b.mem[g].hi
	}

//line bdd.gw:262
	r0 := b.orRec(f0, g0)
	r1 := b.orRec(f1, g1)
	r := b.uniqueFind(v, r0, r1)
	b.cacheInsert(f, g, opOr, r)
	return r

//line bdd.gw:258
}

//line bdd.gw:276
func (b *BDD) xorRec(f, g int32) int32 {
	if f == g {
		return botsink // $f\oplus f=0$
	}
	if f > g {
		f, g = g, f
	}
	if f == botsink {
		b.ref(g)
		return g // $0\oplus g=g$
	}
	if r := b.cacheLookup(f, g, opXor); r != null {
		return r
	}

//line bdd.gw:226
	v := min(b.mem[f].lvl, b.mem[g].lvl)
	f0, f1, g0, g1 := f, f, g, g
	if b.mem[f].lvl == v {
		f0, f1 = b.mem[f].lo, b.mem[f].hi
	}
	if b.mem[g].lvl == v {
		g0, g1 = b.mem[g].lo, b.mem[g].hi
	}

//line bdd.gw:295
	r0 := b.xorRec(f0, g0)
	r1 := b.xorRec(f1, g1)
	r := b.uniqueFind(v, r0, r1)
	b.cacheInsert(f, g, opXor, r)
	return r

//line bdd.gw:291
}

//line bdd.gw:309
func (b *BDD) constrainRec(f, g int32) int32 {
	switch {
	case g == botsink:
		return botsink // $f\downarrow0=0$
	case g == topsink || f <= topsink:
		b.ref(f)
		return f // $f\downarrow1=f$; and constants don't change if $g\ne0$
	case f == g:
		return topsink // $f\downarrow f=1$
	}
	if r := b.cacheLookup(f, g, opConstrain); r != null {
		return r
	}

//line bdd.gw:226
	v := min(b.mem[f].lvl, b.mem[g].lvl)
	f0, f1, g0, g1 := f, f, g, g
	if b.mem[f].lvl == v {
		f0, f1 = b.mem[f].lo, b.mem[f].hi
	}
	if b.mem[g].lvl == v {
		g0, g1 = b.mem[g].lo, b.mem[g].hi
	}

//line bdd.gw:330
	if b.mem[g].lvl <= b.mem[f].lvl {
		if g0 == botsink {
			return b.memo(f, g, opConstrain, b.constrainRec(f1, g1))
		}
		if g1 == botsink {
			return b.memo(f, g, opConstrain, b.constrainRec(f0, g0))
		}
	}
	r0 := b.constrainRec(f0, g0)
	r1 := b.constrainRec(f1, g1)
	r := b.uniqueFind(v, r0, r1)
	b.cacheInsert(f, g, opConstrain, r)
	return r

//line bdd.gw:323
}

//line bdd.gw:367
func (b *BDD) existRec(f, g int32) int32 {
	for {
		if g <= topsink || f <= topsink {
			b.ref(f)
			return f // $f\mathbin{\rm E}1=f$; and constants don't change
		}
		v, vg := b.mem[f].lvl, b.mem[g].lvl
		if v > vg {
			g = b.mem[g].hi
			continue
		}
		if r := b.cacheLookup(f, g, opExist); r != null {
			return r
		}

//line bdd.gw:393
		g1 := g
		if vg == v {
			g1 = b.mem[g].hi
		}
		r := b.existRec(b.mem[f].lo, g1)
		if r != topsink || vg != v {
			r1 := b.existRec(b.mem[f].hi, g1)
			if vg > v {
				r = b.uniqueFind(v, r, r1)
			} else {
				r0 := r
				r = b.orRec(r0, r1)
				b.deref(r0)
				b.deref(r1)
			}
		}
		return b.memo(f, g, opExist, r)

//line bdd.gw:382
	}
}

//line bdd.gw:415
func (b *BDD) allRec(f, g int32) int32 {
	for {
		if g <= topsink || f <= topsink {
			b.ref(f)
			return f
		}
		v, vg := b.mem[f].lvl, b.mem[g].lvl
		if v > vg {
			g = b.mem[g].hi
			continue
		}
		if r := b.cacheLookup(f, g, opAll); r != null {
			return r
		}

//line bdd.gw:434
		g1 := g
		if vg == v {
			g1 = b.mem[g].hi
		}
		r := b.allRec(b.mem[f].lo, g1)
		if r != botsink || vg != v {
			r1 := b.allRec(b.mem[f].hi, g1)
			if vg > v {
				r = b.uniqueFind(v, r, r1)
			} else {
				r0 := r
				r = b.andRec(r0, r1)
				b.deref(r0)
				b.deref(r1)
			}
		}
		return b.memo(f, g, opAll, r)

//line bdd.gw:430
	}
}

//line bdd.gw:456
func (b *BDD) diffRec(f, g int32) int32 {
	if g <= topsink {
		b.ref(f)
		return f // $f\mathbin{\rm D}1=f$
	}
	if f <= topsink {
		return botsink // a constant doesn't depend on any variable
	}
	v, vg := b.mem[f].lvl, b.mem[g].lvl
	if v > vg {
		return botsink
	}
	if r := b.cacheLookup(f, g, opDiff); r != null {
		return r
	}

//line bdd.gw:475
	g1 := g
	if vg == v {
		g1 = b.mem[g].hi
	}
	r0 := b.diffRec(b.mem[f].lo, g1)
	r1 := b.diffRec(b.mem[f].hi, g1)
	var r int32
	if vg > v {
		r = b.uniqueFind(v, r0, r1)
	} else {
		r = b.xorRec(r0, r1) // differencing happens here
		b.deref(r0)
		b.deref(r1)
	}
	return b.memo(f, g, opDiff, r)

//line bdd.gw:472
}

//line bdd.gw:503
func (b *BDD) yesNoRec(op, f, g int32) int32 {
	if g <= topsink {
		b.ref(f)
		return f
	}
	if f <= topsink {
		return botsink
	}
	v, vg := b.mem[f].lvl, b.mem[g].lvl
	if v > vg {
		return botsink
	}
	if r := b.cacheLookup(f, g, op); r != null {
		return r
	}

//line bdd.gw:524
	g1 := g
	if vg == v {
		g1 = b.mem[g].hi
	}
	r := b.yesNoRec(op, b.mem[f].lo, g1)
	if !(r <= topsink && vg == v && (r == topsink) == (op == opYes)) {
		r0, r1 := r, b.yesNoRec(op, b.mem[f].hi, g1)
		if vg > v {
			r = b.uniqueFind(v, r0, r1)
		} else if op == opYes {
			r = b.muxRec(r0, botsink, r1) // $\bar r_0\land r_1$
			b.deref(r0)
			b.deref(r1)
		} else {
			r = b.muxRec(r1, botsink, r0) // $r_0\land\bar r_1$
			b.deref(r0)
			b.deref(r1)
		}
	} else {
		r = botsink
	}
	return b.memo(f, g, op, r)

//line bdd.gw:519
}

//line bdd.gw:552
func (b *BDD) Exists(f, g Func) Func { return b.binary(opExist, f, g) }

//line bdd.gw:553
func (b *BDD) Forall(f, g Func) Func { return b.binary(opAll, f, g) }

func (b *BDD) Diff(f, g Func) Func { return b.binary(opDiff, f, g) }

//line bdd.gw:556
func (b *BDD) Yes(f, g Func) Func { return b.binary(opYes, f, g) }

//line bdd.gw:557
func (b *BDD) No(f, g Func) Func { return b.binary(opNo, f, g) }

func (b *BDD) Constrain(f, g Func) Func { return b.binary(opConstrain, f, g) }

//line bdd.gw:586
func (b *BDD) muxRec(f, g, h int32) int32 {
	switch {
	case f <= topsink:
		if f == topsink {
			b.ref(g)
			return g
		}
		b.ref(h)
		return h
	case g == f || g == topsink:
		return b.orRec(f, h) // $(f{?}\,f{:}\,h)=(f{?}\,1{:}\,h)=f\lor h$
	case h == f || h == botsink:
		return b.andRec(f, g) // $(f{?}\,g{:}\,f)=(f{?}\,g{:}\,0)=f\land g$
	case g == h:
		b.ref(g)
		return g
	case g == botsink && h == topsink:
		return b.xorRec(topsink, f) // $(f{?}\,0{:}\,1)=1\oplus f$
	}
	if r := b.cacheLookup(f, g, ternKey(h, ternMux)); r != null {
		return r
	}

//line bdd.gw:620
	v := min(b.mem[f].lvl, b.mem[g].lvl, b.mem[h].lvl)
	f0, f1, g0, g1, h0, h1 := f, f, g, g, h, h
	if b.mem[f].lvl == v {
		f0, f1 = b.mem[f].lo, b.mem[f].hi
	}
	if b.mem[g].lvl == v {
		g0, g1 = b.mem[g].lo, b.mem[g].hi
	}
	if b.mem[h].lvl == v {
		h0, h1 = b.mem[h].lo, b.mem[h].hi
	}

//line bdd.gw:613
	r0 := b.muxRec(f0, g0, h0)
	r1 := b.muxRec(f1, g1, h1)
	r := b.uniqueFind(v, r0, r1)
	return b.memo(f, g, ternKey(h, ternMux), r)

//line bdd.gw:609
}

//line bdd.gw:637
func (b *BDD) medRec(f, g, h int32) int32 {

//line bdd.gw:659
	if f > g {
		f, g = g, f
	}
	if g > h {
		g, h = h, g
	}
	if f > g {
		f, g = g, f
	}

//line bdd.gw:639
	switch {
	case f <= topsink:
		if f == topsink {
			return b.orRec(g, h) // $\langle1gh\rangle=g\lor h$
		}
		return b.andRec(g, h) // $\langle0gh\rangle=g\land h$
	case f == g:
		b.ref(f)
		return f // $\langle ffh\rangle=f$
	case g == h:
		b.ref(g)
		return g // $\langle fgg\rangle=g$
	}
	if r := b.cacheLookup(f, g, ternKey(h, ternMed)); r != null {
		return r
	}

//line bdd.gw:620
	v := min(b.mem[f].lvl, b.mem[g].lvl, b.mem[h].lvl)
	f0, f1, g0, g1, h0, h1 := f, f, g, g, h, h
	if b.mem[f].lvl == v {
		f0, f1 = b.mem[f].lo, b.mem[f].hi
	}
	if b.mem[g].lvl == v {
		g0, g1 = b.mem[g].lo, b.mem[g].hi
	}
	if b.mem[h].lvl == v {
		h0, h1 = b.mem[h].lo, b.mem[h].hi
	}

//line bdd.gw:671
	r0 := b.medRec(f0, g0, h0)
	r1 := b.medRec(f1, g1, h1)
	r := b.uniqueFind(v, r0, r1)
	return b.memo(f, g, ternKey(h, ternMed), r)

//line bdd.gw:656
}

//line bdd.gw:679
func (b *BDD) andAndRec(f, g, h int32) int32 {

//line bdd.gw:659
	if f > g {
		f, g = g, f
	}
	if g > h {
		g, h = h, g
	}
	if f > g {
		f, g = g, f
	}

//line bdd.gw:681
	switch {
	case f <= topsink:
		if f == topsink {
			return b.andRec(g, h)
		}
		return botsink
	case f == g:
		return b.andRec(g, h)
	case g == h:
		return b.andRec(f, g)
	}
	if r := b.cacheLookup(f, g, ternKey(h, ternAndAnd)); r != null {
		return r
	}

//line bdd.gw:620
	v := min(b.mem[f].lvl, b.mem[g].lvl, b.mem[h].lvl)
	f0, f1, g0, g1, h0, h1 := f, f, g, g, h, h
	if b.mem[f].lvl == v {
		f0, f1 = b.mem[f].lo, b.mem[f].hi
	}
	if b.mem[g].lvl == v {
		g0, g1 = b.mem[g].lo, b.mem[g].hi
	}
	if b.mem[h].lvl == v {
		h0, h1 = b.mem[h].lo, b.mem[h].hi
	}

//line bdd.gw:700
	r0 := b.andAndRec(f0, g0, h0)
	r1 := b.andAndRec(f1, g1, h1)
	r := b.uniqueFind(v, r0, r1)
	return b.memo(f, g, ternKey(h, ternAndAnd), r)

//line bdd.gw:696
}

//line bdd.gw:710
func (b *BDD) andExistRec(f, g, h int32) int32 {
	for {
		switch {
		case h <= topsink:
			return b.andRec(f, g)
		case f == g:
			return b.existRec(f, h)
		}
		if f > g {
			f, g = g, f
		}
		if f <= topsink {
			if f == topsink {
				return b.existRec(g, h)
			}
			return botsink
		}
		if r := b.cacheLookup(f, g, ternKey(h, ternAndExist)); r != null {
			return r
		}
		v := min(b.mem[f].lvl, b.mem[g].lvl)
		if v > b.mem[h].lvl {
			h = b.mem[h].hi // |f| and |g| don't depend on |h|'s top variable
			continue
		}

//line bdd.gw:740
		vh := b.mem[h].lvl
		f0, f1, g0, g1, h1 := f, f, g, g, h
		if b.mem[f].lvl == v {
			f0, f1 = b.mem[f].lo, b.mem[f].hi
		}
		if b.mem[g].lvl == v {
			g0, g1 = b.mem[g].lo, b.mem[g].hi
		}
		if vh == v {
			h1 = b.mem[h].hi
		}
		r := b.andExistRec(f0, g0, h1)
		if r != topsink || vh != v {
			r1 := b.andExistRec(f1, g1, h1)
			if vh > v {
				r = b.uniqueFind(v, r, r1)
			} else {
				r0 := r
				r = b.orRec(r0, r1) // existential quantification happens here
				b.deref(r0)
				b.deref(r1)
			}
		}
		return b.memo(f, g, ternKey(h, ternAndExist), r)

//line bdd.gw:736
	}
}

//line bdd.gw:770
func (b *BDD) ternary(op int32, f, g, h Func) Func {
	p, q, s := b.node(f), b.node(g), b.node(h)
	b.drain()
	switch op {
	case ternMux:
		return b.wrap(b.muxRec(p, q, s))
	case ternMed:
		return b.wrap(b.medRec(p, q, s))
	case ternAndAnd:
		return b.wrap(b.andAndRec(p, q, s))
	}
	return b.wrap(b.andExistRec(p, q, s))
}

func (b *BDD) Ite(f, g, h Func) Func { return b.ternary(ternMux, f, g, h) }

//line bdd.gw:785
func (b *BDD) Median(f, g, h Func) Func { return b.ternary(ternMed, f, g, h) }

//line bdd.gw:786
func (b *BDD) And3(f, g, h Func) Func { return b.ternary(ternAndAnd, f, g, h) }

//line bdd.gw:787
func (b *BDD) AndExists(f, g, h Func) Func {
	return b.ternary(ternAndExist, f, g, h)
}

//line bdd.gw:821
func (b *BDD) setRepl(name, q int32) {
	if b.stamp == ^uint32(0) {
		b.collectGarbage(true) // the stamp is about to wrap around (unlikely!)
	}
	v := b.level(name)
	b.newLevel(v)
	old := b.vars[v].repl
	if old == q {
		return
	}
	if old != null {
		b.deref(old)
	}
	b.vars[v].repl = q
	if q != null {
		b.ref(q)

//line bdd.gw:865
		if !b.stampChg {
			b.stampChg = true
			b.stamp++
		}
		for v >= 0 && b.vars[v].stamp != b.stamp {
			b.vars[v].stamp = b.stamp
			v--
		}

//line bdd.gw:838
		return
	}

//line bdd.gw:844
	if v+1 < int32(len(b.vars)) && b.vars[v+1].stamp != 0 {

//line bdd.gw:865
		if !b.stampChg {
			b.stampChg = true
			b.stamp++
		}
		for v >= 0 && b.vars[v].stamp != b.stamp {
			b.vars[v].stamp = b.stamp
			v--
		}

//line bdd.gw:846
		return
	}
	for v >= 0 && b.vars[v].repl == null {
		b.vars[v].stamp = 0
		v--
	}
	if v >= 0 {

//line bdd.gw:865
		if !b.stampChg {
			b.stampChg = true
			b.stamp++
		}
		for v >= 0 && b.vars[v].stamp != b.stamp {
			b.vars[v].stamp = b.stamp
			v--
		}

//line bdd.gw:854
		return
	}
	if b.stampChg {
		b.stamp--
	}
	b.stampChg = false

//line bdd.gw:841
}

//line bdd.gw:876
func (b *BDD) composeRec(f int32) int32 {
	if f <= topsink {
		return f
	}
	vf := b.mem[f].lvl
	if b.vars[vf].stamp == 0 {
		b.ref(f)
		return f // |f| doesn't depend on any of the $y$'s
	}
	stamp := int32(b.vars[vf].stamp)
	if r := b.cacheLookup(f, stamp, 0); r != null {
		return r
	}

//line bdd.gw:897
	r0 := b.composeRec(b.mem[f].lo)
	r1 := b.composeRec(b.mem[f].hi)
	y := b.vars[vf].repl
	if y == null {
		y = b.vars[vf].proj
	}
	r := b.muxRec(y, r1, r0) // replacement happens here
	b.deref(r0)
	b.deref(r1)
	return b.memo(f, stamp, 0, r)

//line bdd.gw:890
}

//line bdd.gw:914
func (b *BDD) Compose(f Func, y map[int]Func) Func {
	p := b.node(f)
	names := make([]int32, 0, len(y))
	qs := make([]int32, 0, len(y))
	for k, g := range y {
		names = append(names, int32(k))
		qs = append(qs, b.node(g))
	}
	b.drain()
	for i, k := range names {
		b.setRepl(k, qs[i])
	}
	b.stampChg = false
	r := b.composeRec(p)
	for _, k := range names {
		b.setRepl(k, null)
	}
	return b.wrap(r)
}

//line bdd.gw:949
func (b *BDD) Count(f Func) *big.Int {
	p := b.node(f)
	b.drain()
	rk := b.ranks()
	c := b.countRec(p, rk, map[int32]*big.Int{})
	return new(big.Int).Lsh(c, uint(rankOf(rk, b.mem[p].lvl)))
}

func (b *BDD) countRec(p int32, rk []int32, seen map[int32]*big.Int) *big.Int {
	if p <= topsink {
		return big.NewInt(int64(p - botsink))
	}
	if c, ok := seen[p]; ok {
		return c
	}
	c, rp := new(big.Int), rankOf(rk, b.mem[p].lvl)
	for _, q := range [2]int32{b.mem[p].lo, b.mem[p].hi} {
		t := b.countRec(q, rk, seen)
		c.Add(c, new(big.Int).Lsh(t, uint(rankOf(rk, b.mem[q].lvl)-rp-1)))
	}
	seen[p] = c
	return c
}

//line bdd.gw:976
func (b *BDD) Size(f Func) int {
	seen := map[int32]bool{}
	b.reach(b.node(f), seen)
	return len(seen)
}

//line bdd.gw:987
func (b *BDD) Profile(f Func) []int {
	seen := map[int32]bool{}
	b.reach(b.node(f), seen)
	rk, lv := b.ranks(), b.levels()
	prof := make([]int, len(lv))
	for p := range seen {
		if p > topsink {
			prof[rankOf(rk, b.mem[p].lvl)]++
		}
	}
	return prof
}

func (b *BDD) Support(f Func) []int {
	seen := map[int32]bool{}
	b.reach(b.node(f), seen)
	on := map[int32]bool{}
	for p := range seen {
		if p > topsink {
			on[b.mem[p].lvl] = true
		}
	}
	out := []int{}
	for _, v := range b.levels() {
		if on[v] {
			out = append(out, int(b.vars[v].name))
		}
	}
	return out
}

//line bdd.gw:1021
func (b *BDD) Eval(f Func, x []bool) bool {
	p := b.node(f)
	for p > topsink {
		name := b.vars[b.mem[p].lvl].name
		if int(name) < len(x) && x[name] {
			p = b.mem[p].hi
		} else {
			p = b.mem[p].lo
		}
	}
	return p == topsink
}

//line bdd.gw:1042
func (b *BDD) All(f Func) iter.Seq[[]bool] {
	p := b.node(f)
	b.drain()
	lv := b.levels()
	names, width := make([]int32, len(lv)), 0
	for i, v := range lv {
		names[i] = b.vars[v].name
		width = max(width, int(names[i])+1)
	}
	return func(yield func([]bool) bool) {
		x := make([]bool, width)
		b.walkAll(p, 0, lv, names, x, yield)
	}
}

//line bdd.gw:1061
func (b *BDD) walkAll(p int32, i int, lv, names []int32, x []bool,
	yield func([]bool) bool) bool {
	switch {
	case p == botsink:
		return true
	case i == len(lv):
		return yield(append([]bool(nil), x...))
	}
	lo, hi := p, p
	if b.mem[p].lvl == lv[i] {
		lo, hi = b.mem[p].lo, b.mem[p].hi
	}
	x[names[i]] = false
	if !b.walkAll(lo, i+1, lv, names, x, yield) {
		return false
	}
	x[names[i]] = true
	return b.walkAll(hi, i+1, lv, names, x, yield)
}

//line bdd.gw:1087
func (b *BDD) Random(f Func, rnd *rand.Rand) ([]bool, bool) {
	p := b.node(f)
	b.drain()
	if rnd == nil {
		rnd = rand.New(rand.NewPCG(rand.Uint64(), rand.Uint64()))
	}
	rk, lv, seen := b.ranks(), b.levels(), map[int32]*big.Int{}
	if b.countRec(p, rk, seen).Sign() == 0 {
		return nil, false
	}

//line bdd.gw:1101
	width := 0
	for _, v := range lv {
		width = max(width, int(b.vars[v].name)+1)
	}
	x := make([]bool, width)
	for _, v := range lv {
		name := b.vars[v].name
		if b.mem[p].lvl != v {
			x[name] = rnd.IntN(2) == 1 // this variable doesn't matter
			continue
		}
		rp := rankOf(rk, v)
		w := func(q int32) *big.Int {
			t := b.countRec(q, rk, seen)
			return new(big.Int).Lsh(t, uint(rankOf(rk, b.mem[q].lvl)-rp-1))
		}
		c0 := w(b.mem[p].lo)
		tot := new(big.Int).Add(c0, w(b.mem[p].hi))
		if randBelow(rnd, tot).Cmp(c0) < 0 {
			p = b.mem[p].lo
		} else {
			x[name] = true
			p = b.mem[p].hi
		}
	}
	return x, true

//line bdd.gw:1098
}
