# The BDD and ZDD packages are literate programs. The .gw files are the only
# source; every .go and .pdf file is generated from them. `make` extracts the Go
# code and builds it, and `make pdf` typesets the documents.
#
# But the four .go files of the library are kept in the repository, and `make
# clean` leaves them alone. People who get this package with `go get` can't be
# expected to install GWEB.
#
#   common.gw   the common ground: node array, unique tables, cache, reference
#               counts, garbage collection
#   bdd.gw      the BDD engine (binary and ternary operations, quantifiers,
#               composition, counting and enumeration)
#   zdd.gw      the ZDD engine (algebra of families, division, symmetric
#               functions, counting and enumeration)
#   reorder.gw  variable reordering (swap-in-place and Rudell's sifting)
#
# The nine examples are literate programs too.
#
#   queens.gw     n queens, with BDDs
#   indep.gw      independent sets, with ZDDs
#   simpath.gw    simple paths in a grid, by the frontier method
#   bddl.gw       a calculator that uses the syntax of Knuth's BDDL and ZDDL
#   solitaire.gw  peg solitaire, by symbolic reachability
#   order.gw      how the variable order affects the size of a BDD
#   circuit.gw    proving that two adders are equivalent; and multipliers, the
#                 ceiling of BDDs
#   factor.gw     factoring sums of products (with Minato's division)
#   pentomino.gw  pentomino tilings: exact covering with ZDDs
#
# Five of the examples (circuit, order, pentomino, simpath, solitaire) have
# figures that are drawn by luamplib, so they can be typeset only with LuaTeX.
# We use it for everything.
#
# The names GTANGLE and GWEAVE keep us out of the way of TANGLE and WEAVE, which
# are built into GNU Make and refer to the tools of CWEB.

GO      ?= go
GTANGLE ?= gtangle
GWEAVE  ?= gweave
LUATEX  ?= luatex -interaction=nonstopmode

LIB      := common bdd zdd reorder
EXAMPLES := queens indep bddl simpath solitaire order circuit factor pentomino
EXGO     := $(foreach e,$(EXAMPLES),examples/$(e)/$(e).go)
EXPDF    := $(foreach e,$(EXAMPLES),examples/$(e)/$(e).pdf)
JUNK     := tex pdf idx scn log toc dvi

.PHONY: all build test vet tangle pdf clean

all: build

# When a .gw file changes, its Go code is extracted again. The test files come
# out at the same time.
common.go common_test.go: common.gw
	$(GTANGLE) $<
	gofmt -w common.go common_test.go

bdd.go bdd_test.go: bdd.gw
	$(GTANGLE) $<
	gofmt -w bdd.go bdd_test.go

zdd.go zdd_test.go: zdd.gw
	$(GTANGLE) $<
	gofmt -w zdd.go zdd_test.go

reorder.go reorder_test.go: reorder.gw
	$(GTANGLE) $<
	gofmt -w reorder.go reorder_test.go

# Each example is tangled in its own directory. This is a static pattern rule, so
# it takes precedence over the % rule below.
$(EXGO): examples/%.go: examples/%.gw
	cd $(dir $@) && $(GTANGLE) $(notdir $<)
	gofmt -w $@

tangle: $(addsuffix .go,$(LIB)) $(EXGO)

build: tangle
	$(GO) build ./...

test: tangle $(addsuffix _test.go,$(LIB))
	$(GO) test ./...

vet: tangle
	$(GO) vet ./...

# We run TeX twice, because the cross-references are right only the second time.
pdf: $(addsuffix .pdf,$(LIB)) $(EXPDF)

%.pdf: %.gw
	$(GWEAVE) $<
	$(LUATEX) $*.tex
	$(LUATEX) $*.tex

$(EXPDF): examples/%.pdf: examples/%.gw
	cd $(dir $@) && $(GWEAVE) $(notdir $<)
	cd $(dir $@) && $(LUATEX) $(notdir $*).tex
	cd $(dir $@) && $(LUATEX) $(notdir $*).tex

# This removes everything that the .gw files have generated, except the four .go
# files of the library. Those belong to the repository, and `go build` should work
# even for people who don't have GWEB. Say `make` (or `make tangle`) to get the
# rest back.
clean:
	rm -f $(addsuffix _test.go,$(LIB))
	rm -f $(foreach x,$(JUNK),$(addsuffix .$(x),$(LIB)))
	rm -f $(EXGO)
	rm -f $(foreach e,$(EXAMPLES),$(foreach x,$(JUNK),examples/$(e)/$(e).$(x)))
	rm -f $(foreach e,$(EXAMPLES),examples/$(e)/$(e))
