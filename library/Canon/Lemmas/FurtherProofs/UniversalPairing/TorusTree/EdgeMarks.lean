/-
The marks next to the edges of a tree of tori.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.GraphMarks.Weights
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.VertexMarks

/-!
# Marks next to edges

A part of a closed manifold is cut along tori.  Next to such a torus, on each side, there is a piece
of the closed manifold: a fibre class or a solid piece.  It is a vertex of the tree of tori of the
part, or it crosses the boundary of the part.  The labelled pieces at the tori see the marks on both
sides.

## Main definitions

* `UniversalPairing.EdgeMarks`: a tree with marks of its vertices and next to its edges.
* `UniversalPairing.EdgeMarks.IsOpposite`: the two sides of one torus.
* `UniversalPairing.IsEdgeMarking`: these marks and the pieces at the tori.

This file contains auxiliary definitions only.
-/

open Function MulAction

namespace UniversalPairing

variable {V W : Type*}

/-- **Marks next to the edges of a tree of tori** of a part of a closed manifold. -/
structure EdgeMarks (V W : Type*) where
  /-- The tree. -/
  tree : SimpleGraph V
  /-- The vertices that are pieces of the closed manifold. -/
  inner : Set V
  /-- The vertices at the boundary of the part. -/
  outer : Set V
  /-- The mark of a vertex in `inner`. -/
  mark : V → W
  /-- The piece of the closed manifold next to the torus of an edge, at its first end. -/
  near : V × V → W
  /-- The torus of an edge itself, if no fibre class meets it. -/
  torus : V × V → W

namespace EdgeMarks

variable (E : EdgeMarks V W)

/-- **The two sides of a torus**: the two orientations of an edge, or the two edges at a vertex that
is neither in `inner` nor in `outer`, the twisted line bundle over the Klein bottle. -/
structure IsOpposite (d e : V × V) : Prop where
  adj_left : E.tree.Adj d.1 d.2
  adj_right : E.tree.Adj e.1 e.2
  mem_left : d.1 ∈ E.inner ∪ E.outer
  mem_right : e.1 ∈ E.inner ∪ E.outer
  ne : d.1 ≠ e.1
  swap_or : e = d.swap ∨ d.2 = e.2 ∧ d.2 ∉ E.inner ∪ E.outer

/-- What a solid piece on the side `d` sees at the torus when `e` is the other side: the fibre class
on the side `e`, or the torus itself. -/
def far (c : W → Fin 3) (d e : V × V) : W :=
  if c (E.near e) = 0 then E.near e else E.torus d

end EdgeMarks

variable {Λ : Type*} {Q P : Λ → Type*} {X : Type*} [Group X] [MulAction X V] [MulAction X W]
  [∀ l, MulAction X (P l)]

/-- **The marks next to the edges and the pieces at the tori.**  The colours are those of
`UniversalPairing.Mark`: fibre classes (0), solid pieces (1) and bare tori (2).  The pieces of the
kinds in `K` are those at the tori: they carry the elements of the group of the torus. -/
structure IsEdgeMarking (A : PieceMarking (fun _ : Λ => Bool) Q (Fin 3) X W P) (K : Set Λ)
    (E : EdgeMarks V W) : Prop where
  near_smul (x : X) {d : V × V} : E.tree.Adj d.1 d.2 → d.1 ∈ E.inner ∪ E.outer →
    E.near (x • d) = x • E.near d
  torus_smul (x : X) {d : V × V} : E.tree.Adj d.1 d.2 → d.1 ∈ E.inner ∪ E.outer →
    E.torus (x • d) = x • E.torus d
  near_eq {d : V × V} : E.tree.Adj d.1 d.2 → d.1 ∈ E.inner → E.near d = E.mark d.1
  /-- The group of a solid piece is not commutative, and it fixes the vertex. -/
  solid {d : V × V} : E.tree.Adj d.1 d.2 → d.1 ∈ E.inner ∪ E.outer → A.col (E.near d) = 1 →
    (∀ x : X, x • E.near d = E.near d → x • d.1 = d.1) ∧
      ∃ x y : X, x • E.near d = E.near d ∧ y • E.near d = E.near d ∧ ¬ Commute x y
  /-- A fibre class at the boundary is that of a vertex in `inner` behind the torus, or its group
  keeps the group of the torus. -/
  fibre {d e : V × V} : E.IsOpposite d e → d.1 ∈ E.outer → A.col (E.near d) = 0 →
    E.near d = E.near e ∧ e.1 ∈ E.inner ∨
      ∀ x : X, x • E.near d = E.near d → stabilizer X (x • d) = stabilizer X d
  /-- A torus of the boundary that no fibre class meets is next to a solid piece. -/
  leaf {d e : V × V} : E.IsOpposite d e → A.col (E.near d) = 2 →
    d.1 ∈ E.outer ∧ E.near d = E.torus d ∧ A.col (E.near e) = 1
  /-- A torus that no fibre class meets is a mark. -/
  bare {d e : V × V} : E.IsOpposite d e → A.col (E.near d) ≠ 0 → A.col (E.near e) ≠ 0 →
    E.torus d = E.torus e ∧ A.col (E.torus d) = 2 ∧
      ∀ x : X, x • E.torus d = E.torus d → stabilizer X (x • d) = stabilizer X d
  /-- The dart of a solid piece. -/
  exists_dart {d e : V × V} : E.IsOpposite d e → A.col (E.near d) = 1 → ∃ l ∈ K, ∃ w : P l,
    Set.range (fun q => A.val l q w) = stabilizer X d ∧ A.op l false w = E.near d ∧
      A.op l true w = E.far A.col d e
  /-- The torus between two fibre classes. -/
  exists_torus {d e : V × V} : E.IsOpposite d e → A.col (E.near d) = 0 → A.col (E.near e) = 0 →
    E.near d ≠ E.near e → ∃ l ∈ K, ∃ w : P l, Set.range (fun q => A.val l q w) = stabilizer X d ∧
      (A.op l false w = E.near d ∧ A.op l true w = E.near e ∨
        A.op l false w = E.near e ∧ A.op l true w = E.near d)
  /-- There are no other pieces of these kinds. -/
  exists_edge {l : Λ} : l ∈ K → ∀ w : P l, ∃ d e, E.IsOpposite d e ∧ E.near d ≠ E.near e ∧
    (A.col (E.near d) = 0 → A.col (E.near e) = 0) ∧
      Set.range (fun q => A.val l q w) = stabilizer X d ∧ A.op l false w = E.near d ∧
        A.op l true w = E.far A.col d e

end UniversalPairing
