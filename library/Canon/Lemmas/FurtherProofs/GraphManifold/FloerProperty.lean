/-
What is known about closed graph manifolds that are no L-spaces.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeSlopes

/-!
# Properties of closed trees that behave like the lack of an L-space

The closed graph manifolds that are no L-spaces are found by recursion over the trees of pieces.
The recursion uses the facts of Heegaard Floer homology that are collected here.

## Main definitions

* `GraphManifold.fillingSlopes`: the slopes along which a rooted tree has to be filled.
* `GraphManifold.IsFloerProperty`: the laws of the recursion.
-/

open Set
open scoped OnePoint

noncomputable section

namespace FurtherProofs.GraphManifold

/-- The slopes along which the boundary torus of the manifolds of the rooted tree `c` has to be
filled to get closed manifolds with the property `P`. -/
def fillingSlopes (P : ClosedCode → Prop) (c : Code) : Set (OnePoint ℝ) :=
  {x | ∃ B : Gluing, B.toGL • x = ((0 : ℝ) : OnePoint ℝ) ∧ P ⟨c, B, .solid⟩}

/-- What is known about closed graph manifolds that are no L-spaces, as a property `P` of closed
trees.  The rooted trees with `IsThin` are those whose manifolds look like solid tori in Heegaard
Floer homology. -/
structure IsFloerProperty (P : ClosedCode → Prop) (IsThin : Code → Prop) : Prop where
  symm {A : Gluing} {s t : Code} : P ⟨s, A, t⟩ → P ⟨t, A.symm, s⟩
  rotate {A B C : Gluing} {r s t : Code} : P ⟨.node A s B t, C, r⟩ → P ⟨.node B t C r, A, s⟩
  swap {A B C : Gluing} {r s t : Code} : P ⟨.node A s B t, C, r⟩ → P ⟨.node B t A s, C, r⟩
  /-- The four subtrees at two nodes with common fibre may be distributed in another way. -/
  exchange {A B C D : Gluing} {q r s t : Code} :
    P ⟨.node A s B t, fibreGluing, .node C r D q⟩ → P ⟨.node A s C r, fibreGluing, .node B t D q⟩
  /-- Lens spaces. -/
  lens (A : Gluing) : P ⟨.solid, A, .solid⟩ ↔ A.1 1 0 = 0
  /-- Seifert manifolds with at most three exceptional fibres. -/
  small {A B C : Gluing} (hA : 2 ≤ |A.1 0 0|) (hB : 2 ≤ |B.1 0 0|) (hC : C.1 0 0 ≠ 0) :
    P ⟨.node A .solid B .solid, C, .solid⟩ ↔
      (⟨.node A .solid B .solid, C, .solid⟩ : ClosedCode).HasSlopes
  /-- The filling along the rational longitude has infinite first homology. -/
  longitude_mem {c : Code} (hc : c.IsReduced) (h : c ≠ .solid) : c.longitude ∈ fillingSlopes P c
  /-- The slopes with L-spaces form an interval. -/
  eq_singleton {c : Code} (hc : c.IsReduced) (h : c ≠ .solid) {x : OnePoint ℝ}
    (hx : x ∈ fillingSlopes P c) (hx' : x ∉ closure (fillingSlopes P c \ {x})) :
    fillingSlopes P c = {x}
  /-- The gluing theorem for a pair of pants times the circle with two solid tori. -/
  glue {A B C : Gluing} {s : Code} (hs : s.IsReduced) (hs' : s ≠ .solid) (hs'' : ¬ IsThin s)
    (ht : (Code.node B .solid C .solid).IsReduced) (ht' : ¬ IsThin (.node B .solid C .solid)) :
    P ⟨s, A, .node B .solid C .solid⟩ ↔ ∃ x ∈ closure (fillingSlopes P s),
      A.toGL • x ∈ closure (fillingSlopes P (.node B .solid C .solid))
  /-- Thin trees behave like solid tori. -/
  thin {A B C : Gluing} {s : Code} (hs : s.IsReduced) (hs' : s ≠ .solid) (hs'' : IsThin s)
    (ht : (Code.node B .solid C .solid).IsReduced) :
    P ⟨s, A, .node B .solid C .solid⟩ ↔
      A.toGL • s.longitude ∈ fillingSlopes P (.node B .solid C .solid)
  fillingSlopes_thin {s : Code} (hs : s.IsReduced) (hs' : s ≠ .solid) (hs'' : IsThin s) :
    fillingSlopes P s = {s.longitude}

end FurtherProofs.GraphManifold
