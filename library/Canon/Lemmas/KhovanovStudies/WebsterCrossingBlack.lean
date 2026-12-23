import Canon.Lemmas.FoamCategories.Webster.CrossingFinite

/-!
# Black strands at a crossing of red strands

In every block of the bimodule of a crossing a violated diagram has class zero, and two
diagrams that differ by a move through the crossing have one class.

## Main results

* `KhovanovStudies.WebsterCrossingBlack.stackClass_eq_zero`: violated diagrams vanish.
* `KhovanovStudies.WebsterCrossingBlack.stackClass_move`: the moves through a crossing hold.
-/

universe u v

namespace KhovanovStudies.WebsterCrossingBlack

open KLR KLR.WStendhalDiagram FoamCat.Webster

variable {I : Type u} {k : Type v} [Field k] {l : ℕ} {lam : Fin l → I → ℕ}
  {w : Equiv.Perm (Fin l)} {ν : Multiset I} (Q : I → I → MvPolynomial (Fin 2) k)

/-- A stack that has at some height a black strand leftmost has class zero. -/
theorem stackClass_eq_zero {s t : StendhalTriple lam ν}
    {E : List (WStendhalDiagram.Piece lam ν)} (h : IsViolatedStack s E) :
    stackClass w Q (s, E, t) = 0 :=
  (Submodule.Quotient.mk_eq_zero (LocalWQuotient.violatedSubbimodule Q lam w ν)).2
    ⟨_, Submodule.subset_span ⟨s, t, E, h, rfl⟩, rfl⟩

/-- Two stacks that differ by a move through a crossing of red strands have one class. -/
theorem stackClass_move {u E p q : List (WStendhalDiagram.Piece lam ν)}
    {s t : StendhalTriple lam ν} (h : CrossingMove p q) :
    stackClass w Q (s, u ++ p ++ E, t) = stackClass w Q (s, u ++ q ++ E, t) := by
  refine congrArg (BraidingBimodule.mk Q lam w ν) ((Submodule.Quotient.eq _).2 ?_)
  rw [← map_sub]
  exact Submodule.subset_span (Or.inr ⟨u, E, p, q, s, t, h, rfl⟩)

end KhovanovStudies.WebsterCrossingBlack
