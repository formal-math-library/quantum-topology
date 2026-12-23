/-
Two intervals with free ends side by side.
-/
import Canon.Lemmas.FurtherNotions.BVBFV.ArcRestriction
import Canon.Lemmas.FurtherNotions.BVBFV.ProductBasis

/-!
# Two intervals with `𝔹` at all ends

Side by side two such intervals are a gluing along nothing, and both have a residual field of degree
one.

## Main results

* `FurtherNotions.GluedState.nontrivial_residualFields_freeArc`
* `FurtherNotions.GluedState.exists_restriction_freePair`: the restrictions of a field.
-/

open scoped Manifold ContDiff
open Module Set Manifold
open BVBFV IntervalModel QuantisationTheory.BVBFV.DisjointUnion

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.GluedState

/-- The unit interval with the field `𝔹` at both ends. -/
abbrev freeArc : PolarisedManifold 0 :=
  interval ∅

/-- Two of them side by side, glued along nothing. -/
abbrev freePair : BoundaryGluing freeArc freeArc (freeArc.disjointUnion freeArc) :=
  unionGluing freeArc freeArc

/-- The constant function one is a residual field. -/
theorem nontrivial_residualFields_freeArc : Nontrivial (ResidualFields freeArc 1) := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  set x : freeArc.cohomologyA 0 := relativeClass (𝓡∂ 1) unitInterval (𝓡 0) IntervalForms.endsMap
    (IntervalForms.part ∅) 0 (IntervalForms.closedOne rfl)
  have h' : Subsingleton (ResidualFields freeArc (1 - ((0 : ℕ) : ℤ))) := h
  have hp : ((0 : ℕ) : ℤ) = 1 - (1 - ((0 : ℕ) : ℤ)) := by norm_num
  have h1 : (residualA freeArc 0 x).1 ⟨0, hp⟩ = x := Pi.single_eq_same
    (M := fun k : {k : ℕ // (k : ℤ) = 1 - (1 - ((0 : ℕ) : ℤ))} => freeArc.cohomologyA k.1) ⟨0, hp⟩ x
  have hx : x = 0 := h1.symm.trans
    (congrFun (congrArg Prod.fst (h'.elim (residualA freeArc 0 x) 0)) ⟨0, hp⟩)
  refine one_ne_zero ((IntervalForms.bijective_smul_classOne rfl).1 ?_)
  show (1 : ℝ) • x = (0 : ℝ) • x
  rw [hx, smul_zero, smul_zero]

/-- **Fields on the ends of two intervals side by side restrict to the two.** -/
theorem exists_restriction_freePair {s : Set (freeArc.disjointUnion freeArc).N} {t : Set Ends}
    (h₁ : ∀ y, Sum.inl y ∈ s → y ∈ t) (h₂ : ∀ y, Sum.inr y ∈ s → y ∈ t) {q : ℕ}
    (α : formsOn (freeArc.disjointUnion freeArc) s q) :
    ∃ (α₁ : formsOn freeArc t q) (α₂ : formsOn freeArc t q),
      α.1 = pullback (𝓡 0) (𝓡 0) freePair.outer fun
        | Sum.inl y => (show EuclideanSpace ℝ (Fin 0) [⋀^Fin q]→L[ℝ] ℝ from α₁.1 y)
        | Sum.inr y => (show EuclideanSpace ℝ (Fin 0) [⋀^Fin q]→L[ℝ] ℝ from α₂.1 y) := by
  refine ⟨⟨fun y => α.1 (Sum.inl y), isSmoothForm_ends _, fun y hy => α.2.2 _ fun h => hy (h₁ y h)⟩,
    ⟨fun y => α.1 (Sum.inr y), isSmoothForm_ends _, fun y hy => α.2.2 _ fun h => hy (h₂ y h)⟩,
    funext fun y => ContinuousAlternatingMap.ext fun v => ?_⟩
  rcases y with y | y
  · exact congrArg (α.1 (Sum.inl y))
      (funext fun i => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
  · exact congrArg (α.1 (Sum.inr y))
      (funext fun i => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)

end FurtherNotions.GluedState
