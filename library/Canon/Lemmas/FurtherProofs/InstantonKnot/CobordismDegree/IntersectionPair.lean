/-
The intersection form of closed two-forms with compact support.
-/
import Canon.Manifold.DeRham
import Canon.Manifold.Dolbeault
import Canon.Manifold.Integral

/-!
# The intersection form on forms with compact support

The classes of the closed two-forms with compact support on an oriented four-manifold without
boundary carry the intersection form.  It is described by two spaces of such forms on which it is
definite.

## Main definition

* `FurtherProofs.InstantonKnot.IsIntersectionPair o P N`: two such spaces which make up all
  classes.
-/

open scoped Manifold ContDiff
open Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

/-- The members of `P` and `N` are closed two-forms with compact support on which the intersection
form is positive and negative, and each closed two-form which is exact off a compact set is the sum
of one of each and of an exact form. -/
structure IsIntersectionPair (o : Manifold.Orientation I M)
    (P N : Submodule ℝ ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)) : Prop where
  finite_pos : FiniteDimensional ℝ P
  finite_neg : FiniteDimensional ℝ N
  isSmoothForm α : α ∈ P ⊔ N → IsSmoothForm I α
  extDeriv_eq_zero α : α ∈ P ⊔ N → Manifold.extDeriv I α = 0
  exists_isCompact α : α ∈ P ⊔ N → ∃ K, IsCompact K ∧ ∀ x ∉ K, α x = 0
  pos α : α ∈ P → α ≠ 0 → 0 < integral I o (wedgeForms α α)
  neg α : α ∈ N → α ≠ 0 → integral I o (wedgeForms α α) < 0
  exists_eq θ : IsSmoothForm I θ → Manifold.extDeriv I θ = 0 →
    (∃ K, IsCompact K ∧ ∃ γ, IsSmoothForm I γ ∧ ∀ x ∉ K, θ x = Manifold.extDeriv I γ x) →
      ∃ α ∈ P, ∃ β ∈ N, θ - α - β ∈ exactForms I M 2

end FurtherProofs.InstantonKnot
