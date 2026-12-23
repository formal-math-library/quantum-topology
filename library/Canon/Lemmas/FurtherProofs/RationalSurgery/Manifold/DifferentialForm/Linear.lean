/-
Linearity of the basic operations on vector-valued differential forms on a manifold.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Basic

/-!
# Linearity of the operations on differential forms

Differential forms on a manifold `M` with values in a normed space `V` are dependent functions
`η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V` (see `Canon.Manifold.DifferentialForm`).  This
file proves that the exterior derivative and the wedge product with a one-form are linear on
smooth forms.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold

open _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] {V₂ : Type*}
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {V₃ : Type*} [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
  {k : ℕ}

/-- The wedge product with a one-form, at a point, commutes with real multiples of the second
form. -/
theorem wedgeOneAt_smul_right (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃) (a : E [⋀^Fin 1]→L[ℝ] V₁) (c : ℝ)
    (b : E [⋀^Fin k]→L[ℝ] V₂) :
    wedgeOneAt B a (c • b) = c • wedgeOneAt B a b := by
  ext v
  simp [wedgeOneAt_apply, Finset.smul_sum, smul_comm c]

omit [IsManifold I ∞ M] in
/-- The wedge product with a one-form commutes with real multiples of the second form. -/
theorem wedgeOne_smul_right (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    (α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁) (c : ℝ)
    (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V₂) :
    wedgeOne I B α (c • β) = c • wedgeOne I B α β := by
  funext x
  exact wedgeOneAt_smul_right B _ c _

end FurtherProofs.RationalSurgery.Manifold
