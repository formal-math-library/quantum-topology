/-
The form `d ∂̄ log (1 + |z|²)` on the plane.
-/
import Canon.Lemmas.Links3.Complex.DDbar

/-!
# The Fubini–Study form on the affine line

* `Published3.extDeriv_dolbeault_fubiniStudy`: the values of `-d ∂̄ log (1 + |z|²)`.
-/

open Complex
open scoped Manifold ContDiff

noncomputable section

namespace Published3

/-- The value of `-d ∂̄ log (1 + |z|²)` on the vectors `1` and `i`. -/
theorem extDeriv_dolbeault_fubiniStudy (z : ℂ) :
    Manifold.extDeriv 𝓘(ℝ, ℂ) (Manifold.dolbeault
        (functionForm fun y : ℂ => ((-Real.log (1 + ‖y‖ ^ 2) : ℝ) : ℂ))) z ![(1 : ℂ), I] =
      2 * I / (1 + ‖z‖ ^ 2) ^ 2 := by
  have hN : ∀ w : ℂ, HasFDerivAt (fun w : ℂ => 1 + ‖w‖ ^ 2) (2 • innerSL ℝ w) w := fun w =>
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_add 1
  have h0 : ∀ w : ℂ, 1 + ‖w‖ ^ 2 ≠ 0 := fun w => by positivity
  have hf : ContDiff ℝ 2 fun y : ℂ => ((-Real.log (1 + ‖y‖ ^ 2) : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp ((contDiff_const.add (contDiff_norm_sq ℝ)).log h0).neg
  have h1 : ∀ w u : ℂ, fderiv ℝ (fun y : ℂ => ((-Real.log (1 + ‖y‖ ^ 2) : ℝ) : ℂ)) w u =
      ((-((1 + ‖w‖ ^ 2)⁻¹ * (2 * inner ℝ w u)) : ℝ) : ℂ) := fun w u => by
    refine (congrArg (fun D : ℂ →L[ℝ] ℂ => D u)
      (ofRealCLM.hasFDerivAt.comp w ((hN w).log (h0 w)).neg).fderiv).trans ?_
    simp
    ring
  have h2 : ∀ u : ℂ,
      fderiv ℝ (fun w => fderiv ℝ (fun y : ℂ => ((-Real.log (1 + ‖y‖ ^ 2) : ℝ) : ℂ)) w u) z u =
        ((-(2 * inner ℝ u u) * (1 + ‖z‖ ^ 2)⁻¹ +
          (2 * inner ℝ z u) ^ 2 * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) := by
    intro u
    have h3 : HasFDerivAt (fun w : ℂ => (inner ℝ w u : ℝ)) (innerSL ℝ u) z := by
      simpa [real_inner_comm] using (innerSL ℝ u).hasFDerivAt (x := z)
    have h4 := (hasDerivAt_inv (h0 z)).comp_hasFDerivAt z (hN z)
    rw [funext fun w => h1 w u]
    refine (congrArg (fun D : ℂ →L[ℝ] ℂ => D u)
      (ofRealCLM.hasFDerivAt.comp z (h4.mul (h3.const_mul 2)).neg).fderiv).trans ?_
    simp
    ring
  refine (extDeriv_dolbeault_plane hf).trans ?_
  rw [h2, h2, ← ofReal_add]
  have h5 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    ring
  have h6 : -(2 * inner ℝ (1 : ℂ) 1) * (1 + ‖z‖ ^ 2)⁻¹ +
      (2 * inner ℝ z 1) ^ 2 * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ + (-(2 * inner ℝ I I) * (1 + ‖z‖ ^ 2)⁻¹ +
      (2 * inner ℝ z I) ^ 2 * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹) = -4 / (1 + ‖z‖ ^ 2) ^ 2 := by
    have h7 := h0 z
    have h8 : inner ℝ z (1 : ℂ) = z.re := by simp [Complex.inner]
    have h9 : inner ℝ z I = z.im := by simp [Complex.inner]
    rw [h8, h9, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_one, norm_I]
    field_simp
    rw [h5]
    ring
  rw [h6]
  push_cast
  ring

end Published3
