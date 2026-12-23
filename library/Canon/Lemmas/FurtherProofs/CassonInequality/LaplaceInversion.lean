import Canon.Lemmas.FurtherProofs.CassonInequality.LaplaceTransform
import Canon.Lemmas.StateIntegral.Kernel
import Mathlib.Analysis.Fourier.Inversion

/-!
# Inversion of the Laplace transform

## Main results

* `FurtherProofs.CassonInequality.exists_norm_apply_zero_le`: a continuous function is bounded by
  its Laplace transform on the imaginary axis.
-/

noncomputable section

open Complex MeasureTheory
open scoped FourierTransform Real

namespace FurtherProofs.CassonInequality

/-- **A function is bounded by its Laplace transform on the imaginary axis**, by inversion of the
Fourier transform. -/
theorem exists_norm_apply_zero_le {a : ℝ} (ha : 0 < a) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (f : ℝ → ℂ) (Q A : ℝ), 0 < Q → Continuous f → LaplaceIntegrable f Q 0 →
      (∀ σ : ℝ, ‖laplace f Q (σ * I)‖ ≤ A * Real.exp (-(a * Q * |σ|))) → ‖f 0‖ ≤ A * B := by
  have hi := StateIntegral.integrable_exp_neg_mul_abs (a := 2 * π * a) (by positivity)
  refine ⟨∫ ξ : ℝ, Real.exp (-(2 * π * a) * |ξ|), integral_nonneg fun _ => (Real.exp_pos _).le,
    fun f Q A hQ hf h0 h => ?_⟩
  have hfi : Integrable f := by simpa [LaplaceIntegrable] using h0
  have e : ∀ ξ : ℝ, 𝓕 f ξ = laplace f Q ((2 * π * ξ / Q : ℝ) * I) := fun ξ => by
    rw [Real.fourier_real_eq_integral_exp_smul, laplace]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have : (Q : ℂ) ≠ 0 := ofReal_ne_zero.2 hQ.ne'
    simp only [smul_eq_mul]
    rw [mul_comm]
    congr 2
    push_cast
    field_simp
  have hb : ∀ ξ : ℝ, ‖𝓕 f ξ‖ ≤ A * Real.exp (-(2 * π * a) * |ξ|) := fun ξ => by
    rw [e]
    refine (h _).trans (le_of_eq ?_)
    rw [abs_div, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos, abs_of_pos hQ]
    congr 2
    field_simp
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by fun_prop) hfi
  have hF : Integrable (𝓕 f) :=
    (hi.const_mul A).mono' hc.aestronglyMeasurable (.of_forall hb)
  rw [← hfi.fourierInv_fourier_eq hF hf.continuousAt, Real.fourierInv_eq, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul A) (.of_forall fun ξ => ?_)
  simpa using hb ξ

end FurtherProofs.CassonInequality

end
