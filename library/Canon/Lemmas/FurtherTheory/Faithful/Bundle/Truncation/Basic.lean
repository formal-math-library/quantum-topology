/-
First lemmas: truncation of loops.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.FourierLoop
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Truncation of loops: first lemmas
-/

open Finset MeasureTheory
open scoped ContDiff Real

noncomputable section

namespace FurtherTheory.Faithful.Wiener

/-- The Fourier series of a continuous function on the unit interval with equal values at the ends
and absolutely summable coefficients. -/
theorem hasSum_coef_complex {f : ℝ → ℂ} (hf : Continuous f) (h1 : f 1 = f 0)
    (hs : Summable fun k => ‖coef f k‖) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun k => char k θ • coef f k) (f θ) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let F : C(AddCircle (1 : ℝ), ℂ) := ⟨AddCircle.liftIco 1 0 f,
    AddCircle.liftIco_continuous (by rw [zero_add, h1]) hf.continuousOn⟩
  have hc : ∀ k, fourierCoeff F k = coef f k := fun k => by
    change fourierCoeff (AddCircle.liftIco 1 0 f) k = _
    rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral, coef, zero_add, sub_zero, one_div,
      inv_one, one_smul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [fourier_coe_apply, char]
    congr 2
    push_cast
    ring
  have key : ∀ θ ∈ Set.Ico (0 : ℝ) 1, HasSum (fun k => char k θ • coef f k) (f θ) := fun θ hθ => by
    have h := has_pointwise_sum_fourier_series_of_summable (f := F)
      ((funext hc : fourierCoeff F = coef f) ▸ hs.of_norm) (θ : AddCircle (1 : ℝ))
    rw [show F θ = f θ from AddCircle.liftIco_zero_coe_apply hθ] at h
    refine h.congr_fun fun k => ?_
    rw [hc, fourier_coe_apply, smul_eq_mul, smul_eq_mul, mul_comm, char]
    congr 2
    push_cast
    ring
  rcases hθ.2.eq_or_lt with rfl | h
  · have h0 : ∀ k, char k 1 = char k 0 := fun k => by simpa using char_add_one k 0
    simpa only [h0, h1] using key 0 (by simp)
  · exact key θ ⟨hθ.1, h⟩

end FurtherTheory.Faithful.Wiener
