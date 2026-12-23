/-
A profile of the perturbation of a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Perturbation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A profile of the perturbation

## Main results

* `FurtherProofs.PropertyP.exists_isLoopProfile`: a small profile which is not positive.
-/

open scoped ContDiff
open Set Real

noncomputable section

namespace FurtherProofs.PropertyP

theorem expNegInvGlue_le_one (x : ℝ) : expNegInvGlue x ≤ 1 := by
  rcases le_or_gt x 0 with h | h
  · rw [expNegInvGlue.zero_of_nonpos h]
    exact zero_le_one
  · rw [expNegInvGlue, if_neg h.not_ge]
    exact exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 h.le))

/-- The mean of a cut-off. -/
theorem integral_expNegInvGlue_mem {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∃ t ∈ Icc (0 : ℝ) 1, 0 < f t) :
    ∫ t in (0 : ℝ)..1, expNegInvGlue (f t) ∈ Ioc (0 : ℝ) 1 := by
  have hc : Continuous fun t => expNegInvGlue (f t) :=
    (expNegInvGlue.contDiff (n := 0)).continuous.comp hf
  obtain ⟨t, ht, h⟩ := h
  refine ⟨intervalIntegral.integral_pos zero_lt_one hc.continuousOn
    (fun t _ => expNegInvGlue.nonneg _) ⟨t, ht, expNegInvGlue.pos_of_pos h⟩, ?_⟩
  refine (intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable 0 1) fun t _ => expNegInvGlue_le_one _).trans_eq ?_
  simp

/-- **There is a small profile which is not positive.** -/
theorem exists_isLoopProfile : ∃ κ, IsLoopProfile κ ∧ IsSmallProfile κ ∧
    ∀ k t r, κ k t r ∈ Icc (-1) 0 := by
  set a : Fin 2 → ℝ → ℝ := fun k t => ![1, -1] k * sin (2 * π * t) with ha
  set b : ℝ → ℝ := fun r => -cos (2 * π * r) with hb
  have hac : ∀ k, ContDiff ℝ ∞ (a k) := fun k => by fun_prop
  have hbc : ContDiff ℝ ∞ b := by fun_prop
  refine ⟨fun k t r => -(expNegInvGlue (a k t) * expNegInvGlue (b r)), ⟨fun k => ?_,
    fun k t r => ?_, fun k t r => ?_, fun k t r hr => ?_, fun t r ht => ?_, fun t r ht => ?_⟩,
      fun k => ?_, fun k t r => ⟨?_, ?_⟩⟩
  · exact ((expNegInvGlue.contDiff.comp ((hac k).comp contDiff_fst)).mul
      (expNegInvGlue.contDiff.comp (hbc.comp contDiff_snd))).neg
  · simp only [ha]
    rw [mul_add, mul_one, sin_add_two_pi]
  · simp only [hb]
    rw [mul_add, mul_one, cos_add_two_pi]
  · obtain ⟨h1, h2⟩ := abs_le.1 hr
    have h3 : 0 ≤ cos (2 * π * r) := cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith [pi_pos])
      (by nlinarith [pi_pos])
    rw [expNegInvGlue.zero_of_nonpos (neg_nonpos.2 h3), mul_zero, neg_zero]
  · have h1 : sin (2 * π * t) ≤ 0 := by
      rw [← sin_sub_two_pi]
      exact sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [pi_pos, ht.2])
        (by nlinarith [pi_pos, ht.1])
    rw [expNegInvGlue.zero_of_nonpos (by simpa [ha] using h1), zero_mul, neg_zero]
  · have h1 : 0 ≤ sin (2 * π * t) := sin_nonneg_of_nonneg_of_le_pi
      (by nlinarith [pi_pos, ht.1]) (by nlinarith [pi_pos, ht.2])
    rw [expNegInvGlue.zero_of_nonpos (by simpa [ha] using h1), zero_mul, neg_zero]
  · have h1 := integral_expNegInvGlue_mem (hac k).continuous (by
      fin_cases k
      · refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
        have h : 2 * π * (1 / 4) = π / 2 := by ring
        show 0 < 1 * sin (2 * π * (1 / 4))
        rw [h, sin_pi_div_two, one_mul]
        exact one_pos
      · refine ⟨3 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
        have h : 2 * π * (3 / 4) = π / 2 + π := by ring
        show 0 < -1 * sin (2 * π * (3 / 4))
        rw [h, sin_add_pi, sin_pi_div_two, neg_one_mul, neg_neg]
        exact one_pos)
    have h2 := integral_expNegInvGlue_mem (f := fun r => b (1 / 5 + r)) (hbc.continuous.comp
      (continuous_const.add continuous_id)) (by
        refine ⟨3 / 10, ⟨by norm_num, by norm_num⟩, ?_⟩
        have h : 2 * π * (1 / 5 + 3 / 10) = π := by ring
        show 0 < -cos (2 * π * (1 / 5 + 3 / 10))
        rw [h, cos_pi, neg_neg]
        exact one_pos)
    have h3 : ∫ t in (0 : ℝ)..1, loopWeight (fun k t r => -(expNegInvGlue (a k t) *
        expNegInvGlue (b r))) k t = -((∫ t in (0 : ℝ)..1, expNegInvGlue (a k t)) *
          ∫ r in (0 : ℝ)..1, expNegInvGlue (b (1 / 5 + r))) := by
      simp only [loopWeight, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_mul_const]
    rw [h3, abs_neg, abs_of_pos (mul_pos h1.1 h2.1)]
    exact ⟨mul_pos h1.1 h2.1, (mul_le_one₀ h1.2 h2.1.le h2.2).trans_lt one_lt_two⟩
  · exact neg_le_neg (mul_le_one₀ (expNegInvGlue_le_one _) (expNegInvGlue.nonneg _)
      (expNegInvGlue_le_one _))
  · exact neg_nonpos.2 (mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))

end FurtherProofs.PropertyP
