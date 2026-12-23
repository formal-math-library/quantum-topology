/-
The standard saddle with a bump has a critical zero only where the added terms vanish.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Band

/-!
# A saddle with a bump

Adding to the standard saddle a constant and a multiple of the bump, of one sign, moves its only
critical point off the zero set, unless both vanish. The weight of the bump has the sign of the
    height.

## Main results

* `HandleCalculus.Gamma4.saddleWeight_pos`, `HandleCalculus.Gamma4.saddleWeight_neg`
* `HandleCalculus.Gamma4.eq_zero_of_critical_saddle`
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace HandleCalculus.Gamma4

/-- The weight is positive above height zero. -/
theorem saddleWeight_pos {t : ℝ} (h : 0 < t) : 0 < saddleWeight t :=
  (saddleWeight_zero ▸ monotone_saddleWeight h.le).lt_of_ne fun e =>
    h.ne' (saddleWeight_eq_zero_iff.1 e.symm)

/-- The weight is negative below height zero. -/
theorem saddleWeight_neg {t : ℝ} (h : t < 0) : saddleWeight t < 0 :=
  (saddleWeight_zero ▸ monotone_saddleWeight h.le).lt_of_ne fun e =>
    h.ne (saddleWeight_eq_zero_iff.1 e)

/-- The differential of the saddle. -/
theorem fderiv_saddleForm (w v : ℂ) :
    fderiv ℝ saddleForm w v = 2 * w.im * v.im - 2 * w.re * v.re := by
  have h := ((Complex.imCLM.hasFDerivAt (x := w)).pow 2).fun_sub
    ((Complex.reCLM.hasFDerivAt (x := w)).pow 2)
  rw [show fderiv ℝ saddleForm w = _ from h.fderiv]
  simp

/-- The differential of the bump is a non-positive multiple of the radial one. -/
theorem exists_fderiv_saddleBump (w : ℂ) : ∃ k ≤ (0 : ℝ), ∀ v,
    fderiv ℝ saddleBump w v = k * (2 * w.re * v.re + 2 * w.im * v.im) := by
  set u := 4 / 3 * (1 - ‖w‖ ^ 2)
  have hst := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) u).hasDerivAt
  have hd : 0 ≤ deriv Real.smoothTransition u := Real.smoothTransition.monotone.deriv_nonneg
  have h := hst.comp_hasFDerivAt w (((hasFDerivAt_id w).norm_sq.const_sub 1).const_mul (4 / 3 : ℝ))
  refine ⟨-(4 / 3) * deriv Real.smoothTransition u, by linarith, fun v => ?_⟩
  rw [show fderiv ℝ saddleBump w = _ from h.fderiv]
  simp [Complex.inner, u]
  ring

/-- **The only critical zero of a saddle with added terms of one sign.** -/
theorem eq_zero_of_critical_saddle {α β : ℝ} (hαβ : 0 ≤ α * β) {w : ℂ}
    (h0 : saddleForm w + α + β * saddleBump w = 0)
    (hd : ∀ v, fderiv ℝ saddleForm w v + β * fderiv ℝ saddleBump w v = 0) :
    w = 0 ∧ α + β = 0 := by
  obtain ⟨k, hk, hb⟩ := exists_fderiv_saddleBump w
  have h1 := hd 1
  have hI := hd Complex.I
  simp only [fderiv_saddleForm, hb, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero, zero_add, zero_sub, sub_zero] at h1 hI
  have hbw := (saddleBump_mem_Icc w).1
  simp only [saddleForm] at h0
  by_cases hre : w.re = 0
  · by_cases him : w.im = 0
    · obtain rfl : w = 0 := Complex.ext hre him
      rw [saddleBump_eq_one (by simp)] at h0
      exact ⟨rfl, by simpa using h0⟩
    · exfalso
      have hβk : β * k = -1 := mul_right_cancel₀ (mul_ne_zero two_ne_zero him) (by linarith)
      have hβ : 0 < β := by nlinarith
      have hα : 0 ≤ α := nonneg_of_mul_nonneg_left hαβ hβ
      have := mul_pos hβ (mul_self_pos.2 hβ.ne')
      nlinarith [mul_self_pos.2 him, mul_nonneg hβ.le hbw]
  · exfalso
    have hβk : β * k = 1 := mul_right_cancel₀ (mul_ne_zero two_ne_zero hre) (by linarith)
    have hβ : β < 0 := by nlinarith
    have hα : α ≤ 0 := by nlinarith
    have him : w.im = 0 := by
      have : β * (k * (2 * w.im)) = 2 * w.im := by rw [← mul_assoc, hβk, one_mul]
      linarith
    rw [him] at h0
    nlinarith [mul_self_pos.2 hre, mul_nonpos_of_nonpos_of_nonneg hβ.le hbw]

end HandleCalculus.Gamma4

end
