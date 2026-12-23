/-
The growth of the quantum dilogarithm with a real parameter along any line.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.FaddeevInversion
import Canon.Lemmas.FurtherTheorems.StateIntegral.TurnedConvergence

/-!
# State integrals with a real parameter

For real `b` all zeros and poles of the quantum dilogarithm lie on the imaginary axis, so its growth
to the right is the same along all lines.

## Main results

* `Supplements.StateIntegral.of_integrable_turnedIntegrand`: a necessary condition for absolute
  convergence over any line, also above the poles and with the ends turned down.
-/

noncomputable section

open Complex MeasureTheory Set

open scoped Real

namespace Supplements.StateIntegral

variable {A : ℝ} {B : ℕ} {ω : ℂ} {b ε δ κ : ℝ}

/-- The growth of the quantum dilogarithm with a real parameter to the right. -/
theorem exists_abs_log_norm_faddeevPhiC_ofReal_le (hb : 0 < b) (κ : ℝ) : ∃ C : ℝ, ∀ x : ℂ,
    1 ≤ x.re → |x.im| ≤ κ * x.re → faddeevPhiC b x ≠ 0 ∧
      |Real.log ‖faddeevPhiC b x‖ + 2 * π * x.re * x.im| ≤ C := by
  have hw : 0 < (b + b⁻¹) / 4 := by positivity
  have h₁ : |κ| * |(b : ℂ).im| < (b : ℂ).re := by simpa
  have h₂ : (b + b⁻¹) / 4 + |κ| * |((b : ℂ) + (b : ℂ)⁻¹).im / 2| <
      ((b : ℂ) + (b : ℂ)⁻¹).re / 2 := by
    rw [← ofReal_inv, ← ofReal_add, ofReal_im, ofReal_re]
    simp only [zero_div, abs_zero, mul_zero, add_zero]
    linarith
  obtain ⟨C, hC⟩ := exists_abs_log_norm_faddeevPhiC_le (b := b) (by simpa) (abs_nonneg κ) h₁ h₂
  replace hC := hC.self_of_nhds
  have hx' {x : ℂ} (hx : 1 ≤ |x.re|) (h : x.im ≤ κ * |x.re|) :
      x.im ≤ (b + b⁻¹) / 4 + |κ| * |x.re| :=
    h.trans ((mul_le_mul_of_nonneg_right (le_abs_self κ) (abs_nonneg _)).trans (by linarith))
  refine ⟨C, fun x hx h => ?_⟩
  have hx₀ : 0 ≤ x.re := zero_le_one.trans hx
  rcases le_total 0 x.im with h₀ | h₀
  · have h₃ : x.im ≤ (b + b⁻¹) / 4 + |κ| * |x.re| := hx' (hx.trans (le_abs_self _)) (by
      rw [abs_of_nonneg hx₀]
      exact (le_abs_self _).trans h)
    have := hC x h₀ h₃
    rw [max_eq_left hx₀] at this
    exact ⟨faddeevPhiC_ne_zero (by simpa) (abs_nonneg κ) h₁ h₂ h₀ h₃, this⟩
  · have h₀' : 0 ≤ (-x).im := by simpa
    have h₃ : (-x).im ≤ (b + b⁻¹) / 4 + |κ| * |(-x).re| := hx' (by
      rw [neg_re, abs_neg]
      exact hx.trans (le_abs_self _)) (by
      rw [neg_re, neg_im, abs_neg, abs_of_nonneg hx₀]
      exact (neg_le_abs _).trans h)
    have h₄ := hC (-x) h₀' h₃
    rw [neg_re, max_eq_right (neg_nonpos.2 hx₀), mul_zero, zero_mul, add_zero] at h₄
    have h₅ := faddeevPhiC_ne_zero (b := b) (by simpa) (abs_nonneg κ) h₁ h₂ h₀' h₃
    have h₆ := FurtherTheorems.StateIntegral.inv_faddeevPhiC (b := b) (by simpa) x
    have h₇ : ‖exp (π * I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12) * exp (π * I * x ^ 2)‖ =
        Real.exp (-(2 * π * x.re * x.im)) := by
      rw [norm_mul, norm_exp, norm_exp, ← Real.exp_add]
      congr 1
      rw [show (π : ℂ) * I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12 =
        (π * (b ^ 2 + (b ^ 2)⁻¹) / 12 : ℝ) * I by push_cast; ring,
        show (π : ℂ) * I * x ^ 2 = (π : ℝ) * (I * (x * x)) by ring, re_ofReal_mul, re_ofReal_mul,
        I_mul_re, I_re, mul_im]
      ring
    have h₈ : faddeevPhiC b x ≠ 0 := fun h => by
      rw [h, inv_zero, eq_comm, mul_eq_zero, inv_eq_zero] at h₆
      exact h₆.elim h₅ (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _))
    refine ⟨h₈, ?_⟩
    have h₉ := congrArg (fun z : ℂ => Real.log ‖z‖) h₆
    simp only [norm_inv, norm_mul (faddeevPhiC b (-x)), h₇] at h₉
    rw [Real.log_inv, Real.log_mul (norm_ne_zero_iff.2 h₅) (inv_ne_zero (Real.exp_ne_zero _)),
      Real.log_inv, Real.log_exp] at h₉
    rw [show Real.log ‖faddeevPhiC b x‖ + 2 * π * x.re * x.im = -Real.log ‖faddeevPhiC b (-x)‖ by
      linarith, abs_neg]
    exact h₄

/-- **A necessary condition for absolute convergence** over any line whose ends are turned up or
down, for a real parameter. -/
theorem of_integrable_turnedIntegrand (hb : 0 < b) (h : Integrable (turnedIntegrand A B b ω ε δ)) :
    (A - B) * δ < 0 ∨ (A - B) * δ = 0 ∧ (A - B) * ε + ω.re - δ * ω.im < 0 := by
  obtain ⟨C, hC⟩ := exists_abs_log_norm_faddeevPhiC_ofReal_le hb (|ε| + |δ|)
  have key (t : ℝ) (ht : 1 ≤ t) : Real.exp (2 * π * ((A - B) * δ) * t ^ 2 +
      2 * π * ((A - B) * ε + ω.re - δ * ω.im) * t) ≤
        Real.exp (B * C + 2 * π * (ω.im * ε)) * ‖turnedIntegrand A B b ω ε δ t‖ := by
    have ht₀ : 0 < t := zero_lt_one.trans_le ht
    set x : ℂ := t + (ε + δ * |t|) * I with hx
    have hre : x.re = t := by simp [hx]
    have him : x.im = ε + δ * t := by simp [hx, abs_of_pos ht₀]
    obtain ⟨h₁, h₂⟩ := hC x (by rwa [hre]) (by
      rw [hre, him]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos ht₀, add_mul]
      exact add_le_add (le_mul_of_one_le_right (abs_nonneg ε) ht) le_rfl)
    have h₃ : (-(π * I * A * x ^ 2) + 2 * π * ω * x).re =
        2 * π * (A * t * x.im + ω.re * t - ω.im * x.im) := by
      rw [show -(π * I * A * x ^ 2) + 2 * π * ω * x =
        ((-(π * A) : ℝ) : ℂ) * (I * (x * x)) + ((2 * π : ℝ) : ℂ) * (ω * x) by push_cast; ring,
        add_re, re_ofReal_mul, re_ofReal_mul, I_mul_re, mul_im, mul_re, hre]
      ring
    have h₄ : 1 ≤ ‖1 + δ * (t.sign : ℂ) * I‖ := by
      refine le_trans ?_ (abs_re_le_norm _)
      simp
    have h₅ : ‖turnedIntegrand A B b ω ε δ t‖ = Real.exp (B * Real.log ‖faddeevPhiC b x‖) *
        ‖1 + δ * (t.sign : ℂ) * I‖ *
          Real.exp (2 * π * (A * t * x.im + ω.re * t - ω.im * x.im)) := by
      rw [mul_comm (B : ℝ), Real.exp_mul, Real.exp_log (norm_pos_iff.2 h₁), Real.rpow_natCast,
        ← norm_pow, ← h₃, ← norm_exp, ← norm_mul, ← norm_mul]
      rfl
    rw [hre] at h₂
    have h₆ := mul_le_mul_of_nonneg_left (abs_le.1 h₂).1 B.cast_nonneg (α := ℝ)
    rw [h₅]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (Real.exp_pos _).le h₄) (Real.exp_pos _).le) (Real.exp_pos _).le)
    rw [← Real.exp_add, ← Real.exp_add, him]
    rw [him] at h₆
    exact Real.exp_le_exp.2 (by linarith)
  have h₁ : IntegrableOn (fun t => Real.exp (2 * π * ((A - B) * δ) * t ^ 2 +
      2 * π * ((A - B) * ε + ω.re - δ * ω.im) * t)) (Ioi 0) := by
    have hc : Continuous fun t => Real.exp (2 * π * ((A - B) * δ) * t ^ 2 +
      2 * π * ((A - B) * ε + ω.re - δ * ω.im) * t) := by fun_prop
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine .union (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
    refine (h.norm.integrableOn.const_mul (Real.exp (B * C + 2 * π * (ω.im * ε)))).mono'
      hc.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact key t (le_of_lt ht)
  have hneg (x : ℝ) : 2 * π * x < 0 ↔ x < 0 := smul_neg_iff_of_pos_left Real.two_pi_pos
  rwa [integrableOn_exp_quadratic_iff, hneg, hneg, mul_eq_zero_iff_left Real.two_pi_pos.ne'] at h₁

end Supplements.StateIntegral

end
