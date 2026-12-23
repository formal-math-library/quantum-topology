/-
Lemmas only: derivatives of the gauge and of the slope between two copies of a sheet.
-/
import Canon.Lemmas.FloerLinks.Detection.Doubled.Gauge
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Derivatives between two copies of a sheet

In the imaginary part the gauge falls away from the middle with a derivative that vanishes just
there, and the slope climbs with positive derivative.  Both derivatives are continuous, and from a
distance to the middle on the size of the slope is at least that at this distance.

## Main results

* `FloerLinks.Detection.exists_hasDerivAt_doubledGauge`
* `FloerLinks.Detection.exists_hasDerivAt_doubledSlope`
* `FloerLinks.Detection.continuousAt_deriv_doubled`
* `FloerLinks.Detection.le_abs_doubledSlope`
-/

open Set

noncomputable section

namespace FloerLinks.Detection

variable {δ f : ℝ}

/-- The derivative of the gauge has the sign opposite to the imaginary part. -/
theorem exists_hasDerivAt_doubledGauge (hδ : δ ^ 2 ≤ 1) (hf : |f| < |δ|) :
    ∃ k : ℝ, 0 < k ∧ HasDerivAt (doubledGauge δ) (-(k * f)) f := by
  have hlt : f ^ 2 < δ ^ 2 := sq_lt_sq.2 hf
  have hpos : 0 < 1 - f ^ 2 := by linarith
  set r := doubledEnd δ
  set c := √(1 - f ^ 2)
  have hc : 0 < c := Real.sqrt_pos.2 hpos
  have hcr : r < c := doubledEnd_lt_sqrt hδ hf
  have hc1 : c ≤ 1 := Real.sqrt_le_one.2 (by linarith [sq_nonneg f])
  have hr0 : 0 ≤ r := doubledEnd_nonneg δ
  have hD : 0 < (1 - r) ^ 2 + 2 * r * (1 - c) :=
    add_pos_of_pos_of_nonneg (pow_pos (by linarith) 2)
      (mul_nonneg (by linarith) (by linarith))
  have hsq : HasDerivAt (fun t : ℝ => √(1 - t ^ 2)) (-f / c) f := by
    refine (((hasDerivAt_pow 2 f).const_sub 1).sqrt hpos.ne').congr_deriv ?_
    simp [c]
    field_simp
  refine ⟨(8 * (c - r) * ((1 - r) ^ 2 + 2 * r * (1 - c)) + 8 * r * (c - r) ^ 2) /
    (((1 - r) ^ 2 + 2 * r * (1 - c)) ^ 2 * c), ?_, ?_⟩
  · have := sub_pos.2 hcr
    positivity
  refine ((((hsq.sub_const r).pow 2).const_mul 4).div
    (((hsq.const_sub 1).const_mul (2 * r)).const_add ((1 - r) ^ 2)) hD.ne').congr_deriv ?_
  simp only [Pi.pow_apply]
  rw [show √(1 - f ^ 2) = c from rfl]
  clear_value c r
  have := hD.ne'
  have := hc.ne'
  field_simp
  ring

/-- The derivative of the slope is positive. -/
theorem exists_hasDerivAt_doubledSlope (hδ : δ ^ 2 ≤ 1) (hf : |f| < |δ|) :
    ∃ k : ℝ, 0 < k ∧ HasDerivAt (doubledSlope δ) k f := by
  have hlt : f ^ 2 < δ ^ 2 := sq_lt_sq.2 hf
  have hpos : 0 < 1 - f ^ 2 := by linarith
  set r := doubledEnd δ
  set c := √(1 - f ^ 2)
  have hc : 0 < c := Real.sqrt_pos.2 hpos
  have hcr : 0 < c - r := sub_pos.2 (doubledEnd_lt_sqrt hδ hf)
  have hsq : HasDerivAt (fun t : ℝ => √(1 - t ^ 2)) (-f / c) f := by
    refine (((hasDerivAt_pow 2 f).const_sub 1).sqrt hpos.ne').congr_deriv ?_
    simp [c]
    field_simp
  refine ⟨(2 * (c - r) + 2 * f ^ 2 / c) / (2 * (c - r)) ^ 2, by positivity, ?_⟩
  refine ((hasDerivAt_id' f).div ((hsq.sub_const r).const_mul 2) (by positivity)).congr_deriv ?_
  rw [show √(1 - f ^ 2) = c from rfl]
  clear_value c r
  have := hcr.ne'
  have := hc.ne'
  field_simp
  ring

/-- Between the copies the derivatives of the gauge and of the slope are continuous. -/
theorem continuousAt_deriv_doubled (hδ₀ : δ ≠ 0) (hδ : δ ^ 2 ≤ 1) (hf : |f| < |δ|) :
    ContinuousAt (deriv (doubledGauge δ)) f ∧ ContinuousAt (deriv (doubledSlope δ)) f := by
  have hopen : IsOpen {x : ℝ | |x| < |δ|} := isOpen_lt continuous_abs continuous_const
  have hs : ContDiffOn ℝ 1 (fun x : ℝ => √(1 - x ^ 2)) {x | |x| < |δ|} :=
    (contDiffOn_const.sub (contDiffOn_id.pow 2)).sqrt fun x (hx : |x| < |δ|) =>
      (sub_pos.2 ((sq_lt_sq.2 hx).trans_le hδ)).ne'
  have hden : ∀ x : ℝ, |x| < |δ| →
      (1 - doubledEnd δ) ^ 2 + 2 * doubledEnd δ * (1 - √(1 - x ^ 2)) ≠ 0 := fun x _ => by
    have h₁ := sq_pos_of_pos (sub_pos.2 (doubledEnd_lt_one hδ₀))
    have h₂ : √(1 - x ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by linarith [sq_nonneg x])
    have := mul_nonneg (mul_nonneg two_pos.le (doubledEnd_nonneg δ)) (sub_nonneg.2 h₂)
    linarith
  have hsl : ∀ x : ℝ, |x| < |δ| → 2 * (√(1 - x ^ 2) - doubledEnd δ) ≠ 0 := fun x hx =>
    (mul_pos two_pos (sub_pos.2 (doubledEnd_lt_sqrt hδ hx))).ne'
  exact ⟨(((contDiffOn_const.mul ((hs.sub contDiffOn_const).pow 2)).div
      (contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_const.sub hs))) hden
        ).continuousOn_deriv_of_isOpen hopen le_rfl).continuousAt (hopen.mem_nhds hf),
    ((contDiffOn_id.div (contDiffOn_const.mul (hs.sub contDiffOn_const)) hsl
        ).continuousOn_deriv_of_isOpen hopen le_rfl).continuousAt (hopen.mem_nhds hf)⟩

/-- Off the middle the slope has the sign of the imaginary part. -/
theorem mul_doubledSlope_pos (hδ : δ ^ 2 ≤ 1) (hf : |f| < |δ|) (hf₀ : f ≠ 0) :
    0 < f * doubledSlope δ f := by
  rw [doubledSlope, ← mul_div_assoc]
  exact div_pos (mul_self_pos.2 hf₀) (mul_pos two_pos (sub_pos.2 (doubledEnd_lt_sqrt hδ hf)))

/-- From a distance to the middle on the size of the slope is at least that at this distance. -/
theorem le_abs_doubledSlope (hδ : δ ^ 2 ≤ 1) {a : ℝ} (ha : 0 < a) (haf : a ≤ |f|) (hf : |f| < δ) :
    doubledSlope δ a ≤ |doubledSlope δ f| := by
  have h : doubledSlope δ a ≤ doubledSlope δ |f| := by
    have h₁ := mul_doubledSlope_le hδ ha.le haf hf
    have h₂ := doubledSlope_nonneg hδ (abs_nonneg f) hf
    nlinarith
  refine h.trans ((le_abs_self _).trans_eq ?_)
  rcases abs_choice f with e | e <;> simp [e]

end FloerLinks.Detection

end
