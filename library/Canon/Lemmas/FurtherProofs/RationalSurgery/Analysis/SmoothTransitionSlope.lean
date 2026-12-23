/-
The slope of Mathlib's smooth transition function is at most two.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.FurtherProofs.RationalSurgery.Analysis.SmoothWave
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The slope of the smooth transition is at most `2`

The smooth transition `Real.smoothTransition` rises from `0` to `1` on `[0, 1]`.  Its derivative
at `t` in `(0, 1)` is `(1 / t² + 1 / (1 - t)²) / (4 cosh² x)` with
`x = (1 / (1 - t) - 1 / t) / 2`; since `cosh² x ≥ 1 + x²` this is at most
`1 / (1 - 2 t (1 - t)) ≤ 2`, with equality at the midpoint.

## Main result

* `Real.deriv_smoothTransition_le_two`: the derivative of the smooth transition is at most `2`.
-/

noncomputable section

namespace FurtherProofs.RationalSurgery.Real

open _root_.Real

/-- The square of the hyperbolic cosine of `x` is at least `1 + x²`. -/
theorem one_add_sq_le_cosh_sq (x : ℝ) : 1 + x ^ 2 ≤ cosh x ^ 2 := by
  have hs : x ^ 2 ≤ sinh x ^ 2 := by
    rcases le_total 0 x with hx0 | hx0
    · exact pow_le_pow_left₀ hx0 (self_le_sinh_iff.2 hx0) 2
    · have h := self_le_sinh_iff.2 (neg_nonneg.2 hx0)
      rw [sinh_neg] at h
      nlinarith
  rw [cosh_sq]
  linarith

/-- The derivative of the smooth transition is at most `2`, its value at the midpoint. -/
theorem deriv_smoothTransition_le_two (t : ℝ) : deriv smoothTransition t ≤ 2 := by
  rcases le_or_gt t 0 with h0 | h0
  · rw [deriv_smoothTransition_of_nonpos h0]; norm_num
  rcases le_or_gt 1 t with h1 | h1
  · rw [deriv_smoothTransition_of_one_le h1]; norm_num
  have h1' : 0 < 1 - t := sub_pos.2 h1
  have hf := expNegInvGlue_hasDerivAt_of_pos h0
  have hg : HasDerivAt (fun y : ℝ => expNegInvGlue (1 - y))
      (-(expNegInvGlue (1 - t) * ((1 - t) ^ 2)⁻¹)) t := by
    have h := expNegInvGlue_hasDerivAt_of_pos h1'
    have h' := h.comp t ((hasDerivAt_id t).const_sub 1)
    simpa [Function.comp_def] using h'
  have hA : 0 < expNegInvGlue t := expNegInvGlue.pos_of_pos h0
  have hB : 0 < expNegInvGlue (1 - t) := expNegInvGlue.pos_of_pos h1'
  have hD : 0 < expNegInvGlue t + expNegInvGlue (1 - t) := add_pos hA hB
  have h : HasDerivAt (fun y : ℝ => expNegInvGlue y / (expNegInvGlue y + expNegInvGlue (1 - y)))
      _ t := hf.div (hf.add hg) hD.ne'
  have h2 : (fun y : ℝ => expNegInvGlue y / (expNegInvGlue y + expNegInvGlue (1 - y)))
      = smoothTransition := rfl
  rw [h2] at h
  rw [h.deriv, div_le_iff₀ (by positivity)]
  -- the two exponents
  have eA : expNegInvGlue t = exp (-t⁻¹) := by simp [expNegInvGlue, not_le.2 h0]
  have eB : expNegInvGlue (1 - t) = exp (-(1 - t)⁻¹) := by simp [expNegInvGlue, not_le.2 h1']
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = t⁻¹ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 - t)⁻¹ := ⟨_, rfl⟩
  have hac : a + c = a * c := by
    rw [ha, hc]
    field_simp
    ring
  have hP : 4 ≤ a * c := by
    rw [ha, hc, ← mul_inv, le_inv_comm₀ (by norm_num) (mul_pos h0 h1')]
    nlinarith [sq_nonneg (2 * t - 1)]
  have hta : (t ^ 2)⁻¹ = a ^ 2 := by rw [ha, inv_pow]
  have htc : ((1 - t) ^ 2)⁻¹ = c ^ 2 := by rw [hc, inv_pow]
  -- the exponentials in terms of the half difference of the exponents
  have hEA : expNegInvGlue t = exp (-((a + c) / 2)) * exp ((c - a) / 2) := by
    rw [eA, ← exp_add, ← ha]
    congr 1
    ring
  have hEB : expNegInvGlue (1 - t) = exp (-((a + c) / 2)) * exp (-((c - a) / 2)) := by
    rw [eB, ← exp_add, ← hc]
    congr 1
    ring
  have hC : 0 < exp (-((a + c) / 2)) := exp_pos _
  have hcosh := one_add_sq_le_cosh_sq ((c - a) / 2)
  have hch : exp ((c - a) / 2) + exp (-((c - a) / 2)) = 2 * cosh ((c - a) / 2) := by
    rw [cosh_eq]
    ring
  have hee : exp ((c - a) / 2) * exp (-((c - a) / 2)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  rw [hta, htc, hEA, hEB]
  have key : exp (-((a + c) / 2)) * exp ((c - a) / 2) * a ^ 2 *
        (exp (-((a + c) / 2)) * exp ((c - a) / 2) +
          exp (-((a + c) / 2)) * exp (-((c - a) / 2))) -
      exp (-((a + c) / 2)) * exp ((c - a) / 2) *
        (exp (-((a + c) / 2)) * exp ((c - a) / 2) * a ^ 2 +
          -(exp (-((a + c) / 2)) * exp (-((c - a) / 2)) * c ^ 2)) =
      exp (-((a + c) / 2)) ^ 2 * (a ^ 2 + c ^ 2) *
        (exp ((c - a) / 2) * exp (-((c - a) / 2))) := by
    ring
  have key2 : (exp (-((a + c) / 2)) * exp ((c - a) / 2) +
      exp (-((a + c) / 2)) * exp (-((c - a) / 2))) ^ 2 =
      exp (-((a + c) / 2)) ^ 2 * (2 * cosh ((c - a) / 2)) ^ 2 := by
    rw [← hch]
    ring
  rw [key, key2, hee, mul_one]
  have hsq : a ^ 2 + c ^ 2 ≤ 8 * cosh ((c - a) / 2) ^ 2 := by
    have h8 : a ^ 2 + c ^ 2 ≤ 8 * (1 + ((c - a) / 2) ^ 2) := by
      have e : 8 * (1 + ((c - a) / 2) ^ 2) - (a ^ 2 + c ^ 2) = (a * c - 2) * (a * c - 4) := by
        linear_combination (a + c + a * c) * hac
      have hnn : 0 ≤ (a * c - 2) * (a * c - 4) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    linarith
  have hC2 : 0 < exp (-((a + c) / 2)) ^ 2 := by positivity
  nlinarith

end FurtherProofs.RationalSurgery.Real
