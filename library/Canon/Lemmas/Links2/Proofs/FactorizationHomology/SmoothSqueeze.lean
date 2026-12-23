import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smooth squeeze of the real line

The smooth function `softStep b` fixes the real numbers up to `b` and squeezes the others below
`b + 1`, in the same order.

## Main definitions

* `Published2.Links.FactorizationHomology.softStep`

## Main results

* `Published2.Links.FactorizationHomology.softStep_of_le`
* `Published2.Links.FactorizationHomology.softStep_lt`
* `Published2.Links.FactorizationHomology.contDiff_softStep`
* `Published2.Links.FactorizationHomology.deriv_softStep_pos`
-/

open scoped ContDiff

namespace Published2.Links.FactorizationHomology

/-- A smooth squeeze of the real line: it fixes the numbers up to `b`, and its values are less than
`b + 1`. -/
noncomputable def softStep (b x : ℝ) : ℝ := b + (x - b) / (1 + (x - b) * expNegInvGlue (x - b))

/-- The squeeze fixes the numbers up to `b`. -/
theorem softStep_of_le {b x : ℝ} (h : x ≤ b) : softStep b x = x := by
  simp [softStep, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h)]

/-- The denominator in the squeeze is positive. -/
private theorem denominator_pos (u : ℝ) : 0 < 1 + u * expNegInvGlue u := by
  rcases le_or_gt u 0 with h | h
  · simp [expNegInvGlue.zero_of_nonpos h]
  · have := mul_nonneg h.le (expNegInvGlue.nonneg u)
    linarith

/-- The squeeze stays below `b + 1`. -/
theorem softStep_lt (b x : ℝ) : softStep b x < b + 1 := by
  rcases le_or_gt x b with h | h
  · rw [softStep_of_le h]
    linarith
  · have hu : 0 < x - b := sub_pos.2 h
    rw [softStep, add_lt_add_iff_left, div_lt_one (denominator_pos _), expNegInvGlue,
      if_neg hu.not_ge]
    have h1 := Real.add_one_lt_exp (neg_ne_zero.2 (inv_ne_zero hu.ne'))
    have h2 := mul_lt_mul_of_pos_left h1 hu
    rw [mul_add, mul_neg, mul_inv_cancel₀ hu.ne'] at h2
    linarith

/-- The squeeze is smooth. -/
theorem contDiff_softStep (b : ℝ) : ContDiff ℝ ∞ (softStep b) := by
  have hu : ContDiff ℝ ∞ fun x : ℝ => x - b := contDiff_id.sub contDiff_const
  have hg : ContDiff ℝ ∞ fun x : ℝ => expNegInvGlue (x - b) :=
    (expNegInvGlue.contDiff (n := ⊤)).comp hu
  exact contDiff_const.add (hu.div (contDiff_const.add (hu.mul hg)) fun x =>
    (denominator_pos _).ne')

/-- The smooth function `expNegInvGlue` is less than `1`. -/
private theorem expNegInvGlue_lt_one (u : ℝ) : expNegInvGlue u < 1 := by
  rcases le_or_gt u 0 with h | h
  · simp [expNegInvGlue.zero_of_nonpos h]
  · rw [expNegInvGlue, if_neg h.not_ge, Real.exp_lt_one_iff]
    simpa using h

/-- The squeeze has a positive derivative. -/
theorem deriv_softStep_pos (b x : ℝ) : 0 < deriv (softStep b) x := by
  set u := x - b with hu
  have hd : HasDerivAt (fun x : ℝ => x - b) 1 x := (hasDerivAt_id x).sub_const b
  have hg : HasDerivAt (fun x : ℝ => expNegInvGlue (x - b)) ((u⁻¹) ^ 2 * expNegInvGlue u) x := by
    have := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 u).comp x hd
    simpa [Function.comp_def] using this
  have h : HasDerivAt (softStep b) _ x :=
    (hd.div ((hd.mul hg).const_add 1) (denominator_pos u).ne').const_add b
  rw [h.deriv]
  refine div_pos ?_ (pow_pos (denominator_pos u) 2)
  have h3 : u * (u * ((u⁻¹) ^ 2 * expNegInvGlue u)) = expNegInvGlue u := by
    rcases eq_or_ne u 0 with h | h
    · simp [h]
    · field_simp
  have := expNegInvGlue_lt_one u
  simp only [Pi.mul_apply, ← hu]
  linarith

end Published2.Links.FactorizationHomology
