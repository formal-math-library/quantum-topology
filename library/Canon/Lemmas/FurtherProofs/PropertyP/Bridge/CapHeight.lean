/-
The closed curve in the plane of the height and the radius.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Handle

/-!
# The closed curve

The zeros of `capHeight` lie in a box, and zero is a regular value.
-/

open scoped ContDiff
open Set

noncomputable section

namespace FurtherProofs.PropertyP

theorem contDiff_capHeight : ContDiff ℝ ∞ capHeight := by
  unfold capHeight
  fun_prop

theorem capHeight_eq {a : ℝ × ℝ} (h1 : a.1 ≤ 1) (h2 : |a.2| ≤ 2) : capHeight a = a.1 := by
  obtain ⟨h3, h4⟩ := abs_le.1 h2
  rw [capHeight, expNegInvGlue.zero_of_nonpos (by linarith),
    expNegInvGlue.zero_of_nonpos (by linarith), expNegInvGlue.zero_of_nonpos (by linarith)]
  ring

/-- The derivative of `exp (-1 / u)`. -/
theorem hasDerivAt_expNegInvGlue (u : ℝ) :
    HasDerivAt expNegInvGlue ((u⁻¹) ^ 2 * expNegInvGlue u) u := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 u

theorem expNegInvGlue_one : expNegInvGlue 1 = Real.exp (-1) := by
  simp [expNegInvGlue]

/-- The height has a factor which is positive below two and negative above. -/
theorem capFactor_nonneg {t : ℝ} (ht : t ≤ 2) : 0 ≤ 1 - Real.exp 1 * expNegInvGlue (t - 1) := by
  have h1 := mul_le_mul_of_nonneg_left (expNegInvGlue.monotone (by linarith : t - 1 ≤ 1))
    (Real.exp_pos 1).le
  rw [expNegInvGlue_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
  linarith

theorem capFactor_eq_zero_iff {t : ℝ} :
    1 - Real.exp 1 * expNegInvGlue (t - 1) = 0 ↔ t = 2 := by
  rcases le_or_gt t 1 with h | h
  · rw [expNegInvGlue.zero_of_nonpos (by linarith)]
    exact ⟨fun h1 => by norm_num at h1, fun h1 => by linarith⟩
  · rw [expNegInvGlue, if_neg (by linarith), ← Real.exp_add, sub_eq_zero, eq_comm,
      Real.exp_eq_one_iff, add_neg_eq_zero, eq_comm, inv_eq_one, sub_eq_iff_eq_add]
    norm_num

theorem capHeight_le (a : ℝ × ℝ) : capHeight a ≤ a.1 := by
  have h1 := mul_nonneg (Real.exp_pos 1).le
    (add_nonneg (expNegInvGlue.nonneg (a.2 - 2)) (expNegInvGlue.nonneg (-a.2 - 2)))
  have h2 : 0 ≤ a.1 * (Real.exp 1 * expNegInvGlue (a.1 - 1)) := by
    rcases le_or_gt a.1 0 with h | h
    · rw [expNegInvGlue.zero_of_nonpos (by linarith), mul_zero, mul_zero]
    · exact mul_nonneg h.le (mul_nonneg (Real.exp_pos 1).le (expNegInvGlue.nonneg _))
  rw [capHeight]
  linarith

/-- The zeros of `capHeight` and the curves nearby lie in a box. -/
theorem lt_of_le_capHeight {a : ℝ × ℝ} (h : -(1 / 8) ≤ capHeight a) :
    -(1 / 8) ≤ a.1 ∧ a.1 < 3 ∧ |a.2| < 7 / 2 := by
  have h0 := Real.exp_pos 1
  have h1 : ∀ u, 0 ≤ Real.exp 1 * expNegInvGlue u := fun u =>
    mul_nonneg h0.le (expNegInvGlue.nonneg u)
  have h2 : ∀ u v : ℝ, 0 < v → v ≤ u → Real.exp (1 - v⁻¹) ≤ Real.exp 1 * expNegInvGlue u :=
    fun u v hv hu => by
      rw [sub_eq_add_neg, Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Eq.trans_le ?_ (expNegInvGlue.monotone hu)) h0.le
      rw [expNegInvGlue, if_neg hv.not_ge]
  have h3 := h1 (a.2 - 2)
  have h4 := h1 (-a.2 - 2)
  have h5 : a.1 < 3 := by
    by_contra! h6
    have h7 := h2 (a.1 - 1) 2 two_pos (by linarith)
    have h8 := Real.add_one_le_exp (1 - (2 : ℝ)⁻¹)
    rw [capHeight] at h
    nlinarith
  have h6 : a.1 * (1 - Real.exp 1 * expNegInvGlue (a.1 - 1)) ≤ 2 := by
    rcases le_or_gt a.1 0 with h7 | h7
    · rw [expNegInvGlue.zero_of_nonpos (by linarith)]
      linarith
    · have h8 := h1 (a.1 - 1)
      rcases le_or_gt a.1 2 with h9 | h9
      · nlinarith
      · have h10 := h2 (a.1 - 1) 1 one_pos (by linarith)
        rw [inv_one, sub_self, Real.exp_zero] at h10
        nlinarith
  have h7 : ∀ x : ℝ, 7 / 2 ≤ x → 4 / 3 ≤ Real.exp 1 * expNegInvGlue (x - 2) := fun x hx => by
    have h8 := h2 (x - 2) (3 / 2) (by norm_num) (by linarith)
    have h9 := Real.add_one_le_exp (1 - (3 / 2 : ℝ)⁻¹)
    norm_num at h8 h9
    linarith
  refine ⟨h.trans (capHeight_le a), h5, abs_lt.2 ⟨?_, ?_⟩⟩ <;> by_contra! h8 <;>
    rw [capHeight] at h
  · have h9 := h7 (-a.2) (by linarith)
    linarith
  · have h9 := h7 a.2 h8
    linarith

/-- The critical values are greater than one. -/
theorem fderiv_capHeight_ne_zero_of_le {a : ℝ × ℝ} (h : capHeight a ≤ 1) :
    fderiv ℝ capHeight a ≠ 0 := by
  intro h0
  obtain ⟨t, x⟩ := a
  have hd : HasFDerivAt capHeight (0 : ℝ × ℝ →L[ℝ] ℝ) (t, x) := by
    rw [← h0]
    exact (contDiff_capHeight.differentiable (by simp) _).hasFDerivAt
  have h1 : HasDerivAt (fun s => capHeight (s, x)) 0 t :=
    hd.comp_hasDerivAt (f := fun s : ℝ => (s, x)) t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have h2 : HasDerivAt (fun s => capHeight (t, s)) 0 x :=
    hd.comp_hasDerivAt (f := fun s : ℝ => (t, s)) x
      ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
  have h3 := h1.unique (((hasDerivAt_id t).mul ((((hasDerivAt_expNegInvGlue (t - 1)).comp t
    ((hasDerivAt_id t).sub_const 1)).const_mul (Real.exp 1)).const_sub 1)).sub_const
      (2 * Real.exp 1 * (expNegInvGlue (x - 2) + expNegInvGlue (-x - 2))))
  have h4 := h2.unique (((((hasDerivAt_expNegInvGlue (x - 2)).comp x
    ((hasDerivAt_id x).sub_const 2)).add ((hasDerivAt_expNegInvGlue (-x - 2)).comp x
    ((hasDerivAt_id x).neg.sub_const 2))).const_mul
      (2 * Real.exp 1)).const_sub (t * (1 - Real.exp 1 * expNegInvGlue (t - 1))))
  simp only [id, Function.comp_apply] at h3 h4
  have he := Real.exp_pos 1
  have h5 : |x| ≤ 2 := by
    have h6 : (x - 2)⁻¹ ^ 2 * expNegInvGlue (x - 2) =
        (-x - 2)⁻¹ ^ 2 * expNegInvGlue (-x - 2) := by
      have h7 : 2 * Real.exp 1 * ((x - 2)⁻¹ ^ 2 * expNegInvGlue (x - 2) -
        (-x - 2)⁻¹ ^ 2 * expNegInvGlue (-x - 2)) = 0 := by linear_combination h4
      exact sub_eq_zero.1 ((mul_eq_zero.1 h7).resolve_left (by positivity))
    refine abs_le.2 ⟨?_, ?_⟩
    · by_contra! h7
      have h8 := expNegInvGlue.pos_of_pos (show 0 < -x - 2 by linarith)
      have h9 : 0 < (-x - 2)⁻¹ := inv_pos.2 (by linarith)
      rw [expNegInvGlue.zero_of_nonpos (show x - 2 ≤ 0 by linarith), mul_zero] at h6
      exact (by positivity : (-x - 2)⁻¹ ^ 2 * expNegInvGlue (-x - 2) ≠ 0) h6.symm
    · by_contra! h7
      have h8 := expNegInvGlue.pos_of_pos (show 0 < x - 2 by linarith)
      have h9 : 0 < (x - 2)⁻¹ := inv_pos.2 (by linarith)
      rw [expNegInvGlue.zero_of_nonpos (show -x - 2 ≤ 0 by linarith), mul_zero] at h6
      exact (by positivity : (x - 2)⁻¹ ^ 2 * expNegInvGlue (x - 2) ≠ 0) h6
  have h6 : 0 < t - 1 := by
    by_contra! h6
    rw [expNegInvGlue.zero_of_nonpos h6] at h3
    norm_num at h3
  have h7 := expNegInvGlue.pos_of_pos h6
  have h8 : (t - 1) ^ 2 =
      Real.exp 1 * expNegInvGlue (t - 1) * ((t - 1) ^ 2 + (t - 1) + 1) := by
    field_simp at h3
    linear_combination -h3
  rw [abs_le] at h5
  simp only [capHeight, expNegInvGlue.zero_of_nonpos (show x - 2 ≤ 0 by linarith),
    expNegInvGlue.zero_of_nonpos (show -x - 2 ≤ 0 by linarith)] at h
  have h9 : 0 ≤ (t - 1) ^ 2 + (t - 1) + 1 := by positivity
  have h10 : ((t - 1) ^ 2 + (t - 1) + 1) * (t * (1 - Real.exp 1 * expNegInvGlue (t - 1))) =
      t ^ 2 := by linear_combination t * h8
  nlinarith

/-- Zero is a regular value of `capHeight`. -/
theorem fderiv_capHeight_ne_zero {a : ℝ × ℝ} (h : capHeight a = 0) : fderiv ℝ capHeight a ≠ 0 :=
  fderiv_capHeight_ne_zero_of_le (h.le.trans zero_le_one)

end FurtherProofs.PropertyP
