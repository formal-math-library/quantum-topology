/-
Moves of phases to phases which turn twice as quickly.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.QuickPhase

/-!
# Moves to phases which turn twice as quickly

A sheet which is joined to a fold is moved to one which turns twice in every period and is folded
once, and so is the fold which is joined to a sheet in the other way.

## Main results

* `FurtherProofs.PropertyP.isPhaseMove_joined_two`,
  `FurtherProofs.PropertyP.isPhaseMove_folded_two`
-/

open scoped Topology
open Set Real

noncomputable section

namespace FurtherProofs.PropertyP

private theorem deriv_quickAngle_neg (t : ℝ) : deriv quickAngle (-t) = deriv quickAngle t := by
  have h := deriv_comp_neg quickAngle t
  simp only [quickAngle_neg, deriv.fun_neg, neg_inj] at h
  exact h.symm

/-- The angle is faster than the time in the middle. -/
private theorem one_lt_deriv_quickAngle {t : ℝ} (ht : |t| < 7 / 10) : 1 < deriv quickAngle t := by
  obtain ⟨c, hc, h⟩ := exists_quickAngle_eq_mul
  have h1 : quickAngle =ᶠ[𝓝 t] fun u => c * u := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with u hu
    exact h u (le_of_lt hu)
  rw [h1.deriv_eq, deriv_const_mul_field, deriv_id'']
  linarith [hc.1]

/-- The angle is ahead of the time as long as the time is below `π`. -/
private theorem lt_quickAngle_of_lt_pi {t : ℝ} (h : 0 < t) (h' : t < π) : t < quickAngle t := by
  rcases le_total t 1 with h1 | h1
  · exact lt_quickAngle ⟨h, h1⟩
  · rwa [quickAngle_eq_pi h1]

variable {x : ℝ}

/-- **The sheet which is joined to a fold** turns twice and is folded once. -/
theorem isPhaseMove_joined_two (hx : 2 < x) (hx' : x < π - 1) :
    IsPhaseMove (fun t => π + t - quickPhase 1 t + quickPhase 1 (t - x))
      fun t => 2 * t - quickPhase 2 t := by
  have hπ := pi_gt_three
  refine .of_Ico (-1) 1 (fun t => ?_) (fun t => ?_) fun t ht => ?_
  · rw [show t + 2 * π - x = t - x + 2 * π by ring, quickPhase_add, quickPhase_add]
    push_cast
    ring
  · rw [quickPhase_add]
    push_cast
    ring
  have h1 : |t| < 2 * π - 1 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2 : |t - x| < 2 * π - 1 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h3 := (((hasDerivAt_id' t).const_add π).fun_sub (hasDerivAt_quickPhase le_rfl h1)).fun_add
    ((hasDerivAt_quickPhase le_rfl h2).comp_sub_const t _)
  have h4 := ((hasDerivAt_id' t).const_mul 2).fun_sub (hasDerivAt_quickPhase one_le_two h1)
  rw [h3.deriv, h4.deriv, quickPhase_eq le_rfl h1.le, quickPhase_eq le_rfl h2.le,
    quickPhase_eq one_le_two h1.le]
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat, mul_one]
  rcases lt_or_ge 1 t with h5 | h5
  · left
    rw [deriv_quickAngle_eq_zero (lt_abs.2 (.inl h5)),
      deriv_quickAngle_eq_zero (t := 2 * t) (lt_abs.2 (.inl (by linarith)))]
    linarith [deriv_quickAngle_nonneg (t - x)]
  have h6 : quickAngle (t - x) = -π := by
    rw [← neg_sub, quickAngle_neg, quickAngle_eq_pi (by linarith)]
  rw [h6]
  rcases lt_trichotomy t 0 with h7 | rfl | h7
  · have h8 := lt_quickAngle_of_lt_pi (t := -t) (by linarith) (by linarith [ht.1])
    have h9 := lt_quickAngle_of_lt_pi (t := -(2 * t)) (by linarith) (by linarith [ht.1])
    rw [quickAngle_neg] at h8 h9
    refine .inr ⟨0, ⟨?_, ?_⟩, ?_, ?_⟩ <;> push_cast <;>
      linarith [(abs_le.1 (abs_quickAngle_le t)).1, (abs_le.1 (abs_quickAngle_le (2 * t))).1]
  · left
    have h8 := one_lt_deriv_quickAngle (t := 0) (by norm_num)
    rw [deriv_quickAngle_eq_zero (t := 0 - x) (lt_abs.2 (.inr (by linarith))), mul_zero]
    nlinarith
  · have h8 := lt_quickAngle_of_lt_pi h7 (by linarith)
    have h9 := lt_quickAngle_of_lt_pi (t := 2 * t) (by linarith) (by linarith)
    refine .inr ⟨-1, ⟨?_, ?_⟩, ?_, ?_⟩ <;> push_cast <;>
      linarith [(abs_le.1 (abs_quickAngle_le t)).2, (abs_le.1 (abs_quickAngle_le (2 * t))).2]

/-- The two functions of `isPhaseMove_folded_two` for times `s` after the middle `π + x / 2`. -/
private theorem folded_two_aux (hx : 2 < x) (hx' : x < π - 1) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ π) :
    0 < (1 - (deriv quickAngle (s - (π - x / 2)) + deriv quickAngle (s + (π - x / 2)))) *
        (2 * deriv quickAngle (2 * s) - 2) ∨
      ∃ m : ℤ, s - (quickAngle (s - (π - x / 2)) + quickAngle (s + (π - x / 2))) ∈
          Ioo (m * (2 * π)) ((m + 1) * (2 * π)) ∧
        quickAngle (2 * s) - 2 * s ∈ Ioo (m * (2 * π)) ((m + 1) * (2 * π)) := by
  have hπ := pi_gt_d2
  have hπ' := pi_lt_d2
  rw [quickAngle_eq_pi (t := s + _) (by linarith),
    deriv_quickAngle_eq_zero (t := s + _) (lt_abs.2 (.inl (by linarith)))]
  rcases hs.eq_or_lt with rfl | h0
  · left
    have h1 := one_lt_deriv_quickAngle (t := 0) (by norm_num)
    rw [deriv_quickAngle_eq_zero (t := 0 - _) (lt_abs.2 (.inr (by linarith))), mul_zero]
    linarith
  rcases le_or_gt (π - x / 2) s with h1 | h1
  · have h2 : s - quickAngle (s - (π - x / 2)) < π := by
      rcases h1.eq_or_lt with rfl | h1
      · rw [sub_self, quickAngle_zero]
        linarith
      · linarith [quickAngle_pos (sub_pos.2 h1)]
    rw [quickAngle_eq_pi (t := 2 * s) (by linarith)]
    refine .inr ⟨-1, ⟨?_, ?_⟩, ?_, ?_⟩ <;> push_cast <;>
      linarith [(abs_le.1 (abs_quickAngle_le (s - (π - x / 2)))).2]
  rcases lt_or_ge (π - x / 2 - 7 / 10) s with h2 | h2
  · left
    have h3 := one_lt_deriv_quickAngle (t := s - (π - x / 2))
      (abs_lt.2 ⟨by linarith, by linarith⟩)
    rw [deriv_quickAngle_eq_zero (t := 2 * s) (lt_abs.2 (.inl (by linarith)))]
    linarith
  · have h3 := lt_quickAngle_of_lt_pi (t := 2 * s) (by linarith) (by linarith)
    have h4 : π - s < quickAngle (π - x / 2 - s) := by
      rcases le_total 1 (π - x / 2 - s) with h4 | h4
      · rw [quickAngle_eq_pi h4]
        linarith
      · obtain ⟨c, hc, h5⟩ := exists_quickAngle_eq_mul
        have h6 := monotone_of_deriv_nonneg (contDiff_quickAngle.differentiable (by simp))
          deriv_quickAngle_nonneg (show 7 / 10 ≤ π - x / 2 - s by linarith)
        rw [h5 _ (by norm_num [abs_of_pos])] at h6
        linarith [hc.1]
    rw [← neg_sub _ s, quickAngle_neg]
    refine .inr ⟨0, ⟨?_, ?_⟩, ?_, ?_⟩ <;> push_cast <;>
      linarith [(abs_le.1 (abs_quickAngle_le (π - x / 2 - s))).2,
        (abs_le.1 (abs_quickAngle_le (2 * s))).2]

/-- **The fold which is joined to a sheet** in the other way turns twice and is folded once. -/
theorem isPhaseMove_folded_two (hx : 2 < x) (hx' : x < π - 1) :
    IsPhaseMove (fun t => π + t - quickPhase 1 t - quickPhase 1 (t - x) - x / 2)
      fun t => quickPhase 2 (t - (π + x / 2)) - 2 * (t - (π + x / 2)) := by
  have hπ := pi_gt_d2
  refine .of_Ico (x / 2) (-1) (fun t => ?_) (fun t => ?_) fun t ht => ?_
  · rw [show t + 2 * π - x = t - x + 2 * π by ring, quickPhase_add, quickPhase_add]
    push_cast
    ring
  · rw [show t + 2 * π - (π + x / 2) = t - (π + x / 2) + 2 * π by ring, quickPhase_add]
    push_cast
    ring
  have h1 : |t - 2 * π| < 2 * π - 1 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2 : |t - x| < 2 * π - 1 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h3 : |t - (π + x / 2)| < 2 * π - 1 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h4 : ∀ t, quickPhase 1 t = quickPhase 1 (t - 2 * π) + 2 * π := fun t => by
    rw [← quickPhase_add, sub_add_cancel]
  have h5 := ((((hasDerivAt_id' t).const_add π).fun_sub
    ((((hasDerivAt_quickPhase le_rfl h1).comp_sub_const t (2 * π)).add_const
      (2 * π)).congr_of_eventuallyEq (.of_forall h4))).fun_sub
    ((hasDerivAt_quickPhase le_rfl h2).comp_sub_const t _)).sub_const (x / 2)
  have h6 := ((hasDerivAt_quickPhase one_le_two h3).comp_sub_const t _).fun_sub
    (((hasDerivAt_id' t).sub_const (π + x / 2)).const_mul 2)
  rw [h5.deriv, h6.deriv, h4, quickPhase_eq le_rfl h1.le, quickPhase_eq le_rfl h2.le,
    quickPhase_eq one_le_two h3.le]
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat, mul_one]
  obtain ⟨s, rfl⟩ : ∃ s, t = s + (π + x / 2) := ⟨t - (π + x / 2), by ring⟩
  rw [add_sub_cancel_right, show s + (π + x / 2) - 2 * π = s - (π - x / 2) by ring,
    show s + (π + x / 2) - x = s + (π - x / 2) by ring, sub_sub 1]
  rcases le_total 0 s with h | h
  · refine (folded_two_aux hx hx' h (by linarith [ht.2])).imp_right fun ⟨m, h7, h8⟩ => ⟨m, ?_, h8⟩
    convert h7 using 1
    ring
  · have h7 := folded_two_aux hx hx' (s := -s) (by linarith) (by linarith [ht.1])
    rw [show -s - (π - x / 2) = -(s + (π - x / 2)) by ring,
      show -s + (π - x / 2) = -(s - (π - x / 2)) by ring, mul_neg] at h7
    simp only [quickAngle_neg, deriv_quickAngle_neg] at h7
    rw [add_comm (deriv quickAngle (s - _))]
    refine h7.imp_right fun ⟨m, h8, h9⟩ => ⟨-m - 1, ⟨?_, ?_⟩, ?_, ?_⟩ <;> push_cast <;>
      linarith [h8.1, h8.2, h9.1, h9.2]

end FurtherProofs.PropertyP
