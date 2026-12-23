import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Moving small distances

Two smooth functions of a distance `r` and a width `a > 0`: `pushIn` takes the distances at
most `a` to `a` and leaves those from `2 a` on, and `levelOff` leaves the distances up to `2 a` and
is constant from `3 a` on.  A distance is determined by its two values.
-/

open Real Set

open scoped ContDiff

namespace CobordismSingularities

/-- Takes the distances at most `a` to `a` and leaves those from `2 a` on. -/
noncomputable def pushIn (a r : ℝ) : ℝ := a + smoothTransition ((r - a) / a) * (r - a)

/-- Leaves the distances up to `2 a` and is constant from `3 a` on. -/
noncomputable def levelOff (a r : ℝ) : ℝ :=
  3 * a - (1 - smoothTransition ((r - 2 * a) / a)) * (3 * a - r)

variable {a r r' : ℝ}

/-- The function `pushIn` is smooth. -/
theorem contDiff_pushIn : ContDiff ℝ ∞ (pushIn a) := by
  unfold pushIn
  exact contDiff_const.add ((smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const a)).mul (contDiff_id.sub contDiff_const))

/-- The function `levelOff` is smooth. -/
theorem contDiff_levelOff : ContDiff ℝ ∞ (levelOff a) := by
  unfold levelOff
  exact contDiff_const.sub ((contDiff_const.sub (smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const a))).mul (contDiff_const.sub contDiff_id))

/-- Distances up to `a` become `a`. -/
theorem pushIn_of_le (ha : 0 < a) (h : r ≤ a) : pushIn a r = a := by
  rw [pushIn, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le),
    zero_mul, add_zero]

/-- Distances from `2 a` on stay. -/
theorem pushIn_of_two_mul_le (ha : 0 < a) (h : 2 * a ≤ r) : pushIn a r = r := by
  rw [pushIn, smoothTransition.one_of_one_le ((one_le_div ha).2 (by linarith))]
  ring

/-- Distances up to `2 a` stay. -/
theorem levelOff_of_le (ha : 0 < a) (h : r ≤ 2 * a) : levelOff a r = r := by
  rw [levelOff,
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le)]
  ring

/-- Distances from `3 a` on become `3 a`. -/
theorem levelOff_of_three_mul_le (ha : 0 < a) (h : 3 * a ≤ r) : levelOff a r = 3 * a := by
  rw [levelOff, smoothTransition.one_of_one_le ((one_le_div ha).2 (by linarith))]
  ring

/-- The levelled distances are at most `3 a`. -/
theorem levelOff_le (ha : 0 < a) : levelOff a r ≤ 3 * a := by
  rcases le_total r (3 * a) with h | h
  · have h1 := smoothTransition.le_one ((r - 2 * a) / a)
    unfold levelOff
    nlinarith
  · exact (levelOff_of_three_mul_le ha h).le

/-- The moved distances are at least `a`. -/
theorem le_pushIn (ha : 0 < a) : a ≤ pushIn a r := by
  rcases le_total r a with h | h
  · exact (pushIn_of_le ha h).ge
  · exact le_add_of_nonneg_right (mul_nonneg (smoothTransition.nonneg _) (by linarith))

/-- A distance becomes at most the greater of `a` and itself. -/
theorem pushIn_le_max (ha : 0 < a) : pushIn a r ≤ max a r := by
  rcases le_total r a with h | h
  · exact (pushIn_of_le ha h).le.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have := mul_le_of_le_one_left (sub_nonneg.2 h) (smoothTransition.le_one ((r - a) / a))
    unfold pushIn
    linarith

/-- The function `pushIn` increases from `a` on. -/
theorem pushIn_lt_pushIn (ha : 0 < a) (h : a ≤ r) (h' : r < r') : pushIn a r < pushIn a r' := by
  have h1 : smoothTransition ((r - a) / a) ≤ smoothTransition ((r' - a) / a) :=
    smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) ha.le)
  have h2 : 0 < smoothTransition ((r' - a) / a) :=
    smoothTransition.pos_of_pos (div_pos (by linarith) ha)
  unfold pushIn
  nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 h)]

/-- The function `levelOff` increases up to `3 a`. -/
theorem levelOff_lt_levelOff (ha : 0 < a) (h : r' ≤ 3 * a) (h' : r < r') :
    levelOff a r < levelOff a r' := by
  have h1 : smoothTransition ((r - 2 * a) / a) ≤ smoothTransition ((r' - 2 * a) / a) :=
    smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) ha.le)
  have h2 : smoothTransition ((r - 2 * a) / a) < 1 :=
    smoothTransition.lt_one_of_lt_one ((div_lt_one ha).2 (by linarith))
  unfold levelOff
  nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 h)]

/-- Positive distances are levelled to positive ones. -/
theorem levelOff_pos (ha : 0 < a) (h : 0 < r) : 0 < levelOff a r := by
  rcases le_total r (3 * a) with h3 | h3
  · have := levelOff_lt_levelOff ha h3 h
    rwa [levelOff_of_le ha (by linarith : (0 : ℝ) ≤ 2 * a)] at this
  · rw [levelOff_of_three_mul_le ha h3]
    linarith

/-- Up to `2 a` a levelled distance has the lower bounds of the distance. -/
theorem le_levelOff_iff (ha : 0 < a) {c : ℝ} (hc : c ≤ 2 * a) : c ≤ levelOff a r ↔ c ≤ r := by
  rcases le_total r (2 * a) with h | h
  · rw [levelOff_of_le ha h]
  · refine iff_of_true (hc.trans ?_) (hc.trans h)
    rcases le_total r (3 * a) with h3 | h3
    · rcases h3.eq_or_lt with rfl | h3
      · rw [levelOff_of_three_mul_le ha le_rfl]
        linarith
      · have h1 := smoothTransition.nonneg ((r - 2 * a) / a)
        unfold levelOff
        nlinarith
    · rw [levelOff_of_three_mul_le ha h3]
      linarith

/-- Up to `2 a` a levelled distance has the strict upper bounds of the distance. -/
theorem levelOff_lt_iff (ha : 0 < a) {c : ℝ} (hc : c ≤ 2 * a) : levelOff a r < c ↔ r < c := by
  rw [← not_le, le_levelOff_iff ha hc, not_le]

/-- Both functions together tell the numbers apart. -/
theorem eq_of_pushIn_eq_of_levelOff_eq (ha : 0 < a) (h : pushIn a r = pushIn a r')
    (h' : levelOff a r = levelOff a r') : r = r' := by
  by_contra hne
  wlog hlt : r < r' generalizing r r'
  · exact this h.symm h'.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  rcases le_total a r with h1 | h1
  · exact (pushIn_lt_pushIn ha h1 hlt).ne h
  · rcases le_total r' (3 * a) with h2 | h2
    · exact (levelOff_lt_levelOff ha h2 hlt).ne h'
    · have := levelOff_lt_levelOff ha le_rfl (by linarith : r < 3 * a)
      rw [levelOff_of_three_mul_le ha le_rfl] at this
      rw [levelOff_of_three_mul_le ha h2] at h'
      exact this.ne h'

/-- At every number one of the functions has positive derivative. -/
theorem deriv_pushIn_ne_zero_or (ha : 0 < a) (r : ℝ) :
    deriv (pushIn a) r ≠ 0 ∨ deriv (levelOff a) r ≠ 0 := by
  have hτ : ∀ y, HasDerivAt smoothTransition (deriv smoothTransition y) y := fun y =>
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero y).hasDerivAt
  have hτ0 : ∀ y, 0 ≤ deriv smoothTransition y := fun y => smoothTransition.monotone.deriv_nonneg
  rcases lt_or_ge a r with h | h
  · left
    have h1 : HasDerivAt (fun r => (r - a) / a) (1 / a) r :=
      ((hasDerivAt_id r).sub_const a).div_const a
    have h2 := ((((hτ _).comp r h1).mul ((hasDerivAt_id r).sub_const a)).const_add a)
    have h3 : deriv (pushIn a) r = _ := h2.deriv
    rw [h3]
    have h4 : 0 < smoothTransition ((r - a) / a) :=
      smoothTransition.pos_of_pos (div_pos (by linarith) ha)
    have h5 : 0 ≤ deriv smoothTransition ((r - a) / a) * (1 / a) * (r - a) :=
      mul_nonneg (mul_nonneg (hτ0 _) (one_div_pos.2 ha).le) (by linarith)
    simp only [Function.comp_apply, id_eq, mul_one]
    positivity
  · right
    have h1 : levelOff a =ᶠ[nhds r] id := by
      filter_upwards [Iio_mem_nhds (by linarith : r < 2 * a)] with y hy
      exact levelOff_of_le ha (le_of_lt hy)
    rw [h1.deriv_eq, deriv_id]
    exact one_ne_zero

end CobordismSingularities
