/-
The distance from the origin on the circle of length one.
-/
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# The distance from a point of the circle

On the circle `ℝ / ℤ` the distance from the origin is linear with slope `1` or `-1` away from the
origin and the opposite point.

## Main results

* `UnitAddCircle.exists_norm_add_eq`: the slopes of the distance from the origin.
* `UnitAddCircle.infinite`: the circle is infinite.
-/

open Filter Set
open scoped Topology

namespace UnitAddCircle

/-- The distance from the origin of a point with a coordinate of absolute value at most `1 / 2`. -/
theorem norm_coe_of_abs_le {r : ℝ} (hr : |r| ≤ 1 / 2) : ‖(r : UnitAddCircle)‖ = |r| :=
  (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by rwa [abs_one])

/-- Each point of the circle has a coordinate of absolute value at most `1 / 2`. -/
theorem exists_coe_eq (x : UnitAddCircle) : ∃ r : ℝ, (r : UnitAddCircle) = x ∧ |r| ≤ 1 / 2 := by
  obtain ⟨r, hr, rfl⟩ := (AddCircle.coe_image_Ioc_eq 1 (-1 / 2 : ℝ)).ge (mem_univ x)
  exact ⟨r, rfl, abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩

/-- The distance from the origin is linear with slope `1` or `-1` away from two points. -/
theorem exists_norm_add_eq : ∃ s : Set UnitAddCircle, s.Finite ∧ ∀ x ∉ s, ∃ σ : ℤˣ,
    ∀ᶠ t : ℝ in 𝓝 0, ‖x + t‖ = ‖x‖ + (σ : ℤ) * t := by
  refine ⟨{0, ((1 / 2 : ℝ) : UnitAddCircle)}, toFinite _, fun x hx => ?_⟩
  obtain ⟨r, rfl, hr⟩ := exists_coe_eq x
  rw [mem_insert_iff, mem_singleton_iff, not_or] at hx
  have h0 : r ≠ 0 := by
    rintro rfl
    exact hx.1 rfl
  have h1 : |r| < 1 / 2 := by
    refine hr.lt_of_ne fun h => hx.2 ?_
    rcases eq_or_eq_neg_of_abs_eq h with rfl | rfl
    · rfl
    · rw [← AddCircle.coe_add_period]
      norm_num
  have hnorm : ∀ᶠ t : ℝ in 𝓝 0, ‖(r : UnitAddCircle) + (t : UnitAddCircle)‖ = |r + t| := by
    have : ContinuousAt (fun t : ℝ => |r + t|) 0 := by fun_prop
    filter_upwards [this.eventually_lt continuousAt_const (by simpa using h1)] with t ht
    rw [← AddCircle.coe_add, norm_coe_of_abs_le (ht.le.trans_eq (one_div 2).symm)]
  have hc : ContinuousAt (fun t : ℝ => r + t) 0 := by fun_prop
  rcases lt_or_gt_of_ne h0 with h0 | h0
  · refine ⟨-1, ?_⟩
    filter_upwards [hnorm, hc.eventually_lt continuousAt_const (by simpa using h0)] with t ht ht'
    rw [ht, norm_coe_of_abs_le hr, abs_of_neg h0, abs_of_neg ht']
    push_cast
    ring
  · refine ⟨1, ?_⟩
    filter_upwards [hnorm, continuousAt_const.eventually_lt hc (by simpa using h0)] with t ht ht'
    rw [ht, norm_coe_of_abs_le hr, abs_of_pos h0, abs_of_pos ht']
    push_cast
    ring

/-- The circle is infinite. -/
theorem infinite : (univ : Set UnitAddCircle).Infinite :=
  ((Ico_infinite (zero_lt_one' ℝ)).image fun a ha b hb =>
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (by simpa using ha) (by simpa using hb)).1).mono
    (subset_univ _)

end UnitAddCircle
