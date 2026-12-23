/-
The half twist of the standard pair of pants.
-/
import Canon.Lemmas.Surface.HalfTwistModel
import Canon.Published2.HalfTwist

/-!
# The half twist of the standard pair of pants

The standard pair of pants is the disc of radius `2` about `0` without the open discs of radius `1 /
2` about `1` and `-1`. The proofs use an explicit homeomorphism of the plane that braids the two
holes. It is an official half twist with these discs.

## Main results

* `Published2.Links.HalfTwist.isHalfTwist_halfTwistHomeo`
-/

open Surface.Planar

namespace Published2.Links.HalfTwist

/-- The half twist of the standard pair of pants at the time `t`: the hole about `1` and the hole
about `-1` make a part of a half turn clockwise, and the disc that contains them makes the same part
of a half turn counterclockwise. -/
noncomputable def motion (t : ℝ) : ℂ ≃ₜ ℂ :=
  ((turnHomeo 1 (-(Real.pi * t)) (1 / 2) (3 / 5)).trans
    (turnHomeo (-1) (-(Real.pi * t)) (1 / 2) (3 / 5))).trans (turnHomeo 0 (Real.pi * t) (8 / 5) 2)

/-- The value of the motion. -/
theorem motion_apply (t : ℝ) (z : ℂ) : motion t z = turn 0 (Real.pi * t) (8 / 5) 2
    (turn (-1) (-(Real.pi * t)) (1 / 2) (3 / 5) (turn 1 (-(Real.pi * t)) (1 / 2) (3 / 5) z)) :=
  rfl

/-- The hole about `a`, which is `1` or `-1`, is translated along a half-circle. -/
private theorem motion_hole (t : ℝ) {a z : ℂ} (ha : a = 1 ∨ a = -1) (hz : ‖z‖ ≤ 1 / 2) :
    motion t (a + z) = Circle.exp (Real.pi * t) * a + z := by
  set e : ℂ := Complex.exp (((-(Real.pi * t) : ℝ) : ℂ) * Complex.I) with he
  have hze : ‖z * e‖ ≤ 1 / 2 := by rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnear : turn a (-(Real.pi * t)) (1 / 2) (3 / 5) (a + z) = a + z * e := by
    rw [turn_of_le (by norm_num) (by simpa using hz), add_sub_cancel_left]
  have hfar {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
      turn (-a) (-(Real.pi * t)) (1 / 2) (3 / 5) (a + w) = a + w := by
    refine turn_of_ge (by norm_num) ?_
    have h := norm_sub_le_norm_add (2 * a) w
    have h2 : ‖2 * a‖ = 2 := by rcases ha with rfl | rfl <;> simp
    rw [show a + w - -a = 2 * a + w by ring]
    linarith
  have hlarge : turn 0 (Real.pi * t) (8 / 5) 2 (a + z * e) = Circle.exp (Real.pi * t) * a + z := by
    have h1 : ‖a‖ = 1 := by rcases ha with rfl | rfl <;> simp
    rw [turn_of_le (by norm_num) (by
      have := norm_add_le a (z * e)
      rw [sub_zero]
      linarith), Circle.coe_exp, zero_add, sub_zero, add_mul, mul_assoc z, he, ← Complex.exp_add]
    push_cast
    ring_nf
    simp
  rw [motion_apply]
  rcases ha with rfl | rfl
  · rw [hnear, hfar hze, hlarge]
  · have := hfar hz
    rw [neg_neg] at this
    rw [this, hnear, hlarge]

/-- The motion exchanges the two holes of the standard pair of pants by half a turn. -/
theorem isExchange_motion :
    HalfTwist.IsExchange 0 1 (1 / 2) 2 1 fun t : unitInterval => motion t where
  ne_zero := one_ne_zero
  radius_nonneg := by norm_num
  continuous := by
    have h (r s : ℝ) := continuous_profile r s
    simp only [motion_apply, turn]
    fun_prop
  apply_zero z := by simp [motion_apply, turn]
  apply_add t z hz := by
    simpa using motion_hole t (Or.inl rfl) (mem_closedBall_zero_iff.1 hz)
  apply_sub t z hz := by
    simpa using motion_hole t (Or.inr rfl) (mem_closedBall_zero_iff.1 hz)
  apply_eq_self t z hz := by
    rw [mem_ball_zero_iff, not_lt] at hz
    have h1 := norm_sub_norm_le z 1
    have h2 := norm_sub_norm_le z (-1)
    rw [norm_neg] at h2
    rw [norm_one] at h1 h2
    rw [motion_apply, turn_of_ge (a := 1) (by norm_num) (by linarith),
      turn_of_ge (a := -1) (by norm_num) (by linarith),
      turn_of_ge (by norm_num) (by simpa using hz)]

/-- **The half twist of the standard pair of pants** is an official half twist: it exchanges the
discs of radius `1 / 2` about `1` and `-1` inside the disc of radius `2` about `0`,
counterclockwise. -/
theorem isHalfTwist_halfTwistHomeo : HalfTwist.IsHalfTwist 0 1 (1 / 2) 2 1 halfTwistHomeo :=
  ⟨_, isExchange_motion, by simp [motion, halfTwistHomeo]⟩

end Published2.Links.HalfTwist
