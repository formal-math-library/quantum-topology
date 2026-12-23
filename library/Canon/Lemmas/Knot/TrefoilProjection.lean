/-
The plane projection of the trefoil of Chmutov–Duzhin–Mostovoy, Example 1.1.3:
`x = (2 + cos 3t) cos 2t`, `y = (2 + cos 3t) sin 2t`, `z = sin 3t`.

Everything here is stated for plain real functions, so that it can be plugged into any
model of links and of plane diagrams.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

namespace TrefoilProjection

open Real

/-- First coordinate of the trefoil curve. -/
noncomputable def x (t : ℝ) : ℝ := (2 + cos (3 * t)) * cos (2 * t)

/-- Second coordinate of the trefoil curve. -/
noncomputable def y (t : ℝ) : ℝ := (2 + cos (3 * t)) * sin (2 * t)

/-- Third coordinate (the height) of the trefoil curve. -/
noncomputable def z (t : ℝ) : ℝ := sin (3 * t)

/-- Derivative of the first coordinate. -/
noncomputable def dx (t : ℝ) : ℝ :=
  -(3 * sin (3 * t)) * cos (2 * t) - 2 * (2 + cos (3 * t)) * sin (2 * t)

/-- Derivative of the second coordinate. -/
noncomputable def dy (t : ℝ) : ℝ :=
  -(3 * sin (3 * t)) * sin (2 * t) + 2 * (2 + cos (3 * t)) * cos (2 * t)

/-- The distance `2 + cos 3t` of the projected point from the origin is at least one. -/
theorem one_le_radius (t : ℝ) : 1 ≤ 2 + cos (3 * t) := by
  linarith [neg_one_le_cos (3 * t)]

/-- The first coordinate has period `2π`. -/
theorem x_periodic : Function.Periodic x (2 * π) := by
  intro t
  have h3 : 3 * (t + 2 * π) = 3 * t + (3 : ℕ) * (2 * π) := by push_cast; ring
  have h2 : 2 * (t + 2 * π) = 2 * t + (2 : ℕ) * (2 * π) := by push_cast; ring
  simp only [x, h3, h2, cos_add_nat_mul_two_pi]

/-- The second coordinate has period `2π`. -/
theorem y_periodic : Function.Periodic y (2 * π) := by
  intro t
  have h3 : 3 * (t + 2 * π) = 3 * t + (3 : ℕ) * (2 * π) := by push_cast; ring
  have h2 : 2 * (t + 2 * π) = 2 * t + (2 : ℕ) * (2 * π) := by push_cast; ring
  simp only [y, h3, h2, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]

/-- The height has period `2π`. -/
theorem z_periodic : Function.Periodic z (2 * π) := by
  intro t
  have h3 : 3 * (t + 2 * π) = 3 * t + (3 : ℕ) * (2 * π) := by push_cast; ring
  simp only [z, h3, sin_add_nat_mul_two_pi]

/-- The derivative of the first coordinate. -/
theorem hasDerivAt_x (t : ℝ) : HasDerivAt x (dx t) t := by
  have h3 : HasDerivAt (fun s : ℝ => 3 * s) 3 t := by
    simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have hc3 := (hasDerivAt_cos (3 * t)).comp t h3
  have hc2 := (hasDerivAt_cos (2 * t)).comp t h2
  have h := (hc3.const_add 2).mul hc2
  refine (h.congr_deriv ?_)
  simp only [dx, Function.comp_apply]
  ring

/-- The derivative of the second coordinate. -/
theorem hasDerivAt_y (t : ℝ) : HasDerivAt y (dy t) t := by
  have h3 : HasDerivAt (fun s : ℝ => 3 * s) 3 t := by
    simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have hc3 := (hasDerivAt_cos (3 * t)).comp t h3
  have hs2 := (hasDerivAt_sin (2 * t)).comp t h2
  have h := (hc3.const_add 2).mul hs2
  refine (h.congr_deriv ?_)
  simp only [dy, Function.comp_apply]
  ring

/-- The squared speed of the projected curve. -/
theorem speed_sq (t : ℝ) :
    dx t ^ 2 + dy t ^ 2 = 9 * sin (3 * t) ^ 2 + 4 * (2 + cos (3 * t)) ^ 2 := by
  simp only [dx, dy]
  linear_combination (9 * sin (3 * t) ^ 2 + 4 * (2 + cos (3 * t)) ^ 2) * sin_sq_add_cos_sq (2 * t)

/-- The projected curve is an immersion: its velocity never vanishes. -/
theorem velocity_ne_zero (t : ℝ) : ¬(dx t = 0 ∧ dy t = 0) := by
  rintro ⟨h1, h2⟩
  have h := speed_sq t
  rw [h1, h2] at h
  nlinarith [one_le_radius t, sq_nonneg (sin (3 * t))]

/-- The squared distance of the projected point from the origin. -/
theorem radius_sq (t : ℝ) : x t ^ 2 + y t ^ 2 = (2 + cos (3 * t)) ^ 2 := by
  simp only [x, y]
  linear_combination (2 + cos (3 * t)) ^ 2 * cos_sq_add_sin_sq (2 * t)

/-- Two parameters have the same projection exactly when they agree modulo `2π`, or differ by
`π` modulo `2π` at a zero of `cos 3t`. -/
theorem same_projection_iff (s t : ℝ) :
    (x s = x t ∧ y s = y t) ↔
      (∃ k : ℤ, s - t = k * (2 * π)) ∨ (cos (3 * t) = 0 ∧ ∃ k : ℤ, s - t = π + k * (2 * π)) := by
  constructor
  · rintro ⟨hx, hy⟩
    have hr : 2 + cos (3 * s) = 2 + cos (3 * t) := by
      have h := radius_sq s
      rw [hx, hy, radius_sq t] at h
      nlinarith [one_le_radius s, one_le_radius t]
    have hpos : 0 < 2 + cos (3 * t) := by linarith [one_le_radius t]
    have hc : cos (2 * s) = cos (2 * t) := by
      have h : (2 + cos (3 * t)) * cos (2 * s) = (2 + cos (3 * t)) * cos (2 * t) := by
        have h' : (2 + cos (3 * s)) * cos (2 * s) = (2 + cos (3 * t)) * cos (2 * t) := hx
        rwa [hr] at h'
      exact mul_left_cancel₀ hpos.ne' h
    have hs : sin (2 * s) = sin (2 * t) := by
      have h : (2 + cos (3 * t)) * sin (2 * s) = (2 + cos (3 * t)) * sin (2 * t) := by
        have h' : (2 + cos (3 * s)) * sin (2 * s) = (2 + cos (3 * t)) * sin (2 * t) := hy
        rwa [hr] at h'
      exact mul_left_cancel₀ hpos.ne' h
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · left
      refine ⟨m, ?_⟩
      push_cast at hk
      linarith
    · right
      have hst : s - t = π + m * (2 * π) := by
        push_cast at hk
        linarith
      refine ⟨?_, m, hst⟩
      have h3 : 3 * s = 3 * t + π + (3 * m + 1 : ℤ) * (2 * π) := by
        push_cast
        linarith
      have hcos : cos (3 * s) = -cos (3 * t) := by
        rw [h3, cos_add_int_mul_two_pi, cos_add_pi]
      linarith
  · rintro (⟨k, hk⟩ | ⟨h0, k, hk⟩)
    · have hs : s = t + k * (2 * π) := le_antisymm (sub_le_iff_le_add'.1 hk.le)
        (le_sub_iff_add_le'.1 hk.ge)
      have h3 : 3 * s = 3 * t + (3 * k : ℤ) * (2 * π) := by push_cast; rw [hs]; ring
      have h2 : 2 * s = 2 * t + (2 * k : ℤ) * (2 * π) := by push_cast; rw [hs]; ring
      simp only [x, y, h3, h2, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, and_self]
    · have hs : s = t + π + k * (2 * π) := by linarith
      have h3 : 3 * s = 3 * t + π + (3 * k + 1 : ℤ) * (2 * π) := by push_cast; rw [hs]; ring
      have h2 : 2 * s = 2 * t + (2 * k + 1 : ℤ) * (2 * π) := by push_cast; rw [hs]; ring
      have hcos : cos (3 * s) = 0 := by
        rw [h3, cos_add_int_mul_two_pi, cos_add_pi, h0, neg_zero]
      simp only [x, y, hcos, h0, h2, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, and_self]

/-- The zeros of `cos 3t` are the odd multiples of `π / 6`. -/
theorem cos_three_mul_eq_zero_iff (t : ℝ) :
    cos (3 * t) = 0 ↔ ∃ m : ℤ, t = π / 6 + m * (π / 3) := by
  rw [cos_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, by linarith⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [hm]; ring⟩

/-- Where `cos 3t` vanishes the height is `1` or `-1`. -/
theorem height_of_cos_eq_zero {t : ℝ} (h : cos (3 * t) = 0) : z t = 1 ∨ z t = -1 := by
  have h1 := sin_sq_add_cos_sq (3 * t)
  rw [h] at h1
  have h2 : (sin (3 * t) - 1) * (sin (3 * t) + 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · left; simp only [z]; exact sub_eq_zero.1 h3
  · right; simp only [z]; exact add_eq_zero_iff_eq_neg.1 h3

/-- The height changes sign under a half turn of the parameter. -/
theorem z_add_pi (t : ℝ) (k : ℤ) : z (t + π + k * (2 * π)) = -z t := by
  have h3 : 3 * (t + π + k * (2 * π)) = 3 * t + π + (3 * k + 1 : ℤ) * (2 * π) := by
    push_cast; ring
  simp only [z, h3, sin_add_int_mul_two_pi, sin_add_pi]

/-- No three parameters, pairwise distinct modulo `2π`, have the same projection. -/
theorem no_triple_point {s t u : ℝ} (hst : x s = x t ∧ y s = y t) (htu : x t = x u ∧ y t = y u) :
    (∃ k : ℤ, s - t = k * (2 * π)) ∨ (∃ k : ℤ, t - u = k * (2 * π)) ∨
      ∃ k : ℤ, s - u = k * (2 * π) := by
  rcases (same_projection_iff s t).1 hst with h | ⟨-, k, hk⟩
  · exact Or.inl h
  · rcases (same_projection_iff t u).1 htu with h | ⟨-, l, hl⟩
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨k + l + 1, ?_⟩)
      push_cast
      linarith

/-- The velocity of the projection after a half turn of the parameter, at a double point. -/
theorem dx_add_pi {t : ℝ} (h0 : cos (3 * t) = 0) (k : ℤ) :
    dx (t + π + k * (2 * π)) = 3 * sin (3 * t) * cos (2 * t) - 4 * sin (2 * t) := by
  have h3 : 3 * (t + π + k * (2 * π)) = 3 * t + π + (3 * k + 1 : ℤ) * (2 * π) := by
    push_cast; ring
  have h2 : 2 * (t + π + k * (2 * π)) = 2 * t + (2 * k + 1 : ℤ) * (2 * π) := by
    push_cast; ring
  simp only [dx, h3, h2, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi, sin_add_pi, cos_add_pi, h0]
  ring

/-- The velocity of the projection after a half turn of the parameter, at a double point. -/
theorem dy_add_pi {t : ℝ} (h0 : cos (3 * t) = 0) (k : ℤ) :
    dy (t + π + k * (2 * π)) = 3 * sin (3 * t) * sin (2 * t) + 4 * cos (2 * t) := by
  have h3 : 3 * (t + π + k * (2 * π)) = 3 * t + π + (3 * k + 1 : ℤ) * (2 * π) := by
    push_cast; ring
  have h2 : 2 * (t + π + k * (2 * π)) = 2 * t + (2 * k + 1 : ℤ) * (2 * π) := by
    push_cast; ring
  simp only [dy, h3, h2, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi, sin_add_pi, cos_add_pi, h0]
  ring

/-- The determinant of the two velocities at a double point: the branch through `t` followed by
the branch through `s = t + π`. -/
theorem det_velocity_of_double_point {s t : ℝ} (h0 : cos (3 * t) = 0) {k : ℤ}
    (hst : s - t = π + k * (2 * π)) : dx t * dy s - dy t * dx s = -24 * z t := by
  have hs : s = t + π + k * (2 * π) := by linarith
  rw [hs, dx_add_pi h0, dy_add_pi h0]
  simp only [dx, dy, z, h0]
  linear_combination (-24 * sin (3 * t)) * cos_sq_add_sin_sq (2 * t)

/-- The two branches through a double point are transverse. -/
theorem transverse_of_double_point {s t : ℝ} (h0 : cos (3 * t) = 0) {k : ℤ}
    (hst : s - t = π + k * (2 * π)) : dx t * dy s - dy t * dx s ≠ 0 := by
  rw [det_velocity_of_double_point h0 hst]
  rcases height_of_cos_eq_zero h0 with h | h <;> rw [h] <;> norm_num

/-- At every crossing the upper branch followed by the lower branch is a negatively oriented
pair of directions: all three crossings are negative, the curve is the left-handed trefoil. -/
theorem det_over_under {o u : ℝ} (h0 : cos (3 * o) = 0) (ho : z o = 1) {k : ℤ}
    (hou : u - o = π + k * (2 * π)) : dx o * dy u - dy o * dx u = -24 := by
  rw [det_velocity_of_double_point h0 hou, ho]
  ring

end TrefoilProjection
