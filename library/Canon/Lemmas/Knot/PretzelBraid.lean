/-
An explicit knot in `ℝ³` whose vertical projection is the pretzel diagram `P(-2, 3, 3)`.
-/
import Canon.Diagram.Montesinos
import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.SlotMarking
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# An explicit pretzel knot

The closed curve

`t ↦ (r t cos 3t, r t sin 3t, r' t)`, where `r t = 3 + √3 cos 2t + cos 4t`,

winds three times around the vertical axis: it is a closed braid on three strands.  Two
parameters have the same vertical projection exactly when they are one third of the period apart
and `r` takes the same value at both, and

`r (s + 2π/3) - r s = 2 √3 sin (2s + 2π/3) (cos (2s + 2π/3) - √3/2)`,

so the projection has eight double points, and the sixteen passages of the curve through them
are at multiples of `π / 12`.  At a double point the branch that moves away from the axis faster
is the higher one, so all eight crossings are positive.  Read along the three strands, the
crossings form the pretzel diagram `P(-2, 3, 3)`: a vertical band of two crossings and two
vertical bands of three crossings of the opposite sense, joined in a row.

## Main definitions and results

* `Knot.PretzelCurve`: the coordinates of the curve, the sixteen passages through the double
  points (`slotAngle`), their pairing (`partner`), the higher branches (`isUpper`) and the
  classification of the double points (`double_point`).
* `Knot.pretzelBraid`: the knot in `ℝ³` parametrized by the curve.
* `Knot.isDiagramOf_pretzelBraid`, `Knot.isDiagramOfSphere_pretzelBraid`: the pretzel diagram
  `Diagram.pretzel [-2, 3, 3]`, directed by `Knot.pretzelBraidOrientation`, is a diagram of this
  knot and of its image in the 3-sphere.
-/

open Real

open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace PretzelCurve

/-- The distance of the curve to the vertical axis. -/
def rad (t : ℝ) : ℝ := 3 + √3 * cos (2 * t) + cos (4 * t)

/-- The height of the curve: the derivative of its distance to the vertical axis. -/
def z (t : ℝ) : ℝ := -(2 * √3 * sin (2 * t)) - 4 * sin (4 * t)

/-- The first coordinate of the curve. -/
def x (t : ℝ) : ℝ := rad t * cos (3 * t)

/-- The second coordinate of the curve. -/
def y (t : ℝ) : ℝ := rad t * sin (3 * t)

/-- The derivative of the first coordinate. -/
def dx (t : ℝ) : ℝ := z t * cos (3 * t) + rad t * (-(3 * sin (3 * t)))

/-- The derivative of the second coordinate. -/
def dy (t : ℝ) : ℝ := z t * sin (3 * t) + rad t * (3 * cos (3 * t))

/-- The square of `√3`. -/
theorem sqrt_three_sq : √3 ^ 2 = 3 := sq_sqrt (by norm_num)

/-- The bound `√3 < 2`. -/
theorem sqrt_three_lt_two : √3 < 2 := by
  rw [sqrt_lt' (by norm_num)]
  norm_num

/-- The bound `3/2 < √3`. -/
theorem three_halves_lt_sqrt_three : 3 / 2 < √3 := by
  rw [lt_sqrt (by norm_num)]
  norm_num

/-- The distance to the axis has derivative `z`. -/
theorem hasDerivAt_rad (t : ℝ) : HasDerivAt rad (z t) t := by
  have h : HasDerivAt rad (√3 * -(2 * sin (2 * t)) + -(4 * sin (4 * t))) t :=
    (((hasDerivAt_cos_mul 2 t).const_mul √3).const_add 3).add (hasDerivAt_cos_mul 4 t)
  have e : z t = √3 * -(2 * sin (2 * t)) + -(4 * sin (4 * t)) := by
    simp only [z]
    ring
  rw [e]
  exact h

/-- The derivative of the first coordinate is `dx`. -/
theorem hasDerivAt_x (t : ℝ) : HasDerivAt x (dx t) t :=
  (hasDerivAt_rad t).mul (hasDerivAt_cos_mul 3 t)

/-- The derivative of the second coordinate is `dy`. -/
theorem hasDerivAt_y (t : ℝ) : HasDerivAt y (dy t) t :=
  (hasDerivAt_rad t).mul (hasDerivAt_sin_mul 3 t)

/-- The first coordinate is a smooth function. -/
theorem contDiff_x : ContDiff ℝ ∞ x := by
  unfold x rad
  fun_prop

/-- The second coordinate is a smooth function. -/
theorem contDiff_y : ContDiff ℝ ∞ y := by
  unfold y rad
  fun_prop

/-- The height is a smooth function. -/
theorem contDiff_z : ContDiff ℝ ∞ z := by
  unfold z
  fun_prop

/-- The distance to the axis has period `2π`. -/
theorem rad_periodic : Function.Periodic rad (2 * π) := fun t => by
  have h2 : 2 * (t + 2 * π) = 2 * t + (2 : ℕ) * (2 * π) := by push_cast; ring
  have h4 : 4 * (t + 2 * π) = 4 * t + (4 : ℕ) * (2 * π) := by push_cast; ring
  simp only [rad, h2, h4, cos_add_nat_mul_two_pi]

/-- The height has period `2π`. -/
theorem z_periodic : Function.Periodic z (2 * π) := fun t => by
  have h2 : 2 * (t + 2 * π) = 2 * t + (2 : ℕ) * (2 * π) := by push_cast; ring
  have h4 : 4 * (t + 2 * π) = 4 * t + (4 : ℕ) * (2 * π) := by push_cast; ring
  simp only [z, h2, h4, sin_add_nat_mul_two_pi]

/-- The function `cos 3t` has period `2π`. -/
theorem cos_three_periodic : Function.Periodic (fun t : ℝ => cos (3 * t)) (2 * π) := fun t => by
  have h3 : 3 * (t + 2 * π) = 3 * t + (3 : ℕ) * (2 * π) := by push_cast; ring
  simp only [h3, cos_add_nat_mul_two_pi]

/-- The function `sin 3t` has period `2π`. -/
theorem sin_three_periodic : Function.Periodic (fun t : ℝ => sin (3 * t)) (2 * π) := fun t => by
  have h3 : 3 * (t + 2 * π) = 3 * t + (3 : ℕ) * (2 * π) := by push_cast; ring
  simp only [h3, sin_add_nat_mul_two_pi]

/-- The first coordinate has period `2π`. -/
theorem x_periodic : Function.Periodic x (2 * π) := fun t => by
  simp only [x, rad_periodic t, cos_three_periodic t]

/-- The second coordinate has period `2π`. -/
theorem y_periodic : Function.Periodic y (2 * π) := fun t => by
  simp only [y, rad_periodic t, sin_three_periodic t]

/-- The curve stays away from the vertical axis. -/
theorem rad_pos (t : ℝ) : 0 < rad t := by
  have h1 := neg_one_le_cos (2 * t)
  have h2 := neg_one_le_cos (4 * t)
  have h3 := sqrt_three_lt_two
  have h4 : 0 ≤ √3 * (cos (2 * t) + 1) := mul_nonneg (sqrt_nonneg 3) (by linarith)
  unfold rad
  nlinarith

/-- The squared length of the planar velocity. -/
theorem planar_speed_sq (t : ℝ) : dx t ^ 2 + dy t ^ 2 = z t ^ 2 + 9 * rad t ^ 2 := by
  simp only [dx, dy]
  linear_combination (z t ^ 2 + 9 * rad t ^ 2) * sin_sq_add_cos_sq (3 * t)

/-- The planar velocity of the curve vanishes nowhere. -/
theorem velocity_ne_zero (t : ℝ) : dx t ≠ 0 ∨ dy t ≠ 0 := by
  by_contra h
  obtain ⟨h0, h1⟩ := not_or.mp h
  rw [not_not] at h0 h1
  have key := planar_speed_sq t
  rw [h0, h1] at key
  nlinarith [sq_nonneg (z t), sq_pos_of_pos (rad_pos t)]

/-- Two parameters with the same point of the plane have the same distance to the axis and the
same direction. -/
theorem planar_eq {s t : ℝ} (hx : x s = x t) (hy : y s = y t) :
    rad s = rad t ∧ cos (3 * s) = cos (3 * t) ∧ sin (3 * s) = sin (3 * t) := by
  have hps := rad_pos s
  have hpt := rad_pos t
  simp only [x, y] at hx hy
  have hsq : rad s ^ 2 = rad t ^ 2 := by
    have e1 : rad s ^ 2 = (rad s * cos (3 * s)) ^ 2 + (rad s * sin (3 * s)) ^ 2 := by
      linear_combination (-(rad s ^ 2)) * sin_sq_add_cos_sq (3 * s)
    have e2 : rad t ^ 2 = (rad t * cos (3 * t)) ^ 2 + (rad t * sin (3 * t)) ^ 2 := by
      linear_combination (-(rad t ^ 2)) * sin_sq_add_cos_sq (3 * t)
    rw [e1, e2, hx, hy]
  have hr : rad s = rad t := by nlinarith
  rw [hr] at hx hy
  exact ⟨hr, mul_left_cancel₀ hpt.ne' hx, mul_left_cancel₀ hpt.ne' hy⟩

/-! ### Parameters one third of the period apart -/

/-- The cosine of one third of the period. -/
theorem cos_third_period : cos (2 * π / 3) = -(1 / 2) := by
  have h : 2 * π / 3 = π - π / 3 := by ring
  rw [h, cos_pi_sub, cos_pi_div_three]

/-- The sine of one third of the period. -/
theorem sin_third_period : sin (2 * π / 3) = √3 / 2 := by
  have h : 2 * π / 3 = π - π / 3 := by ring
  rw [h, sin_pi_sub, sin_pi_div_three]

/-- The cosine of two thirds of the period. -/
theorem cos_two_thirds_period : cos (4 * π / 3) = -(1 / 2) := by
  have h : 4 * π / 3 = π / 3 + π := by ring
  rw [h, cos_add_pi, cos_pi_div_three]

/-- The sine of two thirds of the period. -/
theorem sin_two_thirds_period : sin (4 * π / 3) = -(√3 / 2) := by
  have h : 4 * π / 3 = π / 3 + π := by ring
  rw [h, sin_add_pi, sin_pi_div_three]

/-- The value of `cos 2t` one third of the period later. -/
theorem cos_two_mul_shift (s : ℝ) : cos (2 * (s + 2 * π / 3)) =
    -(1 / 2) * cos (2 * s) + √3 / 2 * sin (2 * s) := by
  rw [show 2 * (s + 2 * π / 3) = 2 * s + 4 * π / 3 by ring, cos_add, cos_two_thirds_period,
    sin_two_thirds_period]
  ring

/-- The value of `sin 2t` one third of the period later. -/
theorem sin_two_mul_shift (s : ℝ) : sin (2 * (s + 2 * π / 3)) =
    -(1 / 2) * sin (2 * s) - √3 / 2 * cos (2 * s) := by
  rw [show 2 * (s + 2 * π / 3) = 2 * s + 4 * π / 3 by ring, sin_add, cos_two_thirds_period,
    sin_two_thirds_period]
  ring

/-- The value of `cos 4t` in terms of `cos 2t`. -/
theorem cos_four_mul (s : ℝ) : cos (4 * s) = 2 * cos (2 * s) ^ 2 - 1 := by
  rw [show 4 * s = 2 * (2 * s) by ring, cos_two_mul (2 * s)]

/-- The value of `sin 4t` in terms of `sin 2t` and `cos 2t`. -/
theorem sin_four_mul (s : ℝ) : sin (4 * s) = 2 * sin (2 * s) * cos (2 * s) := by
  rw [show 4 * s = 2 * (2 * s) by ring, sin_two_mul (2 * s)]

/-- The value of `cos 4t` one third of the period later. -/
theorem cos_four_mul_shift (s : ℝ) : cos (4 * (s + 2 * π / 3)) =
    -(1 / 2) * (2 * cos (2 * s) ^ 2 - 1) - √3 / 2 * (2 * sin (2 * s) * cos (2 * s)) := by
  rw [show 4 * (s + 2 * π / 3) = 4 * s + 2 * π / 3 + 2 * π by ring, cos_add_two_pi, cos_add,
    cos_third_period, sin_third_period, cos_four_mul, sin_four_mul]
  ring

/-- The value of `sin 4t` one third of the period later. -/
theorem sin_four_mul_shift (s : ℝ) : sin (4 * (s + 2 * π / 3)) =
    -(1 / 2) * (2 * sin (2 * s) * cos (2 * s)) + √3 / 2 * (2 * cos (2 * s) ^ 2 - 1) := by
  rw [show 4 * (s + 2 * π / 3) = 4 * s + 2 * π / 3 + 2 * π by ring, sin_add_two_pi, sin_add,
    cos_third_period, sin_third_period, cos_four_mul, sin_four_mul]
  ring

/-- The sine of `2s + 2π/3` in terms of `sin 2s` and `cos 2s`. -/
theorem sin_two_mul_add_third (s : ℝ) : sin (2 * s + 2 * π / 3) =
    -(1 / 2) * sin (2 * s) + √3 / 2 * cos (2 * s) := by
  rw [sin_add, cos_third_period, sin_third_period]
  ring

/-- The cosine of `2s + 2π/3` in terms of `sin 2s` and `cos 2s`. -/
theorem cos_two_mul_add_third (s : ℝ) : cos (2 * s + 2 * π / 3) =
    -(1 / 2) * cos (2 * s) - √3 / 2 * sin (2 * s) := by
  rw [cos_add, cos_third_period, sin_third_period]
  ring

/-- The change of the distance to the axis after one third of the period. -/
theorem rad_add (s : ℝ) : rad (s + 2 * π / 3) - rad s =
    2 * √3 * sin (2 * s + 2 * π / 3) * (cos (2 * s + 2 * π / 3) - √3 / 2) := by
  have h3 := sqrt_three_sq
  have hSC := sin_sq_add_cos_sq (2 * s)
  rw [rad, rad, cos_two_mul_shift, cos_four_mul_shift, cos_four_mul, sin_two_mul_add_third,
    cos_two_mul_add_third]
  linear_combination (√3 / 2 * cos (2 * s) + √3 / 2 * sin (2 * s) * cos (2 * s)
    - 1 / 2 * (sin (2 * s) ^ 2 - cos (2 * s) ^ 2)) * h3 - 3 / 2 * hSC

/-- The change of the height after one third of the period. -/
theorem z_add (s : ℝ) : z (s + 2 * π / 3) - z s =
    4 * √3 * (2 * cos (2 * s + 2 * π / 3) ^ 2 - 1) - 6 * cos (2 * s + 2 * π / 3) := by
  have h3 := sqrt_three_sq
  have hSC := sin_sq_add_cos_sq (2 * s)
  rw [z, z, sin_two_mul_shift, sin_four_mul_shift, sin_four_mul, cos_two_mul_add_third]
  linear_combination (cos (2 * s) - 4 * sin (2 * s) * cos (2 * s)
    - 2 * √3 * sin (2 * s) ^ 2) * h3 - 6 * √3 * hSC

/-- Where the distance to the axis is the same after one third of the period. -/
theorem sin_eq_zero_or_cos_eq_of_rad_eq {s : ℝ} (h : rad (s + 2 * π / 3) = rad s) :
    sin (2 * s + 2 * π / 3) = 0 ∨ cos (2 * s + 2 * π / 3) = √3 / 2 := by
  have h1 := rad_add s
  rw [h, sub_self] at h1
  have h3 : (0 : ℝ) < √3 := sqrt_pos.2 (by norm_num)
  rcases mul_eq_zero.1 h1.symm with h2 | h2
  · rcases mul_eq_zero.1 h2 with h4 | h4
    · exact absurd h4 (by positivity)
    · exact Or.inl h4
  · exact Or.inr (by linarith)

/-- At a parameter `s` with `sin (2s + 2π/3) = 0` the curve is at the same distance from the axis
after one third of the period, and higher. -/
theorem pair_of_sin {s : ℝ} (h : sin (2 * s + 2 * π / 3) = 0) :
    rad (s + 2 * π / 3) = rad s ∧ z s < z (s + 2 * π / 3) := by
  have h1 := rad_add s
  have h2 := z_add s
  have h3 := three_halves_lt_sqrt_three
  have hc : cos (2 * s + 2 * π / 3) ^ 2 = 1 := by
    have := sin_sq_add_cos_sq (2 * s + 2 * π / 3)
    rw [h] at this
    linarith
  have hc1 := cos_le_one (2 * s + 2 * π / 3)
  rw [h] at h1
  rw [hc] at h2
  exact ⟨by linarith, by linarith⟩

/-- At a parameter `s` with `cos (2s + 2π/3) = √3/2` the curve is at the same distance from the
axis after one third of the period, and lower. -/
theorem pair_of_cos {s : ℝ} (h : cos (2 * s + 2 * π / 3) = √3 / 2) :
    rad (s + 2 * π / 3) = rad s ∧ z (s + 2 * π / 3) < z s := by
  have h1 := rad_add s
  have h2 := z_add s
  have h3 := sqrt_three_sq
  have h4 : (0 : ℝ) < √3 := sqrt_pos.2 (by norm_num)
  rw [h] at h1 h2
  refine ⟨by linarith, ?_⟩
  have : z (s + 2 * π / 3) - z s = -√3 := by
    rw [h2]
    linear_combination (2 * √3) * h3
  linarith

/-- The planar velocities at two parameters with the same point of the plane form a positive
pair exactly when the curve moves away from the axis faster at the first one. -/
theorem det_eq {s t : ℝ} (hr : rad s = rad t) (hc : cos (3 * s) = cos (3 * t))
    (hs : sin (3 * s) = sin (3 * t)) : dx s * dy t - dy s * dx t = 3 * rad s * (z s - z t) := by
  simp only [dx, dy, ← hr, ← hc, ← hs]
  linear_combination (3 * rad s * (z s - z t)) * sin_sq_add_cos_sq (3 * s)

/-! ### The passages through the double points -/

/-- The parameters at which the curve passes through a double point of its projection, in units
of `π / 12` and in increasing order. -/
def slotNum : Fin 16 → ℕ := ![2, 3, 4, 5, 7, 8, 9, 10, 14, 15, 16, 17, 19, 20, 21, 22]

/-- The parameters at which the curve passes through a double point of its projection, in
increasing order. -/
def slotAngle (i : Fin 16) : ℝ := slotNum i * π / 12

/-- The index of the other parameter with the same double point: the two parameters are one
third of the period apart. -/
def partner : Fin 16 → Fin 16 := ![7, 12, 13, 14, 9, 10, 11, 0, 15, 4, 5, 6, 1, 2, 3, 8]

/-- Whether the point of the curve at a parameter is the higher one of the two points over its
double point. -/
def isUpper : Fin 16 → Bool :=
  ![false, false, true, false, true, false, true, true, false, false, true, false, true, false,
    true, true]

/-- The other parameter of a double point is again paired with the first. -/
theorem partner_partner : ∀ i, partner (partner i) = i := by decide

/-- Of the two points over a double point exactly one is the higher one. -/
theorem isUpper_partner : ∀ i, isUpper (partner i) = !isUpper i := by decide

/-- The parameters of the passages are listed in increasing order. -/
theorem slotAngle_strictMono : StrictMono slotAngle := by
  have hn : StrictMono slotNum := by
    rw [Fin.strictMono_iff_lt_succ]
    decide
  intro i j h
  have h' : (slotNum i : ℝ) < slotNum j := by exact_mod_cast hn h
  have hpi := pi_pos
  unfold slotAngle
  nlinarith

/-- The listed parameters lie within one period. -/
theorem slotAngle_sub_lt (i j : Fin 16) : slotAngle i - slotAngle j < 2 * π := by
  have h1 : slotNum i ≤ 22 := by
    revert i
    decide
  have h2 : 2 ≤ slotNum j := by
    revert j
    decide
  have h1' : (slotNum i : ℝ) ≤ 22 := by exact_mod_cast h1
  have h2' : (2 : ℝ) ≤ slotNum j := by exact_mod_cast h2
  have hpi := pi_pos
  unfold slotAngle
  nlinarith

/-- Each of the eight residues modulo `24` at which the distance to the axis repeats after one
third of the period is a listed parameter, and so is the parameter one third of the period
later. -/
theorem exists_slotNum {r : ℤ} (hr : r = 2 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 14 ∨ r = 19 ∨ r = 20 ∨
    r = 21) : ∃ i : Fin 16, (slotNum i : ℤ) = r ∧
      ((slotNum (partner i) : ℤ) = r + 8 ∨ (slotNum (partner i) : ℤ) = r + 8 - 24) := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨8, by decide⟩
  · exact ⟨12, by decide⟩
  · exact ⟨13, by decide⟩
  · exact ⟨14, by decide⟩

/-- A parameter `N π / 12` with `N` one of the eight residues modulo `24`, and a parameter one
third of the period later, are a listed parameter and its partner, up to whole periods. -/
theorem exists_slot_of_num {s t : ℝ} {N : ℤ} (hs : s = N * π / 12)
    (ht : ∃ j : ℤ, t = s + 2 * π / 3 + j * (2 * π))
    (hN : N % 24 = 2 ∨ N % 24 = 7 ∨ N % 24 = 8 ∨ N % 24 = 9 ∨ N % 24 = 14 ∨ N % 24 = 19 ∨
      N % 24 = 20 ∨ N % 24 = 21) :
    ∃ i, (∃ k : ℤ, s = slotAngle i + k * (2 * π)) ∧
      ∃ k : ℤ, t = slotAngle (partner i) + k * (2 * π) := by
  obtain ⟨j, rfl⟩ := ht
  obtain ⟨i, hi, hp⟩ := exists_slotNum hN
  have hN' : (N : ℝ) = ((N % 24 : ℤ) : ℝ) + 24 * ((N / 24 : ℤ) : ℝ) := by
    exact_mod_cast (Int.emod_add_mul_ediv N 24).symm
  have hi' : (slotNum i : ℝ) = ((N % 24 : ℤ) : ℝ) := by exact_mod_cast hi
  refine ⟨i, ⟨N / 24, ?_⟩, ?_⟩
  · rw [hs, slotAngle]
    linear_combination (π / 12) * hN' - (π / 12) * hi'
  · rcases hp with hp | hp
    · have hp' : (slotNum (partner i) : ℝ) = ((N % 24 : ℤ) : ℝ) + 8 := by exact_mod_cast hp
      refine ⟨N / 24 + j, ?_⟩
      rw [hs, slotAngle]
      push_cast
      linear_combination (π / 12) * hN' - (π / 12) * hp'
    · have hp' : (slotNum (partner i) : ℝ) = ((N % 24 : ℤ) : ℝ) + 8 - 24 := by exact_mod_cast hp
      refine ⟨N / 24 + j + 1, ?_⟩
      rw [hs, slotAngle]
      push_cast
      linear_combination (π / 12) * hN' - (π / 12) * hp'

/-- A parameter at which the distance to the axis repeats after one third of the period, and a
parameter one third of the period later, are a listed parameter and its partner, up to whole
periods. -/
theorem exists_slot {s t : ℝ} (h : rad (s + 2 * π / 3) = rad s)
    (ht : ∃ j : ℤ, t = s + 2 * π / 3 + j * (2 * π)) :
    ∃ i, (∃ k : ℤ, s = slotAngle i + k * (2 * π)) ∧
      ∃ k : ℤ, t = slotAngle (partner i) + k * (2 * π) := by
  rcases sin_eq_zero_or_cos_eq_of_rad_eq h with h1 | h1
  · obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 h1
    refine exists_slot_of_num (N := 6 * n - 4) ?_ ht (by omega)
    push_cast
    linear_combination (-(1 / 2 : ℝ)) * hn
  · rw [← cos_pi_div_six, cos_eq_cos_iff] at h1
    obtain ⟨k, hk | hk⟩ := h1
    · refine exists_slot_of_num (N := -3 - 12 * k) ?_ ht (by omega)
      push_cast
      linear_combination (-(1 / 2 : ℝ)) * hk
    · refine exists_slot_of_num (N := 12 * k - 5) ?_ ht (by omega)
      push_cast
      linear_combination (1 / 2 : ℝ) * hk

/-- The double points of the projection: two different points of the circle with the same first
two coordinates are the points of parameters `slotAngle i` and `slotAngle (partner i)` for some
index `i`. -/
theorem double_point {s t : ℝ} (hx : x s = x t) (hy : y s = y t)
    (hne : ¬ (sin s = sin t ∧ cos s = cos t)) :
    ∃ i, (sin s = sin (slotAngle i) ∧ cos s = cos (slotAngle i)) ∧
      sin t = sin (slotAngle (partner i)) ∧ cos t = cos (slotAngle (partner i)) := by
  have key : ∀ {u v : ℝ} (i : Fin 16), (∃ k : ℤ, u = slotAngle i + k * (2 * π)) →
      (∃ k : ℤ, v = slotAngle (partner i) + k * (2 * π)) →
      (sin u = sin (slotAngle i) ∧ cos u = cos (slotAngle i)) ∧
        sin v = sin (slotAngle (partner i)) ∧ cos v = cos (slotAngle (partner i)) := by
    rintro u v i ⟨k, rfl⟩ ⟨l, rfl⟩
    exact ⟨⟨sin_add_int_mul_two_pi _ _, cos_add_int_mul_two_pi _ _⟩,
      sin_add_int_mul_two_pi _ _, cos_add_int_mul_two_pi _ _⟩
  obtain ⟨hr, hc3, hs3⟩ := planar_eq hx hy
  obtain ⟨k, hk⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq hc3 hs3
  have hk' : (k : ℝ) = ((k % 3 : ℤ) : ℝ) + 3 * ((k / 3 : ℤ) : ℝ) := by
    exact_mod_cast (Int.emod_add_mul_ediv k 3).symm
  have h3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases h3 with h3 | h3 | h3
  · -- the same point of the circle
    exfalso
    rw [h3] at hk'
    have e : s = t + (k / 3 : ℤ) * (2 * π) := by
      push_cast at hk' ⊢
      linear_combination (1 / 3 : ℝ) * hk + (2 * π / 3) * hk'
    exact hne ⟨by rw [e, sin_add_int_mul_two_pi], by rw [e, cos_add_int_mul_two_pi]⟩
  · -- `s` is one third of the period after `t`
    rw [h3] at hk'
    have e : s = t + 2 * π / 3 + (k / 3 : ℤ) * (2 * π) := by
      push_cast at hk' ⊢
      linear_combination (1 / 3 : ℝ) * hk + (2 * π / 3) * hk'
    have hr' : rad (t + 2 * π / 3) = rad t := by
      rw [← hr, e]
      exact (rad_periodic.int_mul (k / 3) _).symm
    obtain ⟨i, hi, hi'⟩ := exists_slot hr' ⟨k / 3, e⟩
    have := key (partner i) (u := s) (v := t) hi' (by rw [partner_partner]; exact hi)
    exact ⟨partner i, this⟩
  · -- `t` is one third of the period after `s`
    rw [h3] at hk'
    have e : t = s + 2 * π / 3 + (-(k / 3) - 1 : ℤ) * (2 * π) := by
      push_cast at hk' ⊢
      linear_combination (-(1 / 3 : ℝ)) * hk - (2 * π / 3) * hk'
    have hr' : rad (s + 2 * π / 3) = rad s := by
      rw [hr, e]
      exact (rad_periodic.int_mul (-(k / 3) - 1) _).symm
    obtain ⟨i, hi, hi'⟩ := exists_slot hr' ⟨-(k / 3) - 1, e⟩
    exact ⟨i, key i hi hi'⟩

/-! ### The two points over each double point -/

/-- Two parameters `u`, `v` with `cos (2u + 2π/3) = √3/2` and `v` one third of the period after
`u` lie over the same point of the plane, the first is the higher one, and the planar velocities
at `u` and `v` form a positive pair. -/
theorem upper_pair_of_cos {u v : ℝ} (h : cos (2 * u + 2 * π / 3) = √3 / 2)
    (hv : ∃ k : ℤ, v = u + 2 * π / 3 + k * (2 * π)) :
    (x u = x v ∧ y u = y v) ∧ z v < z u ∧ 0 < dx u * dy v - dy u * dx v := by
  obtain ⟨k, rfl⟩ := hv
  obtain ⟨h1, h2⟩ := pair_of_cos h
  have hr : rad u = rad (u + 2 * π / 3 + k * (2 * π)) := by
    rw [rad_periodic.int_mul k, h1]
  have hz : z (u + 2 * π / 3 + k * (2 * π)) = z (u + 2 * π / 3) := z_periodic.int_mul k _
  have e : 3 * (u + 2 * π / 3 + k * (2 * π)) = 3 * u + (3 * k + 1 : ℤ) * (2 * π) := by
    push_cast
    ring
  have hc : cos (3 * u) = cos (3 * (u + 2 * π / 3 + k * (2 * π))) := by
    rw [e, cos_add_int_mul_two_pi]
  have hs : sin (3 * u) = sin (3 * (u + 2 * π / 3 + k * (2 * π))) := by
    rw [e, sin_add_int_mul_two_pi]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [x]
    rw [← hr, ← hc]
  · simp only [y]
    rw [← hr, ← hs]
  · rw [hz]
    exact h2
  · rw [det_eq hr hc hs, hz]
    exact mul_pos (mul_pos (by norm_num) (rad_pos u)) (by linarith)

/-- Two parameters `u`, `v` with `sin (2v + 2π/3) = 0` and `u` one third of the period after `v`
lie over the same point of the plane, the first is the higher one, and the planar velocities at
`u` and `v` form a positive pair. -/
theorem upper_pair_of_sin {u v : ℝ} (h : sin (2 * v + 2 * π / 3) = 0)
    (hu : ∃ k : ℤ, u = v + 2 * π / 3 + k * (2 * π)) :
    (x u = x v ∧ y u = y v) ∧ z v < z u ∧ 0 < dx u * dy v - dy u * dx v := by
  obtain ⟨k, rfl⟩ := hu
  obtain ⟨h1, h2⟩ := pair_of_sin h
  have hr : rad (v + 2 * π / 3 + k * (2 * π)) = rad v := by
    rw [rad_periodic.int_mul k, h1]
  have hz : z (v + 2 * π / 3 + k * (2 * π)) = z (v + 2 * π / 3) := z_periodic.int_mul k _
  have e : 3 * (v + 2 * π / 3 + k * (2 * π)) = 3 * v + (3 * k + 1 : ℤ) * (2 * π) := by
    push_cast
    ring
  have hc : cos (3 * (v + 2 * π / 3 + k * (2 * π))) = cos (3 * v) := by
    rw [e, cos_add_int_mul_two_pi]
  have hs : sin (3 * (v + 2 * π / 3 + k * (2 * π))) = sin (3 * v) := by
    rw [e, sin_add_int_mul_two_pi]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [x]
    rw [hr, hc]
  · simp only [y]
    rw [hr, hs]
  · rw [hz]
    exact h2
  · rw [det_eq hr hc hs, hz, hr]
    exact mul_pos (mul_pos (by norm_num) (rad_pos v)) (by linarith)

/-- A parameter `n π / 12` with `2n + 8 ≡ ± 2` modulo `24` satisfies
`cos (2s + 2π/3) = √3/2`. -/
theorem cos_of_num {n : ℕ} {m : ℤ}
    (h : (2 * n + 8 : ℤ) = 24 * m + 2 ∨ (2 * n + 8 : ℤ) = 24 * m - 2) :
    cos (2 * (n * π / 12) + 2 * π / 3) = √3 / 2 := by
  rw [← cos_pi_div_six, cos_eq_cos_iff]
  rcases h with h | h
  · have h' : (2 * n + 8 : ℝ) = 24 * m + 2 := by exact_mod_cast h
    refine ⟨-m, Or.inl ?_⟩
    push_cast
    linear_combination (-(π / 12)) * h'
  · have h' : (2 * n + 8 : ℝ) = 24 * m - 2 := by exact_mod_cast h
    refine ⟨m, Or.inr ?_⟩
    linear_combination (π / 12) * h'

/-- A parameter `n π / 12` with `2n + 8` a multiple of `12` satisfies `sin (2s + 2π/3) = 0`. -/
theorem sin_of_num {n : ℕ} {m : ℤ} (h : (2 * n + 8 : ℤ) = 12 * m) :
    sin (2 * (n * π / 12) + 2 * π / 3) = 0 := by
  have h' : (2 * n + 8 : ℝ) = 12 * m := by exact_mod_cast h
  rw [sin_eq_zero_iff]
  exact ⟨m, by linear_combination (-(π / 12)) * h'⟩

/-- The parameters `n π / 12` and `n' π / 12` with `n' = n + 8 + 24 k` are one third of the
period apart, up to whole periods. -/
theorem shift_of_num {n n' : ℕ} {k : ℤ} (h : (n' : ℤ) = n + 8 + 24 * k) :
    (n' : ℝ) * π / 12 = n * π / 12 + 2 * π / 3 + k * (2 * π) := by
  have h' : (n' : ℝ) = n + 8 + 24 * k := by exact_mod_cast h
  linear_combination (π / 12) * h'

/-- The two points over each double point: the two parameters have the same first two
coordinates, the parameter marked by `isUpper` is the higher one, and the planar velocities at
it and at the lower parameter form a positive pair. -/
theorem upper_pair : ∀ i, isUpper i = true →
    (x (slotAngle i) = x (slotAngle (partner i)) ∧ y (slotAngle i) = y (slotAngle (partner i))) ∧
      z (slotAngle (partner i)) < z (slotAngle i) ∧
      0 < dx (slotAngle i) * dy (slotAngle (partner i))
        - dy (slotAngle i) * dx (slotAngle (partner i)) := by
  intro i hi
  fin_cases i
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact upper_pair_of_sin (sin_of_num (n := 20) (m := 4) (by norm_num))
      ⟨-1, shift_of_num (n := 20) (n' := 4) (by norm_num)⟩
  · exact absurd hi (by decide)
  · exact upper_pair_of_cos (cos_of_num (n := 7) (m := 1) (Or.inr (by norm_num)))
      ⟨0, shift_of_num (n := 7) (n' := 15) (by norm_num)⟩
  · exact absurd hi (by decide)
  · exact upper_pair_of_cos (cos_of_num (n := 9) (m := 1) (Or.inl (by norm_num)))
      ⟨0, shift_of_num (n := 9) (n' := 17) (by norm_num)⟩
  · exact upper_pair_of_sin (sin_of_num (n := 2) (m := 1) (by norm_num))
      ⟨0, shift_of_num (n := 2) (n' := 10) (by norm_num)⟩
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact upper_pair_of_sin (sin_of_num (n := 8) (m := 2) (by norm_num))
      ⟨0, shift_of_num (n := 8) (n' := 16) (by norm_num)⟩
  · exact absurd hi (by decide)
  · exact upper_pair_of_cos (cos_of_num (n := 19) (m := 2) (Or.inr (by norm_num)))
      ⟨-1, shift_of_num (n := 19) (n' := 3) (by norm_num)⟩
  · exact absurd hi (by decide)
  · exact upper_pair_of_cos (cos_of_num (n := 21) (m := 2) (Or.inl (by norm_num)))
      ⟨-1, shift_of_num (n := 21) (n' := 5) (by norm_num)⟩
  · exact upper_pair_of_sin (sin_of_num (n := 14) (m := 3) (by norm_num))
      ⟨0, shift_of_num (n := 14) (n' := 22) (by norm_num)⟩

/-- The two parameters of a double point have the same first two coordinates. -/
theorem upper_xy (i : Fin 16) (hi : isUpper i = true) :
    x (slotAngle i) = x (slotAngle (partner i)) ∧ y (slotAngle i) = y (slotAngle (partner i)) :=
  (upper_pair i hi).1

/-- At the parameters marked by `isUpper` the curve is above its other point over the same
double point. -/
theorem upper_z (i : Fin 16) (hi : isUpper i = true) :
    z (slotAngle (partner i)) < z (slotAngle i) :=
  (upper_pair i hi).2.1

/-- All crossings are positive: the planar velocities at the upper and at the lower parameter
of a double point form a positive pair. -/
theorem upper_det (i : Fin 16) (hi : isUpper i = true) :
    0 < dx (slotAngle i) * dy (slotAngle (partner i))
      - dy (slotAngle i) * dx (slotAngle (partner i)) :=
  (upper_pair i hi).2.2

/-- The curve is injective modulo its period: two parameters with the same three coordinates are
the same point of the circle. -/
theorem eq_of_xyz_eq {s t : ℝ} (hx : x s = x t) (hy : y s = y t) (hz : z s = z t) :
    sin s = sin t ∧ cos s = cos t := by
  by_contra hne
  obtain ⟨i, ⟨hs1, hs2⟩, ht1, ht2⟩ := double_point hx hy hne
  obtain ⟨k, hk⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq hs2 hs1
  obtain ⟨l, hl⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq ht2 ht1
  have e1 : z s = z (slotAngle i) := by
    rw [show s = slotAngle i + k * (2 * π) by linarith]
    exact z_periodic.int_mul k _
  have e2 : z t = z (slotAngle (partner i)) := by
    rw [show t = slotAngle (partner i) + l * (2 * π) by linarith]
    exact z_periodic.int_mul l _
  rw [e1, e2] at hz
  cases hi : isUpper i
  · have h1 : isUpper (partner i) = true := by rw [isUpper_partner, hi]; rfl
    have h2 := upper_z (partner i) h1
    rw [partner_partner] at h2
    exact absurd hz h2.ne
  · exact absurd hz (upper_z i hi).ne'

end PretzelCurve

open PretzelCurve

/-! ### The knot -/

/-- The closed curve with the coordinates `x`, `y`, `z` of `Knot.PretzelCurve`. -/
def pretzelCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[x t, y t, z t]

/-- The curve is smooth. -/
theorem contDiff_pretzelCurve : ContDiff ℝ ∞ pretzelCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_x
  · exact contDiff_y
  · exact contDiff_z

/-- The curve has period `2π`. -/
theorem periodic_pretzelCurve : Function.Periodic pretzelCurve (2 * π) := fun t => by
  simp only [pretzelCurve, x_periodic t, y_periodic t, z_periodic t]

/-- The velocity of the curve vanishes nowhere. -/
theorem deriv_pretzelCurve_ne_zero (t : ℝ) : deriv pretzelCurve t ≠ 0 := by
  intro h0
  have h := (contDiff_pretzelCurve.differentiable (by simp) t).hasDerivAt
  rw [h0, hasDerivAt_euclidean_iff] at h
  have h1 : dx t = 0 := (hasDerivAt_x t).unique (h 0)
  have h2 : dy t = 0 := (hasDerivAt_y t).unique (h 1)
  rcases velocity_ne_zero t with h3 | h3
  · exact h3 h1
  · exact h3 h2

/-- The curve is injective modulo its period. -/
theorem pretzelCurve_injective {s t : ℝ} (h : pretzelCurve s = pretzelCurve t) :
    ∃ k : ℤ, s - t = k * (2 * π) := by
  have h0 : x s = x t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : y s = y t := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : z s = z t := congrFun (congrArg WithLp.ofLp h) 2
  obtain ⟨hs, hc⟩ := eq_of_xyz_eq h0 h1 h2
  exact exists_int_sub_eq_of_cos_eq_of_sin_eq hc hs

/-- An explicit pretzel knot `P(-2, 3, 3)` in `ℝ³`: the closed braid on three strands
parametrized by `Knot.pretzelCurve`. -/
def pretzelBraid : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => pretzelCurve) (fun _ => contDiff_pretzelCurve)
    (fun _ => periodic_pretzelCurve) (fun _ => deriv_pretzelCurve_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, pretzelCurve_injective h⟩)

/-- The index in `Knot.PretzelCurve.slotAngle` of the parameter at which a dart of the code
`Diagram.pretzel [-2, 3, 3]` sits: the darts `0`, `2` of the eight crossings sit at the indices
`7`, `15`, `11`, `5`, `9`, `1`, `13`, `3`, and the darts `1`, `3` at the indices `0`, `8`, `6`,
`10`, `4`, `12`, `2`, `14`. -/
def pretzelBraidSlot (d : (Diagram.pretzel [-2, 3, 3]).Dart) : Fin 16 :=
  if d.2 = 0 ∨ d.2 = 2 then ![7, 15, 11, 5, 9, 1, 13, 3] (Fin.cast (by decide) d.1)
  else ![0, 8, 6, 10, 4, 12, 2, 14] (Fin.cast (by decide) d.1)

set_option maxRecDepth 100000 in
/-- The direction of the code `Diagram.pretzel [-2, 3, 3]` given by the curve: the curve leaves
the two crossings of the first band at the darts `0, 1` and `2, 3`, the three crossings of the
second band at the darts `1, 2`, and the three crossings of the third band at the darts
`3, 0`. -/
def pretzelBraidOrientation : (Diagram.pretzel [-2, 3, 3]).Orientation where
  out d := decide (d.2 = (![0, 2, 1, 1, 1, 3, 3, 3] : Fin 8 → ZMod 4) (Fin.cast (by decide) d.1) ∨
    d.2 = (![0, 2, 1, 1, 1, 3, 3, 3] : Fin 8 → ZMod 4) (Fin.cast (by decide) d.1) + 1)
  out_edge := by decide
  out_opp := by decide
  loopDir _ := false

set_option maxRecDepth 100000 in
/-- The pretzel diagram `P(-2, 3, 3)`, directed by `Knot.pretzelBraidOrientation`, is a diagram
of the knot `Knot.pretzelBraid`: it is the code of its vertical projection. -/
theorem isDiagramOf_pretzelBraid :
    (Diagram.pretzel [-2, 3, 3]).IsDiagramOf pretzelBraidOrientation pretzelBraid :=
  Diagram.PD.isDiagramOf_of_slots pretzelBraid (fun _ => rfl) hasDerivAt_x hasDerivAt_y
    velocity_ne_zero slotAngle_strictMono slotAngle_sub_lt partner_partner
    (fun _ _ => double_point) (sgn := fun _ => true) isUpper_partner (fun _ => rfl) upper_xy
    upper_z (fun i hi => ⟨fun _ => upper_det i hi, fun h => absurd h (by decide)⟩)
    (slot := pretzelBraidSlot) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- The pretzel diagram `P(-2, 3, 3)`, directed by `Knot.pretzelBraidOrientation`, is a diagram
of the image of `Knot.pretzelBraid` in the 3-sphere. -/
theorem isDiagramOfSphere_pretzelBraid :
    (Diagram.pretzel [-2, 3, 3]).IsDiagramOfSphere pretzelBraidOrientation pretzelBraid.toSphere :=
  ⟨pretzelBraid, Link.IsotopicB.refl _, isDiagramOf_pretzelBraid⟩

end Knot
