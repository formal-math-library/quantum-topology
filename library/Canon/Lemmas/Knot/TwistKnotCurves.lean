/-
Explicit closed curves in the knot types of twist knots: coordinates, velocities and double points
of their projections.
-/
import Canon.Lemmas.Knot.FigureEightCurve
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Closed curves with first coordinate `cos 2t`, curves in the knot types `5_2` and `6_1`,
and the projection of the figure-eight curve

A closed curve `t ↦ (cos 2t, y t, z t)` runs four times between the lines `x = 1` and `x = -1`:
it is a plat on four strands.  Two parameters `s`, `t` with the same first coordinate satisfy
`(cos t, sin t) = (± cos s, ± sin s)`, so the double points of the projection to the plane of the
first two coordinates come in three kinds: pairs `{t, π - t}`, pairs `{t, -t}` and pairs
`{t, t + π}`.  The namespace `Knot.PlatCurve` contains this case distinction and, for each kind,
the identification of the two parameters with explicit angles.

## The knot `5_2`

The closed curve of the namespace `Knot.FiveTwoCurve` has the coordinates

* `x = cos 2t`,
* `y = cos t (6 sin t - 1) (3 sin t - 1) (2 sin t - 1) - sin t (19 - 15 cos 2t)`,
* `z = -2 cos t (4 sin t - 1) (5 sin t - 2) - sin t (25 + 70 cos 2t)`.

Its projection to the plane of the first two coordinates has five double points: three between
the parameters `t` and `π - t` with `sin t = 1/6, 1/3, 1/2`, one between the parameters `t` and
`-t` with `cos t = 2/3`, and one between the parameters `3π/4` and `7π/4`.  Along the curve the
ten passages through the double points are alternately lower and upper passages, and all five
crossings are positive.  The ten parameters are listed in increasing order as
`Knot.FiveTwoCurve.slotAngle`.

## The knot `6_1`

The closed curve of the namespace `Knot.SixOneCurve` has the coordinates

* `x = cos 2t`,
* `y = cos t (8 sin t - 1) (6 sin t - 1) (4 sin t - 1) (2 sin t - 1) + sin t (167 - 166 cos 2t)`,
* `z = -cos t (7 sin t - 1) (5 sin t - 1) (3 sin t - 1) + sin t (36 + 78 cos 2t)`.

Its projection has six double points: four between the parameters `t` and `π - t` with
`sin t = 1/8, 1/6, 1/4, 1/2`, one between the parameters `t` and `-t` with `cos t = 3/4`, and one
between the parameters `3π/4` and `7π/4`.  The twelve passages are alternately upper and lower
passages; the first four crossings are positive and the last two are negative.  The twelve
parameters are listed in increasing order as `Knot.SixOneCurve.slotAngle`.

## The figure-eight knot

The namespace `Knot.FigureEightProjection` describes the projection of the figure-eight curve
`t ↦ ((2 + cos 2t) cos 3t, (2 + cos 2t) sin 3t, sin 4t)` of `Knot.figureEightCurve` to the plane
of the first two coordinates.  It has four double points: two between parameters `t` and `π - t`
with `cos² t = 3/4`, and two between parameters `t` and `-t` with `sin² t = 3/4`.  The eight
passages, at the parameters `π/6`, `π/3`, `2π/3`, `5π/6`, `7π/6`, `4π/3`, `5π/3`, `11π/6`, are
alternately upper and lower passages, and two crossings are positive and two are negative.  The
eight parameters are listed as `Knot.FigureEightProjection.slotAngle`.

Everything here is stated for plain real functions.
-/

open Real

open scoped ContDiff

noncomputable section

namespace Knot

namespace PlatCurve

/-- The first coordinate in terms of the sine. -/
theorem cos_two_mul_eq (t : ℝ) : cos (2 * t) = 1 - 2 * sin t ^ 2 := by
  rw [cos_two_mul, cos_sq']
  ring

/-- Two parameters with the same value of `cos 2t` have the same cosine and sine up to signs. -/
theorem cases_of_cos_two_mul_eq {s t : ℝ} (h : cos (2 * s) = cos (2 * t)) :
    (cos t = cos s ∨ cos t = -cos s) ∧ (sin t = sin s ∨ sin t = -sin s) := by
  rw [cos_two_mul_eq, cos_two_mul_eq] at h
  have hs : sin t ^ 2 = sin s ^ 2 := by linarith
  have hc : cos t ^ 2 = cos s ^ 2 := by
    have h1 := sin_sq_add_cos_sq s
    have h2 := sin_sq_add_cos_sq t
    linarith
  exact ⟨sq_eq_sq_iff_eq_or_eq_neg.1 hc, sq_eq_sq_iff_eq_or_eq_neg.1 hs⟩

/-- Two angles with the same sine and with positive cosines have the same cosine. -/
theorem cos_eq_of_sin_eq_of_pos {u v : ℝ} (h : sin u = sin v) (hu : 0 < cos u) (hv : 0 < cos v) :
    cos u = cos v := by
  have h1 := sin_sq_add_cos_sq u
  have h2 := sin_sq_add_cos_sq v
  rw [h] at h1
  exact (sq_eq_sq₀ hu.le hv.le).1 (by linarith)

/-- Two angles with the same cosine and with positive sines have the same sine. -/
theorem sin_eq_of_cos_eq_of_pos {u v : ℝ} (h : cos u = cos v) (hu : 0 < sin u) (hv : 0 < sin v) :
    sin u = sin v := by
  have h1 := sin_sq_add_cos_sq u
  have h2 := sin_sq_add_cos_sq v
  rw [h] at h1
  exact (sq_eq_sq₀ hu.le hv.le).1 (by linarith)

/-- The cosine of `arcsin σ` is positive for `-1 < σ < 1`. -/
theorem cos_arcsin_pos {σ : ℝ} (h1 : -1 < σ) (h2 : σ < 1) : 0 < cos (arcsin σ) := by
  rw [cos_arcsin]
  exact sqrt_pos.2 (by nlinarith)

/-- The sine of `arccos γ` is positive for `-1 < γ < 1`. -/
theorem sin_arccos_pos {γ : ℝ} (h1 : -1 < γ) (h2 : γ < 1) : 0 < sin (arccos γ) := by
  rw [sin_arccos]
  exact sqrt_pos.2 (by nlinarith)

/-- A pair `{t, π - t}`: two parameters with the same sine `σ` and opposite nonzero cosines are
the points `arcsin σ` and `π - arcsin σ` of the circle, in one of the two orders. -/
theorem arcsin_pair {σ : ℝ} (h1 : -1 < σ) (h2 : σ < 1) {s t : ℝ} (hs : sin s = σ)
    (hc : cos s ≠ 0) (ht : sin t = sin s) (ht' : cos t = -cos s) :
    ((sin s = sin (arcsin σ) ∧ cos s = cos (arcsin σ)) ∧
        sin t = sin (π - arcsin σ) ∧ cos t = cos (π - arcsin σ)) ∨
      ((sin s = sin (π - arcsin σ) ∧ cos s = cos (π - arcsin σ)) ∧
        sin t = sin (arcsin σ) ∧ cos t = cos (arcsin σ)) := by
  have e1 : sin (arcsin σ) = σ := sin_arcsin h1.le h2.le
  have e2 := cos_arcsin_pos h1 h2
  rw [sin_pi_sub, cos_pi_sub, e1]
  rcases lt_or_gt_of_ne hc with h | h
  · right
    have e3 : cos t = cos (arcsin σ) :=
      cos_eq_of_sin_eq_of_pos (by rw [ht, hs, e1]) (by rw [ht']; linarith) e2
    exact ⟨⟨hs, by rw [← e3, ht', neg_neg]⟩, by rw [ht, hs], e3⟩
  · left
    have e3 : cos s = cos (arcsin σ) := cos_eq_of_sin_eq_of_pos (by rw [hs, e1]) h e2
    exact ⟨⟨hs, e3⟩, by rw [ht, hs], by rw [ht', e3]⟩

/-- A pair `{t, -t}`: two parameters with the same cosine `γ` and opposite nonzero sines are the
points `arccos γ` and `2π - arccos γ` of the circle, in one of the two orders. -/
theorem arccos_pair {γ : ℝ} (h1 : -1 < γ) (h2 : γ < 1) {s t : ℝ} (hs : cos s = γ)
    (hc : sin s ≠ 0) (ht : cos t = cos s) (ht' : sin t = -sin s) :
    ((sin s = sin (arccos γ) ∧ cos s = cos (arccos γ)) ∧
        sin t = sin (2 * π - arccos γ) ∧ cos t = cos (2 * π - arccos γ)) ∨
      ((sin s = sin (2 * π - arccos γ) ∧ cos s = cos (2 * π - arccos γ)) ∧
        sin t = sin (arccos γ) ∧ cos t = cos (arccos γ)) := by
  have e1 : cos (arccos γ) = γ := cos_arccos h1.le h2.le
  have e2 := sin_arccos_pos h1 h2
  rw [sin_two_pi_sub, cos_two_pi_sub, e1]
  rcases lt_or_gt_of_ne hc with h | h
  · right
    have e3 : sin t = sin (arccos γ) :=
      sin_eq_of_cos_eq_of_pos (by rw [ht, hs, e1]) (by rw [ht']; linarith) e2
    exact ⟨⟨by rw [← e3, ht', neg_neg], hs⟩, e3, by rw [ht, hs]⟩
  · left
    have e3 : sin s = sin (arccos γ) := sin_eq_of_cos_eq_of_pos (by rw [hs, e1]) h e2
    exact ⟨⟨e3, hs⟩, by rw [ht', e3], by rw [ht, hs]⟩

/-- The sine of `3π/4`. -/
theorem sin_three_pi_div_four : sin (3 * π / 4) = √2 / 2 := by
  rw [show 3 * π / 4 = π - π / 4 by ring, sin_pi_sub, sin_pi_div_four]

/-- The cosine of `3π/4`. -/
theorem cos_three_pi_div_four : cos (3 * π / 4) = -(√2 / 2) := by
  rw [show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four]

/-- The sine of `7π/4`. -/
theorem sin_seven_pi_div_four : sin (7 * π / 4) = -(√2 / 2) := by
  rw [show 7 * π / 4 = 2 * π - π / 4 by ring, sin_two_pi_sub, sin_pi_div_four]

/-- The cosine of `7π/4`. -/
theorem cos_seven_pi_div_four : cos (7 * π / 4) = √2 / 2 := by
  rw [show 7 * π / 4 = 2 * π - π / 4 by ring, cos_two_pi_sub, cos_pi_div_four]

/-- A pair `{t, t + π}` on the line `sin t = -cos t`: two antipodal parameters with
`sin s = -cos s` are the points `3π/4` and `7π/4` of the circle, in one of the two orders. -/
theorem diagonal_pair {s t : ℝ} (hs : sin s = -cos s) (ht : sin t = -sin s)
    (ht' : cos t = -cos s) :
    ((sin s = sin (3 * π / 4) ∧ cos s = cos (3 * π / 4)) ∧
        sin t = sin (7 * π / 4) ∧ cos t = cos (7 * π / 4)) ∨
      ((sin s = sin (7 * π / 4) ∧ cos s = cos (7 * π / 4)) ∧
        sin t = sin (3 * π / 4) ∧ cos t = cos (3 * π / 4)) := by
  rw [sin_three_pi_div_four, cos_three_pi_div_four, sin_seven_pi_div_four,
    cos_seven_pi_div_four]
  have h1 := sin_sq_add_cos_sq s
  rw [hs] at h1
  have h2 : cos s ^ 2 = (√2 / 2) ^ 2 := by
    rw [div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
  · right
    exact ⟨⟨by rw [hs, h], h⟩, by rw [ht, hs, h, neg_neg], by rw [ht', h]⟩
  · left
    exact ⟨⟨by rw [hs, h, neg_neg], h⟩, by rw [ht, hs, h, neg_neg], by rw [ht', h, neg_neg]⟩

/-- The cosines and sines of `3π/4` and `7π/4` in terms of one positive number `r` with
`r² = 1/2`. -/
theorem diagonal_coords : ∃ r : ℝ, 0 < r ∧ r ^ 2 = 1 / 2 ∧ sin (3 * π / 4) = r ∧
    cos (3 * π / 4) = -r ∧ sin (7 * π / 4) = -r ∧ cos (7 * π / 4) = r := by
  refine ⟨√2 / 2, by positivity, ?_, sin_three_pi_div_four, cos_three_pi_div_four,
    sin_seven_pi_div_four, cos_seven_pi_div_four⟩
  rw [div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-! ### Comparison of angles -/

/-- `arcsin x < π/4` for `x < √2/2`. -/
theorem arcsin_lt_pi_div_four {x : ℝ} (h : x < √2 / 2) : arcsin x < π / 4 := by
  rw [arcsin_lt_iff_lt_sin' ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, sin_pi_div_four]
  exact h

/-- `π/4 < arcsin x` for `√2/2 < x`. -/
theorem pi_div_four_lt_arcsin {x : ℝ} (h : √2 / 2 < x) : π / 4 < arcsin x := by
  rw [lt_arcsin_iff_sin_lt' ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, sin_pi_div_four]
  exact h

/-- `π/4 < arccos x` for `x < √2/2`. -/
theorem pi_div_four_lt_arccos {x : ℝ} (h : x < √2 / 2) : π / 4 < arccos x := by
  rw [arccos_eq_pi_div_two_sub_arcsin]
  linarith [arcsin_lt_pi_div_four h]

/-- `arccos x < π/4` for `√2/2 < x`. -/
theorem arccos_lt_pi_div_four {x : ℝ} (h : √2 / 2 < x) : arccos x < π / 4 := by
  rw [arccos_eq_pi_div_two_sub_arcsin]
  linarith [pi_div_four_lt_arcsin h]

/-- `arcsin (1/2) ≤ π/6`. -/
theorem arcsin_one_half_le : arcsin (1 / 2) ≤ π / 6 := by
  rw [arcsin_le_iff_le_sin' ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, sin_pi_div_six]

/-- `π/6 < arccos x` for `x < √3/2`. -/
theorem pi_div_six_lt_arccos {x : ℝ} (h : x < √3 / 2) : π / 6 < arccos x := by
  have h1 : arcsin x < π / 3 := by
    rw [arcsin_lt_iff_lt_sin' ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, sin_pi_div_three]
    exact h
  rw [arccos_eq_pi_div_two_sub_arcsin]
  linarith

end PlatCurve

namespace FiveTwoCurve

/-- The second coordinate as a polynomial in `c = cos t` and `s = sin t`. -/
def planar (c s : ℝ) : ℝ := c * ((6 * s - 1) * (3 * s - 1) * (2 * s - 1)) - s * (4 + 30 * s ^ 2)

/-- The third coordinate as a polynomial in `c = cos t` and `s = sin t`. -/
def height (c s : ℝ) : ℝ := -2 * c * ((4 * s - 1) * (5 * s - 2)) - s * (95 - 140 * s ^ 2)

/-- The derivative of the second coordinate as a polynomial in `c = cos t` and `s = sin t`. -/
def planarDeriv (c s : ℝ) : ℝ :=
  -s * ((6 * s - 1) * (3 * s - 1) * (2 * s - 1)) +
    c * (c * (108 * s ^ 2 - 72 * s + 11) - (4 + 90 * s ^ 2))

/-- The first coordinate of the curve. -/
def x (t : ℝ) : ℝ := cos (2 * t)

/-- The second coordinate of the curve. -/
def y (t : ℝ) : ℝ := planar (cos t) (sin t)

/-- The third coordinate (the height) of the curve. -/
def z (t : ℝ) : ℝ := height (cos t) (sin t)

/-- The derivative of the first coordinate. -/
def dx (t : ℝ) : ℝ := -(4 * sin t * cos t)

/-- The derivative of the second coordinate. -/
def dy (t : ℝ) : ℝ := planarDeriv (cos t) (sin t)

/-- The second coordinate in trigonometric form. -/
theorem y_eq (t : ℝ) :
    y t = cos t * ((6 * sin t - 1) * (3 * sin t - 1) * (2 * sin t - 1)) -
      sin t * (19 - 15 * cos (2 * t)) := by
  rw [PlatCurve.cos_two_mul_eq, y, planar]
  ring

/-- The third coordinate in trigonometric form. -/
theorem z_eq (t : ℝ) :
    z t = -2 * cos t * ((4 * sin t - 1) * (5 * sin t - 2)) - sin t * (25 + 70 * cos (2 * t)) := by
  rw [PlatCurve.cos_two_mul_eq, z, height]
  ring

/-- The first coordinate has period `2π`. -/
theorem x_periodic : Function.Periodic x (2 * π) := fun t => by
  simp only [x, PlatCurve.cos_two_mul_eq, sin_add_two_pi]

/-- The second coordinate has period `2π`. -/
theorem y_periodic : Function.Periodic y (2 * π) := fun t => by
  simp only [y, sin_add_two_pi, cos_add_two_pi]

/-- The third coordinate has period `2π`. -/
theorem z_periodic : Function.Periodic z (2 * π) := fun t => by
  simp only [z, sin_add_two_pi, cos_add_two_pi]

/-- The first coordinate is smooth. -/
theorem contDiff_x : ContDiff ℝ ∞ x :=
  contDiff_cos.comp (contDiff_const.mul contDiff_id)

/-- The second coordinate is smooth. -/
theorem contDiff_y : ContDiff ℝ ∞ y := by
  unfold y planar
  fun_prop

/-- The third coordinate is smooth. -/
theorem contDiff_z : ContDiff ℝ ∞ z := by
  unfold z height
  fun_prop

/-- The derivative of the first coordinate. -/
theorem hasDerivAt_x (t : ℝ) : HasDerivAt x (dx t) t := by
  have h2 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  refine ((hasDerivAt_cos (2 * t)).comp t h2).congr_deriv ?_
  rw [dx, sin_two_mul]
  ring

/-- The derivative of the second coordinate. -/
theorem hasDerivAt_y (t : ℝ) : HasDerivAt y (dy t) t := by
  have hs := hasDerivAt_sin t
  have hc := hasDerivAt_cos t
  have h6 : HasDerivAt (fun u : ℝ => 6 * sin u - 1) (6 * cos t) t := (hs.const_mul 6).sub_const 1
  have h3 : HasDerivAt (fun u : ℝ => 3 * sin u - 1) (3 * cos t) t := (hs.const_mul 3).sub_const 1
  have h2 : HasDerivAt (fun u : ℝ => 2 * sin u - 1) (2 * cos t) t := (hs.const_mul 2).sub_const 1
  have h4 : HasDerivAt (fun u : ℝ => 4 + 30 * sin u ^ 2) (30 * (2 * sin t * cos t)) t := by
    simpa using ((hs.pow 2).const_mul 30).const_add 4
  refine ((hc.mul ((h6.mul h3).mul h2)).sub (hs.mul h4)).congr_deriv ?_
  simp only [dy, planarDeriv, Pi.mul_apply]
  ring

/-- The planar velocity of the curve vanishes nowhere. -/
theorem velocity_ne_zero (t : ℝ) : dx t ≠ 0 ∨ dy t ≠ 0 := by
  by_contra h
  rw [not_or, not_not, not_not] at h
  obtain ⟨h1, h2⟩ := h
  have h0 := sin_sq_add_cos_sq t
  simp only [dx, dy, planarDeriv] at h1 h2
  rcases mul_eq_zero.1 (neg_eq_zero.1 h1) with h3 | h3
  · have hs : sin t = 0 := by linarith
    rw [hs] at h0 h2
    nlinarith
  · rw [h3] at h0 h2
    have h4 : sin t * ((6 * sin t - 1) * (3 * sin t - 1) * (2 * sin t - 1)) = 0 := by linarith
    have h5 : ∀ q : ℝ, q * sin t - 1 = 0 → q ^ 2 ≠ 1 → False := fun q hq hq' => by
      have : (q * sin t) ^ 2 = 1 := by
        rw [show q * sin t = 1 by linarith]
        norm_num
      exact hq' (by nlinarith)
    rcases mul_eq_zero.1 h4 with h6 | h6
    · rw [h6] at h0
      norm_num at h0
    · rcases mul_eq_zero.1 h6 with h7 | h7
      · rcases mul_eq_zero.1 h7 with h8 | h8
        · exact h5 6 h8 (by norm_num)
        · exact h5 3 h8 (by norm_num)
      · exact h5 2 h7 (by norm_num)

/-! ### Double points of the projection -/

/-- Two different points `(a, b)`, `(c, d)` of the unit circle with `(c, d) = (± a, ± b)` and the
same value of the second coordinate: either `(c, d) = (-a, b)` and `b` is one of `1/6`, `1/3`,
`1/2`, or `(c, d) = (a, -b)` and `a = 2/3`, or `(c, d) = (-a, -b)` and `b = -a`. -/
theorem planar_eq_cases {a b c d : ℝ} (h1 : a ^ 2 + b ^ 2 = 1) (hc : c = a ∨ c = -a)
    (hd : d = b ∨ d = -b) (hy : planar a b = planar c d) (hne : ¬ (d = b ∧ c = a)) :
    (c = -a ∧ d = b ∧ a ≠ 0 ∧ (b = 1 / 6 ∨ b = 1 / 3 ∨ b = 1 / 2)) ∨
      (c = a ∧ d = -b ∧ b ≠ 0 ∧ a = 2 / 3) ∨ (c = -a ∧ d = -b ∧ b = -a) := by
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  · exact absurd ⟨rfl, rfl⟩ hne
  · refine Or.inr (Or.inl ⟨rfl, rfl, fun hb => hne ⟨by rw [hb, neg_zero], rfl⟩, ?_⟩)
    have hb : b ≠ 0 := fun hb => hne ⟨by rw [hb, neg_zero], rfl⟩
    have h2 : b * ((3 * c - 2) * (12 * c ^ 2 - 2 * c - 17)) = 0 := by
      simp only [planar] at hy
      linear_combination (-1 / 2) * hy + b * (36 * c - 30) * h1
    have h3 : 12 * c ^ 2 - 2 * c - 17 ≠ 0 := by
      nlinarith [sq_nonneg (c + 1), sq_nonneg b]
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hb) with h4 | h4
    · linarith
    · exact absurd h4 h3
  · have ha : a ≠ 0 := fun ha => hne ⟨rfl, by rw [ha, neg_zero]⟩
    refine Or.inl ⟨rfl, rfl, ha, ?_⟩
    have h2 : a * ((6 * d - 1) * (3 * d - 1) * (2 * d - 1)) = 0 := by
      simp only [planar] at hy
      linarith
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left ha) with h3 | h3
    · rcases mul_eq_zero.1 h3 with h4 | h4
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · refine Or.inr (Or.inr ⟨rfl, rfl, ?_⟩)
    have h2 : (a + b) * (34 * b ^ 2 + 3 * a * b + a ^ 2) = 0 := by
      simp only [planar] at hy
      linear_combination (-1 / 2) * hy + (4 * b + a) * h1
    have h3 : 34 * b ^ 2 + 3 * a * b + a ^ 2 ≠ 0 := by
      nlinarith [sq_nonneg (a + 3 * b), sq_nonneg b]
    have h4 := (mul_eq_zero.1 h2).resolve_right h3
    linarith

/-- The parameters at which the curve passes through a double point of its projection, in
increasing order. -/
def slotAngle : Fin 10 → ℝ :=
  ![arcsin (1 / 6), arcsin (1 / 3), arcsin (1 / 2), arccos (2 / 3), 3 * π / 4,
    π - arcsin (1 / 2), π - arcsin (1 / 3), π - arcsin (1 / 6), 2 * π - arccos (2 / 3),
    7 * π / 4]

/-- The index of the other parameter with the same double point. -/
def partner : Fin 10 → Fin 10 := ![7, 6, 5, 8, 9, 2, 1, 0, 3, 4]

/-- Whether the point of the curve at a parameter is the higher one of the two points over its
double point. -/
def isUpper : Fin 10 → Bool :=
  ![false, true, false, true, false, true, false, true, false, true]

/-- The double points of the projection: two different points of the circle with the same first
two coordinates are the points of parameters `slotAngle i` and `slotAngle (partner i)` for some
index `i`. -/
theorem double_point {s t : ℝ} (hx : x s = x t) (hy : y s = y t)
    (hne : ¬ (sin s = sin t ∧ cos s = cos t)) :
    ∃ i, (sin s = sin (slotAngle i) ∧ cos s = cos (slotAngle i)) ∧
      sin t = sin (slotAngle (partner i)) ∧ cos t = cos (slotAngle (partner i)) := by
  obtain ⟨hc, hd⟩ := PlatCurve.cases_of_cos_two_mul_eq hx
  rcases planar_eq_cases (cos_sq_add_sin_sq s) hc hd hy (fun h => hne ⟨h.1.symm, h.2.symm⟩) with
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  · rcases h4 with h4 | h4 | h4
    · rcases PlatCurve.arcsin_pair (by norm_num) (by norm_num) h4 h3 h2 h1 with h | h
      · exact ⟨0, h⟩
      · exact ⟨7, h⟩
    · rcases PlatCurve.arcsin_pair (by norm_num) (by norm_num) h4 h3 h2 h1 with h | h
      · exact ⟨1, h⟩
      · exact ⟨6, h⟩
    · rcases PlatCurve.arcsin_pair (by norm_num) (by norm_num) h4 h3 h2 h1 with h | h
      · exact ⟨2, h⟩
      · exact ⟨5, h⟩
  · rcases PlatCurve.arccos_pair (by norm_num) (by norm_num) h4 h3 h1 h2 with h | h
    · exact ⟨3, h⟩
    · exact ⟨8, h⟩
  · rcases PlatCurve.diagonal_pair h3 h2 h1 with h | h
    · exact ⟨4, h⟩
    · exact ⟨9, h⟩

/-- The other parameter of a double point is again paired with the first. -/
theorem partner_partner : ∀ i, partner (partner i) = i := by decide

/-- Of the two points over a double point exactly one is the higher one. -/
theorem isUpper_partner : ∀ i, isUpper (partner i) = !isUpper i := by decide

/-- The parameters of the passages through the double points are listed in increasing order. -/
theorem slotAngle_strictMono : StrictMono slotAngle := by
  have hpi := pi_pos
  have h2 : (2 : ℝ) / 3 < √2 / 2 := by
    have : (4 : ℝ) / 3 < √2 := by
      rw [lt_sqrt (by norm_num)]
      norm_num
    linarith
  have h12 : (1 : ℝ) / 2 < √2 / 2 := by linarith
  have ha := PlatCurve.arcsin_lt_pi_div_four h12
  have hb := PlatCurve.pi_div_four_lt_arccos h2
  have hc : arccos (2 / 3) ≤ π / 2 := arccos_le_pi_div_two.2 (by norm_num)
  have h63 : arcsin (1 / 6) < arcsin (1 / 3) :=
    arcsin_lt_arcsin (by norm_num) (by norm_num) (by norm_num)
  have h32 : arcsin (1 / 3) < arcsin (1 / 2) :=
    arcsin_lt_arcsin (by norm_num) (by norm_num) (by norm_num)
  have h0 : 0 ≤ arcsin (1 / 6) := arcsin_nonneg.2 (by norm_num)
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · exact h63
  · exact h32
  · show arcsin (1 / 2) < arccos (2 / 3)
    linarith
  · show arccos (2 / 3) < 3 * π / 4
    linarith
  · show 3 * π / 4 < π - arcsin (1 / 2)
    linarith
  · show π - arcsin (1 / 2) < π - arcsin (1 / 3)
    linarith
  · show π - arcsin (1 / 3) < π - arcsin (1 / 6)
    linarith
  · show π - arcsin (1 / 6) < 2 * π - arccos (2 / 3)
    linarith
  · show 2 * π - arccos (2 / 3) < 7 * π / 4
    linarith

/-- The listed parameters lie within one period. -/
theorem slotAngle_sub_lt (i j : Fin 10) : slotAngle i - slotAngle j < 2 * π := by
  have h1 : slotAngle i ≤ 7 * π / 4 := slotAngle_strictMono.monotone (Fin.le_last i)
  have h2 : arcsin (1 / 6) ≤ slotAngle j := slotAngle_strictMono.monotone (Fin.zero_le j)
  have h0 : 0 ≤ arcsin (1 / 6) := arcsin_nonneg.2 (by norm_num)
  linarith [pi_pos]

/-! ### The two points over each double point -/

/-- The parameters `arcsin σ` and `π - arcsin σ` have the same first two coordinates when `σ` is
one of `1/6`, `1/3`, `1/2`. -/
theorem arcsin_pair_xy {σ : ℝ} (h1 : -1 ≤ σ) (h2 : σ ≤ 1)
    (hσ : (6 * σ - 1) * (3 * σ - 1) * (2 * σ - 1) = 0) :
    x (arcsin σ) = x (π - arcsin σ) ∧ y (arcsin σ) = y (π - arcsin σ) := by
  constructor
  · simp only [x, PlatCurve.cos_two_mul_eq, sin_pi_sub]
  · simp only [y, planar, sin_pi_sub, cos_pi_sub, sin_arcsin h1 h2]
    linear_combination (2 * cos (arcsin σ)) * hσ

/-- The difference of the heights at the parameters `arcsin σ` and `π - arcsin σ`. -/
theorem arcsin_pair_z {σ : ℝ} (h1 : -1 ≤ σ) (h2 : σ ≤ 1) :
    z (arcsin σ) - z (π - arcsin σ) = -4 * cos (arcsin σ) * ((4 * σ - 1) * (5 * σ - 2)) := by
  simp only [z, height, sin_pi_sub, cos_pi_sub, sin_arcsin h1 h2]
  ring

/-- The determinant of the planar velocities at the parameters `arcsin σ` and `π - arcsin σ`,
when `σ` is one of `1/6`, `1/3`, `1/2`. -/
theorem arcsin_pair_det {σ : ℝ} (h1 : -1 ≤ σ) (h2 : σ ≤ 1)
    (hσ : (6 * σ - 1) * (3 * σ - 1) * (2 * σ - 1) = 0) :
    dx (arcsin σ) * dy (π - arcsin σ) - dy (arcsin σ) * dx (π - arcsin σ) =
      -8 * σ * cos (arcsin σ) ^ 3 * (108 * σ ^ 2 - 72 * σ + 11) := by
  simp only [dx, dy, planarDeriv, sin_pi_sub, cos_pi_sub, sin_arcsin h1 h2]
  linear_combination (8 * σ ^ 2 * cos (arcsin σ)) * hσ

/-- The sine of `arccos (2/3)` is a positive number with square `5/9`. -/
theorem sin_arccos_sq : 0 < sin (arccos (2 / 3)) ∧ sin (arccos (2 / 3)) ^ 2 = 5 / 9 := by
  refine ⟨PlatCurve.sin_arccos_pos (by norm_num) (by norm_num), ?_⟩
  have h := sin_sq_add_cos_sq (arccos (2 / 3))
  rw [cos_arccos (by norm_num) (by norm_num)] at h
  linarith

/-- The parameters `arccos (2/3)` and `2π - arccos (2/3)` have the same first two coordinates. -/
theorem arccos_pair_xy : x (arccos (2 / 3)) = x (2 * π - arccos (2 / 3)) ∧
    y (arccos (2 / 3)) = y (2 * π - arccos (2 / 3)) := by
  obtain ⟨-, hb⟩ := sin_arccos_sq
  constructor
  · simp only [x, PlatCurve.cos_two_mul_eq, sin_two_pi_sub, neg_sq]
  · simp only [y, planar, sin_two_pi_sub, cos_two_pi_sub,
      cos_arccos (by norm_num : (-1 : ℝ) ≤ 2 / 3) (by norm_num : (2 : ℝ) / 3 ≤ 1)]
    linear_combination (-12 * sin (arccos (2 / 3))) * hb

/-- The point at the parameter `arccos (2/3)` is higher than the point at `2π - arccos (2/3)`. -/
theorem arccos_pair_z : z (2 * π - arccos (2 / 3)) < z (arccos (2 / 3)) := by
  obtain ⟨hb0, hb⟩ := sin_arccos_sq
  have h : z (arccos (2 / 3)) - z (2 * π - arccos (2 / 3)) = 2 / 9 * sin (arccos (2 / 3)) := by
    simp only [z, height, sin_two_pi_sub, cos_two_pi_sub,
      cos_arccos (by norm_num : (-1 : ℝ) ≤ 2 / 3) (by norm_num : (2 : ℝ) / 3 ≤ 1)]
    linear_combination (280 * sin (arccos (2 / 3))) * hb
  linarith

/-- The planar velocities at the parameters `arccos (2/3)` and `2π - arccos (2/3)` form a
positive pair. -/
theorem arccos_pair_det :
    0 < dx (arccos (2 / 3)) * dy (2 * π - arccos (2 / 3)) -
      dy (arccos (2 / 3)) * dx (2 * π - arccos (2 / 3)) := by
  obtain ⟨hb0, hb⟩ := sin_arccos_sq
  have h : dx (arccos (2 / 3)) * dy (2 * π - arccos (2 / 3)) -
      dy (arccos (2 / 3)) * dx (2 * π - arccos (2 / 3)) = 1040 / 9 * sin (arccos (2 / 3)) := by
    simp only [dx, dy, planarDeriv, sin_two_pi_sub, cos_two_pi_sub,
      cos_arccos (by norm_num : (-1 : ℝ) ≤ 2 / 3) (by norm_num : (2 : ℝ) / 3 ≤ 1)]
    linear_combination
      (16 / 3 * sin (arccos (2 / 3)) * (36 * sin (arccos (2 / 3)) ^ 2 + 43)) * hb
  linarith

/-- The parameters `7π/4` and `3π/4` have the same first two coordinates. -/
theorem diagonal_pair_xy : x (7 * π / 4) = x (3 * π / 4) ∧ y (7 * π / 4) = y (3 * π / 4) := by
  obtain ⟨r, -, hr, h1, h2, h3, h4⟩ := PlatCurve.diagonal_coords
  constructor
  · simp only [x, PlatCurve.cos_two_mul_eq, h1, h3, neg_sq]
  · simp only [y, planar, h1, h2, h3, h4]
    linear_combination (-12 * r) * hr

/-- The point at the parameter `7π/4` is higher than the point at `3π/4`. -/
theorem diagonal_pair_z : z (3 * π / 4) < z (7 * π / 4) := by
  obtain ⟨r, hr0, hr, h1, h2, h3, h4⟩ := PlatCurve.diagonal_coords
  have h : z (7 * π / 4) - z (3 * π / 4) = 2 * r := by
    simp only [z, height, h1, h2, h3, h4]
    linear_combination (-360 * r) * hr
  linarith

/-- The planar velocities at the parameters `7π/4` and `3π/4` form a positive pair. -/
theorem diagonal_pair_det :
    0 < dx (7 * π / 4) * dy (3 * π / 4) - dy (7 * π / 4) * dx (3 * π / 4) := by
  obtain ⟨r, hr0, hr, h1, h2, h3, h4⟩ := PlatCurve.diagonal_coords
  have h : dx (7 * π / 4) * dy (3 * π / 4) - dy (7 * π / 4) * dx (3 * π / 4) = 128 * r := by
    simp only [dx, dy, planarDeriv, h1, h2, h3, h4]
    linear_combination (432 * r ^ 3 + 256 * r) * hr
  linarith

/-- The two parameters of a double point have the same first two coordinates. -/
theorem upper_xy : ∀ i, isUpper i = true →
    x (slotAngle i) = x (slotAngle (partner i)) ∧ y (slotAngle i) = y (slotAngle (partner i)) := by
  intro i hi
  fin_cases i
  · exact absurd hi (by decide)
  · exact arcsin_pair_xy (by norm_num) (by norm_num) (by norm_num)
  · exact absurd hi (by decide)
  · exact arccos_pair_xy
  · exact absurd hi (by decide)
  · have h := arcsin_pair_xy (σ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨h.1.symm, h.2.symm⟩
  · exact absurd hi (by decide)
  · have h := arcsin_pair_xy (σ := 1 / 6) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨h.1.symm, h.2.symm⟩
  · exact absurd hi (by decide)
  · exact diagonal_pair_xy

/-- At the parameters marked as upper the curve is higher than at the other parameter of the
same double point. -/
theorem upper_z : ∀ i, isUpper i = true → z (slotAngle (partner i)) < z (slotAngle i) := by
  intro i hi
  fin_cases i
  · exact absurd hi (by decide)
  · show z (π - arcsin (1 / 3)) < z (arcsin (1 / 3))
    have h := arcsin_pair_z (σ := 1 / 3) (by norm_num) (by norm_num)
    have hc := PlatCurve.cos_arcsin_pos (σ := 1 / 3) (by norm_num) (by norm_num)
    linarith
  · exact absurd hi (by decide)
  · exact arccos_pair_z
  · exact absurd hi (by decide)
  · show z (arcsin (1 / 2)) < z (π - arcsin (1 / 2))
    have h := arcsin_pair_z (σ := 1 / 2) (by norm_num) (by norm_num)
    have hc := PlatCurve.cos_arcsin_pos (σ := 1 / 2) (by norm_num) (by norm_num)
    linarith
  · exact absurd hi (by decide)
  · show z (arcsin (1 / 6)) < z (π - arcsin (1 / 6))
    have h := arcsin_pair_z (σ := 1 / 6) (by norm_num) (by norm_num)
    have hc := PlatCurve.cos_arcsin_pos (σ := 1 / 6) (by norm_num) (by norm_num)
    linarith
  · exact absurd hi (by decide)
  · exact diagonal_pair_z

/-- All five crossings are positive: at an upper parameter, the planar velocity there and the
planar velocity at the other parameter of the double point form a positive pair. -/
theorem upper_det : ∀ i, isUpper i = true →
    0 < dx (slotAngle i) * dy (slotAngle (partner i)) -
      dy (slotAngle i) * dx (slotAngle (partner i)) := by
  intro i hi
  fin_cases i
  · exact absurd hi (by decide)
  · show 0 < dx (arcsin (1 / 3)) * dy (π - arcsin (1 / 3)) -
      dy (arcsin (1 / 3)) * dx (π - arcsin (1 / 3))
    have h := arcsin_pair_det (σ := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
    have hc := pow_pos (PlatCurve.cos_arcsin_pos (σ := 1 / 3) (by norm_num) (by norm_num)) 3
    linarith
  · exact absurd hi (by decide)
  · exact arccos_pair_det
  · exact absurd hi (by decide)
  · show 0 < dx (π - arcsin (1 / 2)) * dy (arcsin (1 / 2)) -
      dy (π - arcsin (1 / 2)) * dx (arcsin (1 / 2))
    have h := arcsin_pair_det (σ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have hc := pow_pos (PlatCurve.cos_arcsin_pos (σ := 1 / 2) (by norm_num) (by norm_num)) 3
    linarith
  · exact absurd hi (by decide)
  · show 0 < dx (π - arcsin (1 / 6)) * dy (arcsin (1 / 6)) -
      dy (π - arcsin (1 / 6)) * dx (arcsin (1 / 6))
    have h := arcsin_pair_det (σ := 1 / 6) (by norm_num) (by norm_num) (by norm_num)
    have hc := pow_pos (PlatCurve.cos_arcsin_pos (σ := 1 / 6) (by norm_num) (by norm_num)) 3
    linarith
  · exact absurd hi (by decide)
  · exact diagonal_pair_det

/-- The two points of the curve over a double point have different heights. -/
theorem z_slotAngle_ne (i : Fin 10) : z (slotAngle i) ≠ z (slotAngle (partner i)) := by
  cases hi : isUpper i
  · have h := upper_z (partner i) (by rw [isUpper_partner, hi]; rfl)
    rw [partner_partner] at h
    exact h.ne
  · exact (upper_z i hi).ne'

/-- The curve is simple: two parameters with the same three coordinates are the same point of
the circle. -/
theorem eq_of_xyz_eq {s t : ℝ} (hx : x s = x t) (hy : y s = y t) (hz : z s = z t) :
    sin s = sin t ∧ cos s = cos t := by
  by_contra hne
  obtain ⟨i, ⟨h1, h2⟩, h3, h4⟩ := double_point hx hy hne
  apply z_slotAngle_ne i
  have e1 : z s = z (slotAngle i) := by simp only [z, h1, h2]
  have e2 : z t = z (slotAngle (partner i)) := by simp only [z, h3, h4]
  rw [← e1, ← e2, hz]

end FiveTwoCurve

namespace SixOneCurve

/-- The second coordinate as a polynomial in `c = cos t` and `s = sin t`. -/
def planar (c s : ℝ) : ℝ :=
  c * ((8 * s - 1) * (6 * s - 1) * (4 * s - 1) * (2 * s - 1)) + s * (1 + 332 * s ^ 2)

/-- The third coordinate as a polynomial in `c = cos t` and `s = sin t`. -/
def height (c s : ℝ) : ℝ :=
  -c * ((7 * s - 1) * (5 * s - 1) * (3 * s - 1)) + s * (114 - 156 * s ^ 2)

/-- The derivative of the second coordinate as a polynomial in `c = cos t` and `s = sin t`. -/
def planarDeriv (c s : ℝ) : ℝ :=
  -s * ((8 * s - 1) * (6 * s - 1) * (4 * s - 1) * (2 * s - 1)) +
    c * (c * (1536 * s ^ 3 - 1200 * s ^ 2 + 280 * s - 20) + (1 + 996 * s ^ 2))

/-- The first coordinate of the curve. -/
def x (t : ℝ) : ℝ := cos (2 * t)

/-- The second coordinate of the curve. -/
def y (t : ℝ) : ℝ := planar (cos t) (sin t)

/-- The third coordinate (the height) of the curve. -/
def z (t : ℝ) : ℝ := height (cos t) (sin t)

/-- The derivative of the first coordinate. -/
def dx (t : ℝ) : ℝ := -(4 * sin t * cos t)

/-- The derivative of the second coordinate. -/
def dy (t : ℝ) : ℝ := planarDeriv (cos t) (sin t)

/-- The second coordinate in trigonometric form. -/
theorem y_eq (t : ℝ) :
    y t = cos t * ((8 * sin t - 1) * (6 * sin t - 1) * (4 * sin t - 1) * (2 * sin t - 1)) +
      sin t * (167 - 166 * cos (2 * t)) := by
  rw [PlatCurve.cos_two_mul_eq, y, planar]
  ring

/-- The third coordinate in trigonometric form. -/
theorem z_eq (t : ℝ) :
    z t = -cos t * ((7 * sin t - 1) * (5 * sin t - 1) * (3 * sin t - 1)) +
      sin t * (36 + 78 * cos (2 * t)) := by
  rw [PlatCurve.cos_two_mul_eq, z, height]
  ring

/-- The first coordinate has period `2π`. -/
theorem x_periodic : Function.Periodic x (2 * π) := fun t => by
  simp only [x, PlatCurve.cos_two_mul_eq, sin_add_two_pi]

/-- The second coordinate has period `2π`. -/
theorem y_periodic : Function.Periodic y (2 * π) := fun t => by
  simp only [y, sin_add_two_pi, cos_add_two_pi]

/-- The third coordinate has period `2π`. -/
theorem z_periodic : Function.Periodic z (2 * π) := fun t => by
  simp only [z, sin_add_two_pi, cos_add_two_pi]

/-- The first coordinate is smooth. -/
theorem contDiff_x : ContDiff ℝ ∞ x :=
  contDiff_cos.comp (contDiff_const.mul contDiff_id)

/-- The second coordinate is smooth. -/
theorem contDiff_y : ContDiff ℝ ∞ y := by
  unfold y planar
  fun_prop

/-- The third coordinate is smooth. -/
theorem contDiff_z : ContDiff ℝ ∞ z := by
  unfold z height
  fun_prop

/-- The derivative of the first coordinate. -/
theorem hasDerivAt_x (t : ℝ) : HasDerivAt x (dx t) t := by
  have h2 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  refine ((hasDerivAt_cos (2 * t)).comp t h2).congr_deriv ?_
  rw [dx, sin_two_mul]
  ring

/-- The derivative of the second coordinate. -/
theorem hasDerivAt_y (t : ℝ) : HasDerivAt y (dy t) t := by
  have hs := hasDerivAt_sin t
  have hc := hasDerivAt_cos t
  have h8 : HasDerivAt (fun u : ℝ => 8 * sin u - 1) (8 * cos t) t := (hs.const_mul 8).sub_const 1
  have h6 : HasDerivAt (fun u : ℝ => 6 * sin u - 1) (6 * cos t) t := (hs.const_mul 6).sub_const 1
  have h4 : HasDerivAt (fun u : ℝ => 4 * sin u - 1) (4 * cos t) t := (hs.const_mul 4).sub_const 1
  have h2 : HasDerivAt (fun u : ℝ => 2 * sin u - 1) (2 * cos t) t := (hs.const_mul 2).sub_const 1
  have h1 : HasDerivAt (fun u : ℝ => 1 + 332 * sin u ^ 2) (332 * (2 * sin t * cos t)) t := by
    simpa using ((hs.pow 2).const_mul 332).const_add 1
  refine ((hc.mul (((h8.mul h6).mul h4).mul h2)).add (hs.mul h1)).congr_deriv ?_
  simp only [dy, planarDeriv, Pi.mul_apply]
  ring

/-- The planar velocity of the curve vanishes nowhere. -/
theorem velocity_ne_zero (t : ℝ) : dx t ≠ 0 ∨ dy t ≠ 0 := by
  by_contra h
  rw [not_or, not_not, not_not] at h
  obtain ⟨h1, h2⟩ := h
  have h0 := sin_sq_add_cos_sq t
  simp only [dx, dy, planarDeriv] at h1 h2
  rcases mul_eq_zero.1 (neg_eq_zero.1 h1) with h3 | h3
  · have hs : sin t = 0 := by linarith
    rw [hs] at h0 h2
    nlinarith
  · rw [h3] at h0 h2
    have h4 :
        sin t * ((8 * sin t - 1) * (6 * sin t - 1) * (4 * sin t - 1) * (2 * sin t - 1)) = 0 := by
      linarith
    have h5 : ∀ q : ℝ, q * sin t - 1 = 0 → q ^ 2 ≠ 1 → False := fun q hq hq' => by
      have : (q * sin t) ^ 2 = 1 := by
        rw [show q * sin t = 1 by linarith]
        norm_num
      exact hq' (by nlinarith)
    rcases mul_eq_zero.1 h4 with h6 | h6
    · rw [h6] at h0
      norm_num at h0
    · rcases mul_eq_zero.1 h6 with h7 | h7
      · rcases mul_eq_zero.1 h7 with h8 | h8
        · rcases mul_eq_zero.1 h8 with h9 | h9
          · exact h5 8 h9 (by norm_num)
          · exact h5 6 h9 (by norm_num)
        · exact h5 4 h8 (by norm_num)
      · exact h5 2 h7 (by norm_num)

/-! ### Double points of the projection -/

/-- Two different points `(a, b)`, `(c, d)` of the unit circle with `(c, d) = (± a, ± b)` and the
same value of the second coordinate: either `(c, d) = (-a, b)` and `b` is one of `1/8`, `1/6`,
`1/4`, `1/2`, or `(c, d) = (a, -b)` and `a = 3/4`, or `(c, d) = (-a, -b)` and `b = -a`. -/
theorem planar_eq_cases {a b c d : ℝ} (h1 : a ^ 2 + b ^ 2 = 1) (hc : c = a ∨ c = -a)
    (hd : d = b ∨ d = -b) (hy : planar a b = planar c d) (hne : ¬ (d = b ∧ c = a)) :
    (c = -a ∧ d = b ∧ a ≠ 0 ∧ (b = 1 / 8 ∨ b = 1 / 6 ∨ b = 1 / 4 ∨ b = 1 / 2)) ∨
      (c = a ∧ d = -b ∧ b ≠ 0 ∧ a = 3 / 4) ∨ (c = -a ∧ d = -b ∧ b = -a) := by
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  · exact absurd ⟨rfl, rfl⟩ hne
  · refine Or.inr (Or.inl ⟨rfl, rfl, fun hb => hne ⟨by rw [hb, neg_zero], rfl⟩, ?_⟩)
    have hb : b ≠ 0 := fun hb => hne ⟨by rw [hb, neg_zero], rfl⟩
    have h2 : b * ((4 * c - 3) * (100 * c ^ 2 - 8 * c - 111)) = 0 := by
      simp only [planar] at hy
      linear_combination (1 / 2) * hy + b * (400 * c - 332) * h1
    have h3 : 100 * c ^ 2 - 8 * c - 111 ≠ 0 := by
      nlinarith [sq_nonneg (c + 1), sq_nonneg b]
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hb) with h4 | h4
    · linarith
    · exact absurd h4 h3
  · have ha : a ≠ 0 := fun ha => hne ⟨rfl, by rw [ha, neg_zero]⟩
    refine Or.inl ⟨rfl, rfl, ha, ?_⟩
    have h2 : a * ((8 * d - 1) * (6 * d - 1) * (4 * d - 1) * (2 * d - 1)) = 0 := by
      simp only [planar] at hy
      linarith
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left ha) with h3 | h3
    · rcases mul_eq_zero.1 h3 with h4 | h4
      · rcases mul_eq_zero.1 h4 with h5 | h5
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
  · refine Or.inr (Or.inr ⟨rfl, rfl, ?_⟩)
    have h2 : (a + b) * (a ^ 4 + 142 * a ^ 2 * b ^ 2 + 192 * a * b ^ 3 + 333 * b ^ 4) = 0 := by
      simp only [planar] at hy
      linear_combination (1 / 2) * hy +
        (140 * a * b ^ 2 + (a + b) * (a ^ 2 + b ^ 2 + 1) + 332 * b ^ 3) * h1
    have h3 : a ^ 4 + 142 * a ^ 2 * b ^ 2 + 192 * a * b ^ 3 + 333 * b ^ 4 ≠ 0 := by
      have h4 : (a ^ 2 + b ^ 2) ^ 2 = 1 := by
        rw [h1]
        norm_num
      intro h5
      nlinarith [sq_nonneg (71 * a * b + 48 * b ^ 2), sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (b ^ 2)]
    have h4 := (mul_eq_zero.1 h2).resolve_right h3
    linarith

/-- The parameters at which the curve passes through a double point of its projection, in
increasing order. -/
def slotAngle : Fin 12 → ℝ :=
  ![arcsin (1 / 8), arcsin (1 / 6), arcsin (1 / 4), arcsin (1 / 2), arccos (3 / 4), 3 * π / 4,
    π - arcsin (1 / 2), π - arcsin (1 / 4), π - arcsin (1 / 6), π - arcsin (1 / 8), 7 * π / 4,
    2 * π - arccos (3 / 4)]

/-- The index of the other parameter with the same double point. -/
def partner : Fin 12 → Fin 12 := ![9, 8, 7, 6, 11, 10, 3, 2, 1, 0, 5, 4]

/-- Whether the point of the curve at a parameter is the higher one of the two points over its
double point. -/
def isUpper : Fin 12 → Bool :=
  ![true, false, true, false, true, false, true, false, true, false, true, false]

/-- Whether the double point at a parameter is a positive crossing. -/
def isPositive : Fin 12 → Bool :=
  ![true, true, true, true, false, false, true, true, true, true, false, false]

/-- The double points of the projection: two different points of the circle with the same first
two coordinates are the points of parameters `slotAngle i` and `slotAngle (partner i)` for some
index `i`. -/
theorem double_point {s t : ℝ} (hx : x s = x t) (hy : y s = y t)
    (hne : ¬ (sin s = sin t ∧ cos s = cos t)) :
    ∃ i, (sin s = sin (slotAngle i) ∧ cos s = cos (slotAngle i)) ∧
      sin t = sin (slotAngle (partner i)) ∧ cos t = cos (slotAngle (partner i)) := by
  obtain ⟨hc, hd⟩ := PlatCurve.cases_of_cos_two_mul_eq hx
  rcases planar_eq_cases (cos_sq_add_sin_sq s) hc hd hy (fun h => hne ⟨h.1.symm, h.2.symm⟩) with
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  · rcases h4 with h4 | h4 | h4 | h4
    · rcases PlatCurve.arcsin_pair (by norm_num) (by norm_num) h4 h3 h2 h1 with h | h
      · exact ⟨0, h⟩
      · exact ⟨9, h⟩
    · rcases PlatCurve.arcsin_pair (by norm_num) (by norm_num) h4 h3 h2 h1 with h | h
      · exact ⟨1, h⟩
      · exact ⟨8, h⟩
    · rcases PlatCurve.arcsin_pair (by norm_num) (by norm_num) h4 h3 h2 h1 with h | h
      · exact ⟨2, h⟩
      · exact ⟨7, h⟩
    · rcases PlatCurve.arcsin_pair (by norm_num) (by norm_num) h4 h3 h2 h1 with h | h
      · exact ⟨3, h⟩
      · exact ⟨6, h⟩
  · rcases PlatCurve.arccos_pair (by norm_num) (by norm_num) h4 h3 h1 h2 with h | h
    · exact ⟨4, h⟩
    · exact ⟨11, h⟩
  · rcases PlatCurve.diagonal_pair h3 h2 h1 with h | h
    · exact ⟨5, h⟩
    · exact ⟨10, h⟩

/-- The other parameter of a double point is again paired with the first. -/
theorem partner_partner : ∀ i, partner (partner i) = i := by decide

/-- Of the two points over a double point exactly one is the higher one. -/
theorem isUpper_partner : ∀ i, isUpper (partner i) = !isUpper i := by decide

/-- The two parameters of a double point carry the same sign. -/
theorem isPositive_partner : ∀ i, isPositive (partner i) = isPositive i := by decide

/-- The parameters of the passages through the double points are listed in increasing order. -/
theorem slotAngle_strictMono : StrictMono slotAngle := by
  have hpi := pi_pos
  have h2 : √2 / 2 < (3 : ℝ) / 4 := by
    have : √2 < (3 : ℝ) / 2 := by
      rw [sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have h3 : (3 : ℝ) / 4 < √3 / 2 := by
    have : (3 : ℝ) / 2 < √3 := by
      rw [lt_sqrt (by norm_num)]
      norm_num
    linarith
  have ha := PlatCurve.arcsin_one_half_le
  have hb := PlatCurve.pi_div_six_lt_arccos h3
  have hb' := PlatCurve.arccos_lt_pi_div_four h2
  have h86 : arcsin (1 / 8) < arcsin (1 / 6) :=
    arcsin_lt_arcsin (by norm_num) (by norm_num) (by norm_num)
  have h64 : arcsin (1 / 6) < arcsin (1 / 4) :=
    arcsin_lt_arcsin (by norm_num) (by norm_num) (by norm_num)
  have h42 : arcsin (1 / 4) < arcsin (1 / 2) :=
    arcsin_lt_arcsin (by norm_num) (by norm_num) (by norm_num)
  have h0 : 0 ≤ arcsin (1 / 8) := arcsin_nonneg.2 (by norm_num)
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · exact h86
  · exact h64
  · exact h42
  · show arcsin (1 / 2) < arccos (3 / 4)
    linarith
  · show arccos (3 / 4) < 3 * π / 4
    linarith
  · show 3 * π / 4 < π - arcsin (1 / 2)
    linarith
  · show π - arcsin (1 / 2) < π - arcsin (1 / 4)
    linarith
  · show π - arcsin (1 / 4) < π - arcsin (1 / 6)
    linarith
  · show π - arcsin (1 / 6) < π - arcsin (1 / 8)
    linarith
  · show π - arcsin (1 / 8) < 7 * π / 4
    linarith
  · show 7 * π / 4 < 2 * π - arccos (3 / 4)
    linarith

/-- The listed parameters lie within one period. -/
theorem slotAngle_sub_lt (i j : Fin 12) : slotAngle i - slotAngle j < 2 * π := by
  have h1 : slotAngle i ≤ 2 * π - arccos (3 / 4) :=
    slotAngle_strictMono.monotone (Fin.le_last i)
  have h2 : arcsin (1 / 8) ≤ slotAngle j := slotAngle_strictMono.monotone (Fin.zero_le j)
  have h0 : 0 ≤ arcsin (1 / 8) := arcsin_nonneg.2 (by norm_num)
  have h3 : 0 < arccos (3 / 4) := arccos_pos.2 (by norm_num)
  linarith

/-! ### The two points over each double point -/

/-- The parameters `arcsin σ` and `π - arcsin σ` have the same first two coordinates when `σ` is
one of `1/8`, `1/6`, `1/4`, `1/2`. -/
theorem arcsin_pair_xy {σ : ℝ} (h1 : -1 ≤ σ) (h2 : σ ≤ 1)
    (hσ : (8 * σ - 1) * (6 * σ - 1) * (4 * σ - 1) * (2 * σ - 1) = 0) :
    x (arcsin σ) = x (π - arcsin σ) ∧ y (arcsin σ) = y (π - arcsin σ) := by
  constructor
  · simp only [x, PlatCurve.cos_two_mul_eq, sin_pi_sub]
  · simp only [y, planar, sin_pi_sub, cos_pi_sub, sin_arcsin h1 h2]
    linear_combination (2 * cos (arcsin σ)) * hσ

/-- The difference of the heights at the parameters `arcsin σ` and `π - arcsin σ`. -/
theorem arcsin_pair_z {σ : ℝ} (h1 : -1 ≤ σ) (h2 : σ ≤ 1) :
    z (arcsin σ) - z (π - arcsin σ) =
      -2 * cos (arcsin σ) * ((7 * σ - 1) * (5 * σ - 1) * (3 * σ - 1)) := by
  simp only [z, height, sin_pi_sub, cos_pi_sub, sin_arcsin h1 h2]
  ring

/-- The determinant of the planar velocities at the parameters `arcsin σ` and `π - arcsin σ`,
when `σ` is one of `1/8`, `1/6`, `1/4`, `1/2`. -/
theorem arcsin_pair_det {σ : ℝ} (h1 : -1 ≤ σ) (h2 : σ ≤ 1)
    (hσ : (8 * σ - 1) * (6 * σ - 1) * (4 * σ - 1) * (2 * σ - 1) = 0) :
    dx (arcsin σ) * dy (π - arcsin σ) - dy (arcsin σ) * dx (π - arcsin σ) =
      -8 * σ * cos (arcsin σ) ^ 3 * (1536 * σ ^ 3 - 1200 * σ ^ 2 + 280 * σ - 20) := by
  simp only [dx, dy, planarDeriv, sin_pi_sub, cos_pi_sub, sin_arcsin h1 h2]
  linear_combination (8 * σ ^ 2 * cos (arcsin σ)) * hσ

/-- The sine of `arccos (3/4)` is a positive number with square `7/16`. -/
theorem sin_arccos_sq : 0 < sin (arccos (3 / 4)) ∧ sin (arccos (3 / 4)) ^ 2 = 7 / 16 := by
  refine ⟨PlatCurve.sin_arccos_pos (by norm_num) (by norm_num), ?_⟩
  have h := sin_sq_add_cos_sq (arccos (3 / 4))
  rw [cos_arccos (by norm_num) (by norm_num)] at h
  linarith

/-- The parameters `arccos (3/4)` and `2π - arccos (3/4)` have the same first two coordinates. -/
theorem arccos_pair_xy : x (arccos (3 / 4)) = x (2 * π - arccos (3 / 4)) ∧
    y (arccos (3 / 4)) = y (2 * π - arccos (3 / 4)) := by
  obtain ⟨-, hb⟩ := sin_arccos_sq
  constructor
  · simp only [x, PlatCurve.cos_two_mul_eq, sin_two_pi_sub, neg_sq]
  · simp only [y, planar, sin_two_pi_sub, cos_two_pi_sub,
      cos_arccos (by norm_num : (-1 : ℝ) ≤ 3 / 4) (by norm_num : (3 : ℝ) / 4 ≤ 1)]
    linear_combination (64 * sin (arccos (3 / 4))) * hb

/-- The point at the parameter `arccos (3/4)` is higher than the point at `2π - arccos (3/4)`. -/
theorem arccos_pair_z : z (2 * π - arccos (3 / 4)) < z (arccos (3 / 4)) := by
  obtain ⟨hb0, hb⟩ := sin_arccos_sq
  have h : z (arccos (3 / 4)) - z (2 * π - arccos (3 / 4)) = 3 / 32 * sin (arccos (3 / 4)) := by
    simp only [z, height, sin_two_pi_sub, cos_two_pi_sub,
      cos_arccos (by norm_num : (-1 : ℝ) ≤ 3 / 4) (by norm_num : (3 : ℝ) / 4 ≤ 1)]
    linear_combination (-939 / 2 * sin (arccos (3 / 4))) * hb
  linarith

/-- The planar velocities at the parameters `arccos (3/4)` and `2π - arccos (3/4)` form a
negative pair. -/
theorem arccos_pair_det :
    dx (arccos (3 / 4)) * dy (2 * π - arccos (3 / 4)) -
      dy (arccos (3 / 4)) * dx (2 * π - arccos (3 / 4)) < 0 := by
  obtain ⟨hb0, hb⟩ := sin_arccos_sq
  have h : dx (arccos (3 / 4)) * dy (2 * π - arccos (3 / 4)) -
      dy (arccos (3 / 4)) * dx (2 * π - arccos (3 / 4)) = -(5103 / 8) * sin (arccos (3 / 4)) := by
    simp only [dx, dy, planarDeriv, sin_two_pi_sub, cos_two_pi_sub,
      cos_arccos (by norm_num : (-1 : ℝ) ≤ 3 / 4) (by norm_num : (3 : ℝ) / 4 ≤ 1)]
    linear_combination
      (-6 * sin (arccos (3 / 4)) * (400 * sin (arccos (3 / 4)) ^ 2 + 267)) * hb
  linarith

/-- The parameters `7π/4` and `3π/4` have the same first two coordinates. -/
theorem diagonal_pair_xy : x (7 * π / 4) = x (3 * π / 4) ∧ y (7 * π / 4) = y (3 * π / 4) := by
  obtain ⟨r, -, hr, h1, h2, h3, h4⟩ := PlatCurve.diagonal_coords
  constructor
  · simp only [x, PlatCurve.cos_two_mul_eq, h1, h3, neg_sq]
  · simp only [y, planar, h1, h2, h3, h4]
    linear_combination (768 * r ^ 3) * hr

/-- The point at the parameter `7π/4` is higher than the point at `3π/4`. -/
theorem diagonal_pair_z : z (3 * π / 4) < z (7 * π / 4) := by
  obtain ⟨r, hr0, hr, h1, h2, h3, h4⟩ := PlatCurve.diagonal_coords
  have h : z (7 * π / 4) - z (3 * π / 4) = r := by
    simp only [z, height, h1, h2, h3, h4]
    linear_combination (454 * r) * hr
  linarith

/-- The planar velocities at the parameters `7π/4` and `3π/4` form a negative pair. -/
theorem diagonal_pair_det :
    dx (7 * π / 4) * dy (3 * π / 4) - dy (7 * π / 4) * dx (3 * π / 4) < 0 := by
  obtain ⟨r, hr0, hr, h1, h2, h3, h4⟩ := PlatCurve.diagonal_coords
  have h : dx (7 * π / 4) * dy (3 * π / 4) - dy (7 * π / 4) * dx (3 * π / 4) = -568 * r := by
    simp only [dx, dy, planarDeriv, h1, h2, h3, h4]
    linear_combination (9216 * r ^ 5 - 2240 * r ^ 3 - 1136 * r) * hr
  linarith

/-- The two parameters of a double point have the same first two coordinates. -/
theorem upper_xy : ∀ i, isUpper i = true →
    x (slotAngle i) = x (slotAngle (partner i)) ∧ y (slotAngle i) = y (slotAngle (partner i)) := by
  intro i hi
  fin_cases i
  · exact arcsin_pair_xy (by norm_num) (by norm_num) (by norm_num)
  · exact absurd hi (by decide)
  · exact arcsin_pair_xy (by norm_num) (by norm_num) (by norm_num)
  · exact absurd hi (by decide)
  · exact arccos_pair_xy
  · exact absurd hi (by decide)
  · have h := arcsin_pair_xy (σ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨h.1.symm, h.2.symm⟩
  · exact absurd hi (by decide)
  · have h := arcsin_pair_xy (σ := 1 / 6) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨h.1.symm, h.2.symm⟩
  · exact absurd hi (by decide)
  · exact diagonal_pair_xy
  · exact absurd hi (by decide)

/-- At the parameters marked as upper the curve is higher than at the other parameter of the
same double point. -/
theorem upper_z : ∀ i, isUpper i = true → z (slotAngle (partner i)) < z (slotAngle i) := by
  intro i hi
  fin_cases i
  · show z (π - arcsin (1 / 8)) < z (arcsin (1 / 8))
    have h := arcsin_pair_z (σ := 1 / 8) (by norm_num) (by norm_num)
    have hc := PlatCurve.cos_arcsin_pos (σ := 1 / 8) (by norm_num) (by norm_num)
    linarith
  · exact absurd hi (by decide)
  · show z (π - arcsin (1 / 4)) < z (arcsin (1 / 4))
    have h := arcsin_pair_z (σ := 1 / 4) (by norm_num) (by norm_num)
    have hc := PlatCurve.cos_arcsin_pos (σ := 1 / 4) (by norm_num) (by norm_num)
    linarith
  · exact absurd hi (by decide)
  · exact arccos_pair_z
  · exact absurd hi (by decide)
  · show z (arcsin (1 / 2)) < z (π - arcsin (1 / 2))
    have h := arcsin_pair_z (σ := 1 / 2) (by norm_num) (by norm_num)
    have hc := PlatCurve.cos_arcsin_pos (σ := 1 / 2) (by norm_num) (by norm_num)
    linarith
  · exact absurd hi (by decide)
  · show z (arcsin (1 / 6)) < z (π - arcsin (1 / 6))
    have h := arcsin_pair_z (σ := 1 / 6) (by norm_num) (by norm_num)
    have hc := PlatCurve.cos_arcsin_pos (σ := 1 / 6) (by norm_num) (by norm_num)
    linarith
  · exact absurd hi (by decide)
  · exact diagonal_pair_z
  · exact absurd hi (by decide)

/-- The signs of the six crossings: at an upper parameter, the planar velocity there and the
planar velocity at the other parameter of the double point form a positive pair if the crossing
is marked positive, and a negative pair otherwise. -/
theorem upper_det : ∀ i, isUpper i = true →
    (isPositive i = true → 0 < dx (slotAngle i) * dy (slotAngle (partner i)) -
        dy (slotAngle i) * dx (slotAngle (partner i))) ∧
      (isPositive i = false → dx (slotAngle i) * dy (slotAngle (partner i)) -
        dy (slotAngle i) * dx (slotAngle (partner i)) < 0) := by
  intro i hi
  fin_cases i
  · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    show 0 < dx (arcsin (1 / 8)) * dy (π - arcsin (1 / 8)) -
      dy (arcsin (1 / 8)) * dx (π - arcsin (1 / 8))
    have h := arcsin_pair_det (σ := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
    have hc := pow_pos (PlatCurve.cos_arcsin_pos (σ := 1 / 8) (by norm_num) (by norm_num)) 3
    linarith
  · exact absurd hi (by decide)
  · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    show 0 < dx (arcsin (1 / 4)) * dy (π - arcsin (1 / 4)) -
      dy (arcsin (1 / 4)) * dx (π - arcsin (1 / 4))
    have h := arcsin_pair_det (σ := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    have hc := pow_pos (PlatCurve.cos_arcsin_pos (σ := 1 / 4) (by norm_num) (by norm_num)) 3
    linarith
  · exact absurd hi (by decide)
  · exact ⟨fun h => absurd h (by decide), fun _ => arccos_pair_det⟩
  · exact absurd hi (by decide)
  · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    show 0 < dx (π - arcsin (1 / 2)) * dy (arcsin (1 / 2)) -
      dy (π - arcsin (1 / 2)) * dx (arcsin (1 / 2))
    have h := arcsin_pair_det (σ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have hc := pow_pos (PlatCurve.cos_arcsin_pos (σ := 1 / 2) (by norm_num) (by norm_num)) 3
    linarith
  · exact absurd hi (by decide)
  · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    show 0 < dx (π - arcsin (1 / 6)) * dy (arcsin (1 / 6)) -
      dy (π - arcsin (1 / 6)) * dx (arcsin (1 / 6))
    have h := arcsin_pair_det (σ := 1 / 6) (by norm_num) (by norm_num) (by norm_num)
    have hc := pow_pos (PlatCurve.cos_arcsin_pos (σ := 1 / 6) (by norm_num) (by norm_num)) 3
    linarith
  · exact absurd hi (by decide)
  · exact ⟨fun h => absurd h (by decide), fun _ => diagonal_pair_det⟩
  · exact absurd hi (by decide)

/-- The two points of the curve over a double point have different heights. -/
theorem z_slotAngle_ne (i : Fin 12) : z (slotAngle i) ≠ z (slotAngle (partner i)) := by
  cases hi : isUpper i
  · have h := upper_z (partner i) (by rw [isUpper_partner, hi]; rfl)
    rw [partner_partner] at h
    exact h.ne
  · exact (upper_z i hi).ne'

/-- The curve is simple: two parameters with the same three coordinates are the same point of
the circle. -/
theorem eq_of_xyz_eq {s t : ℝ} (hx : x s = x t) (hy : y s = y t) (hz : z s = z t) :
    sin s = sin t ∧ cos s = cos t := by
  by_contra hne
  obtain ⟨i, ⟨h1, h2⟩, h3, h4⟩ := double_point hx hy hne
  apply z_slotAngle_ne i
  have e1 : z s = z (slotAngle i) := by simp only [z, h1, h2]
  have e2 : z t = z (slotAngle (partner i)) := by simp only [z, h3, h4]
  rw [← e1, ← e2, hz]

end SixOneCurve

namespace FigureEightProjection

/-- The first coordinate of the figure-eight curve. -/
def x (t : ℝ) : ℝ := (2 + cos (2 * t)) * cos (3 * t)

/-- The second coordinate of the figure-eight curve. -/
def y (t : ℝ) : ℝ := (2 + cos (2 * t)) * sin (3 * t)

/-- The height of the figure-eight curve. -/
def z (t : ℝ) : ℝ := sin (4 * t)

/-- The derivative of the first coordinate. -/
def dx (t : ℝ) : ℝ :=
  -(2 * sin (2 * t)) * cos (3 * t) + (2 + cos (2 * t)) * (-(3 * sin (3 * t)))

/-- The derivative of the second coordinate. -/
def dy (t : ℝ) : ℝ :=
  -(2 * sin (2 * t)) * sin (3 * t) + (2 + cos (2 * t)) * (3 * cos (3 * t))

/-- The figure-eight curve has the coordinates `x`, `y`, `z`. -/
theorem figureEightCurve_eq (t : ℝ) : figureEightCurve t = !₂[x t, y t, z t] := rfl

/-- The derivative of the first coordinate is `dx`. -/
theorem hasDerivAt_x (t : ℝ) : HasDerivAt x (dx t) t :=
  hasDerivAt_euclidean_iff.1 (hasDerivAt_figureEightCurve t) 0

/-- The derivative of the second coordinate is `dy`. -/
theorem hasDerivAt_y (t : ℝ) : HasDerivAt y (dy t) t :=
  hasDerivAt_euclidean_iff.1 (hasDerivAt_figureEightCurve t) 1

/-- The planar velocity of the figure-eight curve vanishes nowhere. -/
theorem velocity_ne_zero (t : ℝ) : dx t ≠ 0 ∨ dy t ≠ 0 := by
  by_contra h
  obtain ⟨h0, h1⟩ := not_or.mp h
  rw [not_not] at h0 h1
  have key := figureEightCurve_planar_speed_sq t
  simp only [dx, dy] at h0 h1
  rw [h0, h1] at key
  have hpos : 0 < 2 + cos (2 * t) := by linarith [neg_one_le_cos (2 * t)]
  nlinarith [sq_nonneg (sin (2 * t)), sq_pos_of_pos hpos]

/-- The coordinates and the planar velocity at a parameter with `cos² = 3/4`. -/
theorem coords_of_cos_sq {t : ℝ} (h : cos t ^ 2 = 3 / 4) :
    x t = 0 ∧ y t = 5 * sin t ∧ z t = 2 * sin t * cos t ∧ dx t = -(15 * sin t) ∧
      dy t = -(2 * cos t) := by
  have hs : sin t ^ 2 = 1 / 4 := by linarith [sin_sq_add_cos_sq t]
  have h4 : 4 * t = 2 * (2 * t) := by ring
  simp only [x, y, z, dx, dy, h4, cos_two_mul, sin_two_mul, cos_three_mul, sin_three_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (4 * cos t * (1 + 2 * cos t ^ 2)) * h
  · linear_combination (2 * (3 * sin t - 4 * sin t ^ 3)) * h + (-10 * sin t) * hs
  · linear_combination (8 * sin t * cos t) * h
  · linear_combination (-16 * sin t * cos t ^ 2 - 6 * (3 * sin t - 4 * sin t ^ 3)) * h
      + (30 * sin t) * hs
  · linear_combination (12 * cos t * (1 + 2 * cos t ^ 2)) * h
      + (4 * cos t * (4 * sin t ^ 2 - 2)) * hs

/-- The coordinates and the planar velocity at a parameter with `sin² = 3/4`. -/
theorem coords_of_sin_sq {t : ℝ} (hs : sin t ^ 2 = 3 / 4) :
    x t = -(3 * cos t) ∧ y t = 0 ∧ z t = -(2 * sin t * cos t) ∧ dx t = 2 * sin t ∧
      dy t = -(9 * cos t) := by
  have h : cos t ^ 2 = 1 / 4 := by linarith [sin_sq_add_cos_sq t]
  have h4 : 4 * t = 2 * (2 * t) := by ring
  simp only [x, y, z, dx, dy, h4, cos_two_mul, sin_two_mul, cos_three_mul, sin_three_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (8 * cos t ^ 3) * h
  · linear_combination (-4 * sin t * (1 + 2 * cos t ^ 2)) * hs
  · linear_combination (8 * sin t * cos t) * h
  · linear_combination (-4 * sin t * (4 * cos t ^ 2 - 2)) * h
      + (12 * sin t * (1 + 2 * cos t ^ 2)) * hs
  · linear_combination (24 * cos t ^ 3) * h + (16 * cos t * sin t ^ 2) * hs

/-- The parameters at which the figure-eight curve passes through a double point of its
projection, in increasing order: `π/6`, `π/3`, `2π/3`, `5π/6`, `7π/6`, `4π/3`, `5π/3`,
`11π/6`. -/
def slotAngle : Fin 8 → ℝ :=
  ![π / 6, π / 3, π - π / 3, π - π / 6, π / 6 + π, π / 3 + π, 2 * π - π / 3, 2 * π - π / 6]

/-- The cosines of the parameters `slotAngle`. -/
def slotCos : Fin 8 → ℝ :=
  ![√3 / 2, 1 / 2, -(1 / 2), -(√3 / 2), -(√3 / 2), -(1 / 2), 1 / 2, √3 / 2]

/-- The sines of the parameters `slotAngle`. -/
def slotSin : Fin 8 → ℝ :=
  ![1 / 2, √3 / 2, √3 / 2, 1 / 2, -(1 / 2), -(√3 / 2), -(√3 / 2), -(1 / 2)]

/-- The index of the other parameter with the same double point. -/
def partner : Fin 8 → Fin 8 := ![3, 6, 5, 0, 7, 2, 1, 4]

/-- Whether the point of the curve at a parameter is the higher one of the two points over its
double point. -/
def isUpper : Fin 8 → Bool := ![true, false, true, false, true, false, true, false]

/-- Whether the crossing at a parameter is positive. -/
def isPositive : Fin 8 → Bool := ![false, true, true, false, false, true, true, false]

/-- The cosines of the listed parameters. -/
theorem cos_slotAngle (i : Fin 8) : cos (slotAngle i) = slotCos i := by
  fin_cases i <;> simp [slotAngle, slotCos]

/-- The sines of the listed parameters. -/
theorem sin_slotAngle (i : Fin 8) : sin (slotAngle i) = slotSin i := by
  fin_cases i <;> simp [slotAngle, slotSin]

/-- The other parameter of a double point is again paired with the first. -/
theorem partner_partner : ∀ i, partner (partner i) = i := by decide

/-- Of the two points over a double point exactly one is the higher one. -/
theorem isUpper_partner : ∀ i, isUpper (partner i) = !isUpper i := by decide

/-- The two passages through a double point belong to the same crossing. -/
theorem isPositive_partner : ∀ i, isPositive (partner i) = isPositive i := by decide

/-- The parameters of the passages through the double points are listed in increasing order. -/
theorem slotAngle_strictMono : StrictMono slotAngle := by
  have hpi := pi_pos
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · show π / 6 < π / 3
    linarith
  · show π / 3 < π - π / 3
    linarith
  · show π - π / 3 < π - π / 6
    linarith
  · show π - π / 6 < π / 6 + π
    linarith
  · show π / 6 + π < π / 3 + π
    linarith
  · show π / 3 + π < 2 * π - π / 3
    linarith
  · show 2 * π - π / 3 < 2 * π - π / 6
    linarith

/-- The listed parameters lie within one period. -/
theorem slotAngle_sub_lt (i j : Fin 8) : slotAngle i - slotAngle j < 2 * π := by
  have h1 : slotAngle i ≤ 2 * π - π / 6 := slotAngle_strictMono.monotone (Fin.le_last i)
  have h2 : π / 6 ≤ slotAngle j := slotAngle_strictMono.monotone (Fin.zero_le j)
  linarith [pi_pos]

/-- The double points of the projection: two different points of the circle with the same first
two coordinates are the points of parameters `slotAngle i` and `slotAngle (partner i)` for some
index `i`. -/
theorem double_point {s t : ℝ} (hx : x s = x t) (hy : y s = y t)
    (hne : ¬ (sin s = sin t ∧ cos s = cos t)) :
    ∃ i, (sin s = sin (slotAngle i) ∧ cos s = cos (slotAngle i)) ∧
      sin t = sin (slotAngle (partner i)) ∧ cos t = cos (slotAngle (partner i)) := by
  have key : ∀ i : Fin 8, cos s = slotCos i → sin s = slotSin i → cos t = slotCos (partner i) →
      sin t = slotSin (partner i) →
      ∃ i, (sin s = sin (slotAngle i) ∧ cos s = cos (slotAngle i)) ∧
        sin t = sin (slotAngle (partner i)) ∧ cos t = cos (slotAngle (partner i)) :=
    fun i a b c d => ⟨i, ⟨by rw [sin_slotAngle, b], by rw [cos_slotAngle, a]⟩,
      by rw [sin_slotAngle, d], by rw [cos_slotAngle, c]⟩
  obtain ⟨hc2, hc3, hs3⟩ := figureEightCurve_planar_eq hx hy
  have h1 := sin_sq_add_cos_sq s
  have h2 := sin_sq_add_cos_sq t
  have hcc : cos t ^ 2 = cos s ^ 2 := by
    rw [cos_two_mul, cos_two_mul] at hc2
    linarith
  have hss : sin t ^ 2 = sin s ^ 2 := by linarith
  rw [cos_three_mul, cos_three_mul] at hc3
  rw [sin_three_mul, sin_three_mul] at hs3
  have hr : (√3 / 2) ^ 2 = (3 : ℝ) / 4 := sqrt_three_div_two_sq
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hcc with hc | hc <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hss with hd | hd
  · exact absurd ⟨hd.symm, hc.symm⟩ hne
  · -- the same cosine and opposite sines: `sin 3s = 0`
    have hs0 : sin s ≠ 0 := fun h0 => hne ⟨by rw [hd, h0, neg_zero], hc.symm⟩
    have h3 : sin s * (3 - 4 * sin s ^ 2) = 0 := by
      rw [hd] at hs3
      linear_combination (1 / 2) * hs3
    have h4 : sin s ^ 2 = (√3 / 2) ^ 2 := by
      have := (mul_eq_zero.1 h3).resolve_left hs0
      linarith
    have h5 : cos s ^ 2 = (1 / 2) ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h6 | h6 <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h5 with h7 | h7
    · exact key 1 h7 h6 (hc.trans h7) (hd.trans (congrArg Neg.neg h6))
    · exact key 2 h7 h6 (hc.trans h7) (hd.trans (congrArg Neg.neg h6))
    · exact key 6 h7 h6 (hc.trans h7) (by rw [hd, h6, neg_neg]; rfl)
    · exact key 5 h7 h6 (hc.trans h7) (by rw [hd, h6, neg_neg]; rfl)
  · -- opposite cosines and the same sine: `cos 3s = 0`
    have hc0 : cos s ≠ 0 := fun h0 => hne ⟨hd.symm, by rw [hc, h0, neg_zero]⟩
    have h3 : cos s * (4 * cos s ^ 2 - 3) = 0 := by
      rw [hc] at hc3
      linear_combination (1 / 2) * hc3
    have h4 : cos s ^ 2 = (√3 / 2) ^ 2 := by
      have := (mul_eq_zero.1 h3).resolve_left hc0
      linarith
    have h5 : sin s ^ 2 = (1 / 2) ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h6 | h6 <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h5 with h7 | h7
    · exact key 0 h6 h7 (hc.trans (congrArg Neg.neg h6)) (hd.trans h7)
    · exact key 7 h6 h7 (hc.trans (congrArg Neg.neg h6)) (hd.trans h7)
    · exact key 3 h6 h7 (by rw [hc, h6, neg_neg]; rfl) (hd.trans h7)
    · exact key 4 h6 h7 (by rw [hc, h6, neg_neg]; rfl) (hd.trans h7)
  · -- opposite points: `cos 3s = 0` and `sin 3s = 0`
    exfalso
    rw [hc] at hc3
    rw [hd] at hs3
    have h3 : cos s * (4 * cos s ^ 2 - 3) = 0 := by linear_combination (1 / 2) * hc3
    have h4 : sin s * (3 - 4 * sin s ^ 2) = 0 := by linear_combination (1 / 2) * hs3
    rcases mul_eq_zero.1 h3 with h5 | h5 <;> rcases mul_eq_zero.1 h4 with h6 | h6
    · rw [h5, h6] at h1
      norm_num at h1
    · rw [h5] at h1
      nlinarith
    · rw [h6] at h1
      nlinarith
    · nlinarith

/-! ### The two points over each double point -/

/-- Two parameters `u`, `v` with `cos² u = 3/4` and `(cos v, sin v) = (-cos u, sin u)` lie over
the same point of the plane; if `sin u cos u > 0` the first is the higher one, and the planar
velocities at `u` and `v` form a negative pair. -/
theorem pair_of_cos_sq {u v : ℝ} (h : cos u ^ 2 = 3 / 4) (hc : cos v = -cos u)
    (hs : sin v = sin u) (hpos : 0 < sin u * cos u) {b : Bool} (hb : b = false) :
    (x u = x v ∧ y u = y v) ∧ z v < z u ∧ (b = true → 0 < dx u * dy v - dy u * dx v) ∧
      (b = false → dx u * dy v - dy u * dx v < 0) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := coords_of_cos_sq h
  obtain ⟨b1, b2, b3, b4, b5⟩ := coords_of_cos_sq (t := v) (by rw [hc, neg_sq, h])
  rw [a1, a2, a3, a4, a5, b1, b2, b3, b4, b5, hc, hs, hb]
  exact ⟨⟨rfl, rfl⟩, by linarith, fun h' => absurd h' (by decide), fun _ => by linarith⟩

/-- Two parameters `u`, `v` with `sin² u = 3/4` and `(cos v, sin v) = (cos u, -sin u)` lie over
the same point of the plane; if `sin u cos u < 0` the first is the higher one, and the planar
velocities at `u` and `v` form a positive pair. -/
theorem pair_of_sin_sq {u v : ℝ} (h : sin u ^ 2 = 3 / 4) (hc : cos v = cos u)
    (hs : sin v = -sin u) (hneg : sin u * cos u < 0) {b : Bool} (hb : b = true) :
    (x u = x v ∧ y u = y v) ∧ z v < z u ∧ (b = true → 0 < dx u * dy v - dy u * dx v) ∧
      (b = false → dx u * dy v - dy u * dx v < 0) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := coords_of_sin_sq h
  obtain ⟨b1, b2, b3, b4, b5⟩ := coords_of_sin_sq (t := v) (by rw [hs, neg_sq, h])
  rw [a1, a2, a3, a4, a5, b1, b2, b3, b4, b5, hc, hs, hb]
  exact ⟨⟨rfl, rfl⟩, by linarith, fun _ => by linarith, fun h' => absurd h' (by decide)⟩

/-- The two points over each double point: the two parameters have the same first two
coordinates, the parameter marked by `isUpper` is the higher one, and the planar velocities at
it and at the lower parameter form a positive pair exactly when `isPositive` holds. -/
theorem upper_pair : ∀ i, isUpper i = true →
    (x (slotAngle i) = x (slotAngle (partner i)) ∧ y (slotAngle i) = y (slotAngle (partner i))) ∧
      z (slotAngle (partner i)) < z (slotAngle i) ∧
      (isPositive i = true → 0 < dx (slotAngle i) * dy (slotAngle (partner i))
        - dy (slotAngle i) * dx (slotAngle (partner i))) ∧
      (isPositive i = false → dx (slotAngle i) * dy (slotAngle (partner i))
        - dy (slotAngle i) * dx (slotAngle (partner i)) < 0) := by
  have h3 : (0 : ℝ) < √3 := sqrt_pos.2 (by norm_num)
  have hr : (√3 / 2) ^ 2 = (3 : ℝ) / 4 := sqrt_three_div_two_sq
  intro i hi
  fin_cases i
  · exact pair_of_cos_sq (by rw [cos_slotAngle]; exact hr)
      (by rw [cos_slotAngle, cos_slotAngle]; rfl) (by rw [sin_slotAngle, sin_slotAngle]; rfl)
      (by rw [sin_slotAngle, cos_slotAngle]; show 0 < 1 / 2 * (√3 / 2); linarith) rfl
  · exact absurd hi (by decide)
  · exact pair_of_sin_sq (by rw [sin_slotAngle]; exact hr)
      (by rw [cos_slotAngle, cos_slotAngle]; rfl) (by rw [sin_slotAngle, sin_slotAngle]; rfl)
      (by rw [sin_slotAngle, cos_slotAngle]; show √3 / 2 * -(1 / 2) < 0; linarith) rfl
  · exact absurd hi (by decide)
  · exact pair_of_cos_sq (by rw [cos_slotAngle]; exact (neg_sq _).trans hr)
      (by rw [cos_slotAngle, cos_slotAngle]; exact (neg_neg _).symm)
      (by rw [sin_slotAngle, sin_slotAngle]; rfl)
      (by rw [sin_slotAngle, cos_slotAngle]; show 0 < -(1 / 2) * -(√3 / 2); linarith) rfl
  · exact absurd hi (by decide)
  · exact pair_of_sin_sq (by rw [sin_slotAngle]; exact (neg_sq _).trans hr)
      (by rw [cos_slotAngle, cos_slotAngle]; rfl)
      (by rw [sin_slotAngle, sin_slotAngle]; exact (neg_neg _).symm)
      (by rw [sin_slotAngle, cos_slotAngle]; show -(√3 / 2) * (1 / 2) < 0; linarith) rfl
  · exact absurd hi (by decide)

/-- The two parameters of a double point have the same first two coordinates. -/
theorem upper_xy (i : Fin 8) (hi : isUpper i = true) :
    x (slotAngle i) = x (slotAngle (partner i)) ∧ y (slotAngle i) = y (slotAngle (partner i)) :=
  (upper_pair i hi).1

/-- At the parameters marked by `isUpper` the curve is above its other point over the same
double point. -/
theorem upper_z (i : Fin 8) (hi : isUpper i = true) :
    z (slotAngle (partner i)) < z (slotAngle i) :=
  (upper_pair i hi).2.1

/-- The signs of the crossings: at the upper parameter of a double point, the planar velocities
at it and at the lower parameter form a positive pair exactly when `isPositive` holds. -/
theorem upper_det (i : Fin 8) (hi : isUpper i = true) :
    (isPositive i = true → 0 < dx (slotAngle i) * dy (slotAngle (partner i))
      - dy (slotAngle i) * dx (slotAngle (partner i))) ∧
    (isPositive i = false → dx (slotAngle i) * dy (slotAngle (partner i))
      - dy (slotAngle i) * dx (slotAngle (partner i)) < 0) :=
  (upper_pair i hi).2.2

end FigureEightProjection

end Knot
