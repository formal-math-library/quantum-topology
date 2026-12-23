/-
The arcs of the model unoriented skein triple of Euclidean 3-space.
-/
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Squeeze
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The arcs of the model unoriented skein triple

The links of the model triple are made of arcs of two kinds between unit vectors `a`, `b` of
`ℝ³` with inner product `-1/3`: arcs inside the closed unit ball, the images of the straight
segments under the homeomorphism `Knot.ballSqueeze`, and arcs outside the open unit ball.  All of
them are pieces of closed curves `Knot.tetraPoint w (cos s) (sin s)` given by one formula: with
`g = expNegInvGlue`, the point `Knot.tetraPoint w x y` lies on the ray through
`g x • w 0 + g y • w 1 + g (-x) • w 2 + g (-y) • w 3` at the distance `Knot.tetraRadius x y`
from the origin.

## Main definitions and results

* `Knot.tetraRadius`, `Knot.tetraPoint`: the distance from the origin and the point.
* `Knot.tetraInLeg a b`, `Knot.tetraOutLeg a b`: the arcs from `a` to `b` inside and outside the
  ball.
* `Knot.setOf_tetraPoint`: the closed curve is the union of two arcs inside and two arcs outside.
* `Knot.tetraInLeg_eq_image_segment`: the arc inside the ball is the image of the segment under
  `Knot.ballSqueeze`.
-/

open Set

noncomputable section

namespace Knot

/-! ### The flat function -/

/-- For `x > 0` the value `expNegInvGlue x` is `exp (-x⁻¹)`. -/
theorem expNegInvGlue_of_pos {x : ℝ} (h : 0 < x) : expNegInvGlue x = Real.exp (-x⁻¹) := by
  rw [expNegInvGlue, if_neg (not_le.2 h)]

/-- For `x > 0` the logarithm of `expNegInvGlue x` is `-x⁻¹`. -/
theorem log_expNegInvGlue {x : ℝ} (h : 0 < x) : Real.log (expNegInvGlue x) = -x⁻¹ := by
  rw [expNegInvGlue_of_pos h, Real.log_exp]

/-- The value of `expNegInvGlue` at `1` is `exp (-1)`. -/
theorem expNegInvGlue_one : expNegInvGlue 1 = Real.exp (-1) := by
  rw [expNegInvGlue_of_pos one_pos, inv_one]

/-- The function `expNegInvGlue` is monotone: the differences `expNegInvGlue a - expNegInvGlue b`
and `a - b` have a non-negative product. -/
theorem expNegInvGlue_sub_mul_sub_nonneg (a b : ℝ) :
    0 ≤ (expNegInvGlue a - expNegInvGlue b) * (a - b) := by
  rcases le_total a b with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (expNegInvGlue.monotone h)) (sub_nonpos.2 h)
  · exact mul_nonneg (sub_nonneg.2 (expNegInvGlue.monotone h)) (sub_nonneg.2 h)

/-- The logarithm of `8 / 3` is less than `1`. -/
theorem log_eight_thirds_lt_one : Real.log (8 / 3) < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have := Real.exp_one_gt_d9
  linarith

/-- For `0 < G ≤ 2 * exp (-1)` the number `1 - log (8 / 3) + 2 * log G` is negative. -/
theorem one_sub_log_add_two_mul_log_neg {G : ℝ} (h0 : 0 < G) (h : G ≤ 2 * Real.exp (-1)) :
    1 - Real.log (8 / 3) + 2 * Real.log G < 0 := by
  have hpos := Real.exp_pos (-1)
  have he : Real.exp (-1) < 2 / 3 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.exp_one_gt_d9
    linarith
  have h1 : G ^ 2 ≤ (2 * Real.exp (-1)) ^ 2 := pow_le_pow_left₀ h0.le h 2
  have h2 : G ^ 2 < 8 / 3 * Real.exp (-1) := by nlinarith
  have h3 : Real.log (G ^ 2) < Real.log (8 / 3 * Real.exp (-1)) :=
    Real.log_lt_log (by positivity) h2
  rw [Real.log_pow, Real.log_mul (by norm_num) hpos.ne', Real.log_exp] at h3
  push_cast at h3
  linarith

/-! ### The distance from the origin -/

/-- The sum of the four weights `g x`, `g y`, `g (-x)`, `g (-y)`. -/
def tetraWeight (x y : ℝ) : ℝ :=
  expNegInvGlue x + expNegInvGlue y + expNegInvGlue (-x) + expNegInvGlue (-y)

/-- The denominator of `Knot.tetraRadius`. -/
def tetraDenom (x y : ℝ) : ℝ :=
  (expNegInvGlue x + expNegInvGlue y - expNegInvGlue (-x) - expNegInvGlue (-y)) /
      tetraWeight x y * (x + y) +
    x * y * (1 - Real.log (8 / 3) + 2 * Real.log (tetraWeight x y))

/-- The distance from the origin of the point of the model curves with the parameter `(x, y)` on
the unit circle: less than `1` where `x y > 0`, greater than `1` where `x y < 0`. -/
def tetraRadius (x y : ℝ) : ℝ := 1 - x * y / tetraDenom x y

/-- The weight `Knot.tetraWeight` does not change when both arguments change their signs. -/
theorem tetraWeight_neg_neg (x y : ℝ) : tetraWeight (-x) (-y) = tetraWeight x y := by
  simp only [tetraWeight, neg_neg]
  ring

/-- The weight `Knot.tetraWeight` does not change when the two arguments are exchanged and change
their signs. -/
theorem tetraWeight_swap_neg (x y : ℝ) : tetraWeight (-y) (-x) = tetraWeight x y := by
  simp only [tetraWeight, neg_neg]
  ring

/-- The denominator `Knot.tetraDenom` does not change when both arguments change their signs. -/
theorem tetraDenom_neg_neg (x y : ℝ) : tetraDenom (-x) (-y) = tetraDenom x y := by
  simp only [tetraDenom, tetraWeight_neg_neg, neg_neg]
  ring

/-- The denominator `Knot.tetraDenom` does not change when the two arguments are exchanged and
change their signs. -/
theorem tetraDenom_swap_neg (x y : ℝ) : tetraDenom (-y) (-x) = tetraDenom x y := by
  simp only [tetraDenom, tetraWeight_swap_neg, neg_neg]
  ring

/-- The distance `Knot.tetraRadius` does not change when both arguments change their signs. -/
theorem tetraRadius_neg_neg (x y : ℝ) : tetraRadius (-x) (-y) = tetraRadius x y := by
  simp only [tetraRadius, tetraDenom_neg_neg]
  ring

/-- The distance `Knot.tetraRadius` does not change when the two arguments are exchanged and change
their signs. -/
theorem tetraRadius_swap_neg (x y : ℝ) : tetraRadius (-y) (-x) = tetraRadius x y := by
  simp only [tetraRadius, tetraDenom_swap_neg]
  ring

/-- The weight `Knot.tetraWeight x y` is positive for `(x, y)` on the unit circle. -/
theorem tetraWeight_pos {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) : 0 < tetraWeight x y := by
  have h0 := expNegInvGlue.nonneg x
  have h1 := expNegInvGlue.nonneg y
  have h2 := expNegInvGlue.nonneg (-x)
  have h3 := expNegInvGlue.nonneg (-y)
  unfold tetraWeight
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have := expNegInvGlue.pos_of_pos (neg_pos.2 hx)
    linarith
  · rcases lt_trichotomy y 0 with hy | hy | hy
    · have := expNegInvGlue.pos_of_pos (neg_pos.2 hy)
      linarith
    · subst hx hy
      norm_num at h
    · have := expNegInvGlue.pos_of_pos hy
      linarith
  · have := expNegInvGlue.pos_of_pos hx
    linarith

/-- For non-negative `x`, `y` the weight `Knot.tetraWeight x y` is `expNegInvGlue x + expNegInvGlue
y`. -/
theorem tetraWeight_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    tetraWeight x y = expNegInvGlue x + expNegInvGlue y := by
  rw [tetraWeight, expNegInvGlue.zero_of_nonpos (neg_nonpos.2 hx),
    expNegInvGlue.zero_of_nonpos (neg_nonpos.2 hy), add_zero, add_zero]

/-- For `(x, y)` on the unit circle with non-negative coordinates the denominator `Knot.tetraDenom x
y` is `x + y + x * y * (1 - log (8 / 3) + 2 * log (expNegInvGlue x + expNegInvGlue y))`. -/
theorem tetraDenom_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 + y ^ 2 = 1) :
    tetraDenom x y = x + y + x * y *
      (1 - Real.log (8 / 3) + 2 * Real.log (expNegInvGlue x + expNegInvGlue y)) := by
  have hpos := tetraWeight_pos h
  rw [tetraDenom, expNegInvGlue.zero_of_nonpos (neg_nonpos.2 hx),
    expNegInvGlue.zero_of_nonpos (neg_nonpos.2 hy), sub_zero, sub_zero,
    ← tetraWeight_of_nonneg hx hy, div_self hpos.ne', one_mul]

/-- The denominator `Knot.tetraDenom x y` is positive for `(x, y)` on the unit circle with
non-negative coordinates. -/
theorem tetraDenom_pos_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 + y ^ 2 = 1) :
    0 < tetraDenom x y := by
  rw [tetraDenom_of_nonneg hx hy h]
  have hc : 0 < 1 - Real.log (8 / 3) := by linarith [log_eight_thirds_lt_one]
  rcases hx.eq_or_lt with rfl | hx'
  · have : y = 1 := by nlinarith
    subst this
    simp
  rcases hy.eq_or_lt with rfl | hy'
  · have : x = 1 := by nlinarith
    subst this
    simp
  have hgx := expNegInvGlue.pos_of_pos hx'
  have hgy := expNegInvGlue.pos_of_pos hy'
  have h1 : -x⁻¹ < Real.log (expNegInvGlue x + expNegInvGlue y) := by
    rw [← log_expNegInvGlue hx']
    exact Real.log_lt_log hgx (by linarith)
  have h2 : -y⁻¹ < Real.log (expNegInvGlue x + expNegInvGlue y) := by
    rw [← log_expNegInvGlue hy']
    exact Real.log_lt_log hgy (by linarith)
  have hxy : 0 < x * y := mul_pos hx' hy'
  have e1 : x * y * (2 * -x⁻¹) = -2 * y := by
    field_simp
  have e2 : x * y * (2 * -y⁻¹) = -2 * x := by
    field_simp
  have i1 : x * y * (2 * -x⁻¹) < x * y * (2 * Real.log (expNegInvGlue x + expNegInvGlue y)) :=
    mul_lt_mul_of_pos_left (by linarith) hxy
  have i2 : x * y * (2 * -y⁻¹) < x * y * (2 * Real.log (expNegInvGlue x + expNegInvGlue y)) :=
    mul_lt_mul_of_pos_left (by linarith) hxy
  have hc' : 0 < x * y * (1 - Real.log (8 / 3)) := mul_pos hxy hc
  have e3 : x * y * (1 - Real.log (8 / 3) + 2 * Real.log (expNegInvGlue x + expNegInvGlue y)) =
      x * y * (1 - Real.log (8 / 3)) + x * y *
        (2 * Real.log (expNegInvGlue x + expNegInvGlue y)) := by ring
  rcases le_total x y with hle | hle <;> linarith

/-- The denominator `Knot.tetraDenom x y` is positive for `(x, y)` on the unit circle with `0 ≤ x`
and `y ≤ 0`. -/
theorem tetraDenom_pos_of_nonneg_of_nonpos {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 0)
    (h : x ^ 2 + y ^ 2 = 1) : 0 < tetraDenom x y := by
  rcases hx.eq_or_lt with rfl | hx'
  · rw [← tetraDenom_neg_neg]
    exact tetraDenom_pos_of_nonneg (by simp) (neg_nonneg.2 hy) (by simpa using h)
  rcases hy.eq_or_lt with rfl | hy'
  · exact tetraDenom_pos_of_nonneg hx le_rfl h
  have hW : tetraWeight x y = expNegInvGlue x + expNegInvGlue (-y) := by
    rw [tetraWeight, expNegInvGlue.zero_of_nonpos hy,
      expNegInvGlue.zero_of_nonpos (neg_nonpos.2 hx)]
    ring
  have hWpos := tetraWeight_pos h
  have hx1 : x ≤ 1 := by nlinarith
  have hy1 : -y ≤ 1 := by nlinarith
  have hG : tetraWeight x y ≤ 2 * Real.exp (-1) := by
    have i1 := expNegInvGlue.monotone hx1
    have i2 := expNegInvGlue.monotone hy1
    rw [expNegInvGlue_one] at i1 i2
    rw [hW]
    linarith
  have hlog := one_sub_log_add_two_mul_log_neg hWpos hG
  have hfirst : 0 ≤ (expNegInvGlue x + expNegInvGlue y - expNegInvGlue (-x) - expNegInvGlue (-y)) /
      tetraWeight x y * (x + y) := by
    rw [expNegInvGlue.zero_of_nonpos hy, expNegInvGlue.zero_of_nonpos (neg_nonpos.2 hx),
      div_mul_eq_mul_div]
    refine div_nonneg ?_ hWpos.le
    have := expNegInvGlue_sub_mul_sub_nonneg x (-y)
    simpa [sub_neg_eq_add] using this
  have hsecond : 0 < x * y * (1 - Real.log (8 / 3) + 2 * Real.log (tetraWeight x y)) :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hx' hy') hlog
  unfold tetraDenom
  linarith

/-- The denominator of `Knot.tetraRadius` is positive on the unit circle. -/
theorem tetraDenom_pos {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) : 0 < tetraDenom x y := by
  have h' : (-x) ^ 2 + (-y) ^ 2 = 1 := by simpa using h
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · exact tetraDenom_pos_of_nonneg hx hy h
  · exact tetraDenom_pos_of_nonneg_of_nonpos hx hy h
  · rw [← tetraDenom_neg_neg]
    exact tetraDenom_pos_of_nonneg_of_nonpos (neg_nonneg.2 hx) (neg_nonpos.2 hy) h'
  · rw [← tetraDenom_neg_neg]
    exact tetraDenom_pos_of_nonneg (neg_nonneg.2 hx) (neg_nonneg.2 hy) h'

/-- The distance `Knot.tetraRadius x y` is less than `1` for `(x, y)` on the unit circle with `x * y
> 0`. -/
theorem tetraRadius_lt_one {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) (hxy : 0 < x * y) :
    tetraRadius x y < 1 := by
  have := div_pos hxy (tetraDenom_pos h)
  unfold tetraRadius
  linarith

/-- The distance `Knot.tetraRadius x y` is greater than `1` for `(x, y)` on the unit circle with `x
* y < 0`. -/
theorem one_lt_tetraRadius {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) (hxy : x * y < 0) :
    1 < tetraRadius x y := by
  have := div_neg_of_neg_of_pos hxy (tetraDenom_pos h)
  unfold tetraRadius
  linarith

/-- The distance `Knot.tetraRadius x y` is `1` when `x * y = 0`. -/
theorem tetraRadius_eq_one {x y : ℝ} (hxy : x * y = 0) : tetraRadius x y = 1 := by
  simp [tetraRadius, hxy]

/-! ### Combinations of two unit vectors with inner product `-1/3` -/

/-- For unit vectors `a`, `b` with inner product `-1/3` the square of the norm of `α • a + β • b` is
`α ^ 2 + β ^ 2 - 2 / 3 * (α * β)`. -/
theorem norm_sq_combo {a b : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : inner ℝ a b = -(1 / 3 : ℝ)) (α β : ℝ) :
    ‖α • a + β • b‖ ^ 2 = α ^ 2 + β ^ 2 - 2 / 3 * (α * β) := by
  rw [norm_add_sq_real, norm_smul, norm_smul, ha, hb, real_inner_smul_left, real_inner_smul_right,
    hab, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
  ring

/-- For unit vectors `a`, `b` with inner product `-1/3` the combination `α • a + β • b` is not zero
when `α + β > 0`. -/
theorem combo_ne_zero {a b : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : inner ℝ a b = -(1 / 3 : ℝ)) {α β : ℝ} (h : 0 < α + β) : α • a + β • b ≠ 0 := by
  intro hz
  have h1 := norm_sq_combo ha hb hab α β
  rw [hz, norm_zero] at h1
  nlinarith [sq_nonneg (α - β), mul_pos h h]

/-- The unit vector on the ray through `α • a + β • b`. -/
def tetraDir (a b : EuclideanSpace ℝ (Fin 3)) (α β : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ‖α • a + β • b‖⁻¹ • (α • a + β • b)

/-- For unit vectors `a`, `b` with inner product `-1/3` and `α + β > 0` the vector `Knot.tetraDir a
b α β` has norm `1`. -/
theorem norm_tetraDir {a b : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : inner ℝ a b = -(1 / 3 : ℝ)) {α β : ℝ} (h : 0 < α + β) : ‖tetraDir a b α β‖ = 1 := by
  rw [tetraDir, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (combo_ne_zero ha hb hab h))]

/-- The vector `Knot.tetraDir a b α β` does not change when the two vectors and the two coefficients
are exchanged. -/
theorem tetraDir_comm (a b : EuclideanSpace ℝ (Fin 3)) (α β : ℝ) :
    tetraDir a b α β = tetraDir b a β α := by
  rw [tetraDir, tetraDir, add_comm]

/-- For a unit vector `a` and `α > 0` the vector `Knot.tetraDir a b α 0` is `a`. -/
theorem tetraDir_left {a : EuclideanSpace ℝ (Fin 3)} (b : EuclideanSpace ℝ (Fin 3)) (ha : ‖a‖ = 1)
    {α : ℝ} (hα : 0 < α) :
    tetraDir a b α 0 = a := by
  rw [tetraDir, zero_smul, add_zero, norm_smul, ha, mul_one, Real.norm_of_nonneg hα.le, smul_smul,
    inv_mul_cancel₀ hα.ne', one_smul]

/-- For a unit vector `b` and `β > 0` the vector `Knot.tetraDir a b 0 β` is `b`. -/
theorem tetraDir_right (a : EuclideanSpace ℝ (Fin 3)) {b : EuclideanSpace ℝ (Fin 3)} (hb : ‖b‖ = 1)
    {β : ℝ} (hβ : 0 < β) :
    tetraDir a b 0 β = b := by
  rw [tetraDir_comm, tetraDir_left a hb hβ]

/-! ### The points of the closed curves -/

/-- The combination of four vectors with the weights `g x`, `g y`, `g (-x)`, `g (-y)`. -/
def tetraVector (w : Fin 4 → EuclideanSpace ℝ (Fin 3)) (x y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  expNegInvGlue x • w 0 + expNegInvGlue y • w 1 + expNegInvGlue (-x) • w 2 +
    expNegInvGlue (-y) • w 3

/-- The point on the ray through `Knot.tetraVector w x y` at the distance `Knot.tetraRadius x y`
from the origin. -/
def tetraPoint (w : Fin 4 → EuclideanSpace ℝ (Fin 3)) (x y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  tetraRadius x y • (‖tetraVector w x y‖⁻¹ • tetraVector w x y)

/-- For non-negative `x`, `y` the vector `Knot.tetraVector w x y` is `expNegInvGlue x • w 0 +
expNegInvGlue y • w 1`. -/
theorem tetraVector_of_nonneg_of_nonneg (w : Fin 4 → EuclideanSpace ℝ (Fin 3)) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    tetraVector w x y = expNegInvGlue x • w 0 + expNegInvGlue y • w 1 := by
  rw [tetraVector, expNegInvGlue.zero_of_nonpos (neg_nonpos.2 hx),
    expNegInvGlue.zero_of_nonpos (neg_nonpos.2 hy), zero_smul, zero_smul, add_zero, add_zero]

/-- For `x ≤ 0 ≤ y` the vector `Knot.tetraVector w x y` is `expNegInvGlue y • w 1 + expNegInvGlue
(-x) • w 2`. -/
theorem tetraVector_of_nonpos_of_nonneg (w : Fin 4 → EuclideanSpace ℝ (Fin 3)) {x y : ℝ}
    (hx : x ≤ 0) (hy : 0 ≤ y) :
    tetraVector w x y = expNegInvGlue y • w 1 + expNegInvGlue (-x) • w 2 := by
  rw [tetraVector, expNegInvGlue.zero_of_nonpos hx,
    expNegInvGlue.zero_of_nonpos (neg_nonpos.2 hy), zero_smul, zero_smul, add_zero, zero_add]

/-- For non-positive `x`, `y` the vector `Knot.tetraVector w x y` is `expNegInvGlue (-x) • w 2 +
expNegInvGlue (-y) • w 3`. -/
theorem tetraVector_of_nonpos_of_nonpos (w : Fin 4 → EuclideanSpace ℝ (Fin 3)) {x y : ℝ}
    (hx : x ≤ 0) (hy : y ≤ 0) :
    tetraVector w x y = expNegInvGlue (-x) • w 2 + expNegInvGlue (-y) • w 3 := by
  rw [tetraVector, expNegInvGlue.zero_of_nonpos hx, expNegInvGlue.zero_of_nonpos hy, zero_smul,
    zero_smul, zero_add, zero_add]

/-- For `y ≤ 0 ≤ x` the vector `Knot.tetraVector w x y` is `expNegInvGlue (-y) • w 3 + expNegInvGlue
x • w 0`. -/
theorem tetraVector_of_nonneg_of_nonpos (w : Fin 4 → EuclideanSpace ℝ (Fin 3)) {x y : ℝ}
    (hx : 0 ≤ x) (hy : y ≤ 0) :
    tetraVector w x y = expNegInvGlue (-y) • w 3 + expNegInvGlue x • w 0 := by
  rw [tetraVector, expNegInvGlue.zero_of_nonpos hy,
    expNegInvGlue.zero_of_nonpos (neg_nonpos.2 hx), zero_smul, zero_smul, add_zero, add_zero,
    add_comm]

/-- For non-negative `x`, `y` the point `Knot.tetraPoint w x y` is `Knot.tetraRadius x y` times the
vector `Knot.tetraDir (w 0) (w 1) (expNegInvGlue x) (expNegInvGlue y)`. -/
theorem tetraPoint_of_nonneg_of_nonneg (w : Fin 4 → EuclideanSpace ℝ (Fin 3)) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    tetraPoint w x y =
      tetraRadius x y • tetraDir (w 0) (w 1) (expNegInvGlue x) (expNegInvGlue y) := by
  rw [tetraPoint, tetraVector_of_nonneg_of_nonneg w hx hy, tetraDir]

/-- For `x ≤ 0 ≤ y` the point `Knot.tetraPoint w x y` is `Knot.tetraRadius x y` times the vector
`Knot.tetraDir (w 1) (w 2) (expNegInvGlue y) (expNegInvGlue (-x))`. -/
theorem tetraPoint_of_nonpos_of_nonneg (w : Fin 4 → EuclideanSpace ℝ (Fin 3)) {x y : ℝ} (hx : x ≤ 0)
    (hy : 0 ≤ y) :
    tetraPoint w x y =
      tetraRadius x y • tetraDir (w 1) (w 2) (expNegInvGlue y) (expNegInvGlue (-x)) := by
  rw [tetraPoint, tetraVector_of_nonpos_of_nonneg w hx hy, tetraDir]

/-- For non-positive `x`, `y` the point `Knot.tetraPoint w x y` is `Knot.tetraRadius x y` times the
vector `Knot.tetraDir (w 2) (w 3) (expNegInvGlue (-x)) (expNegInvGlue (-y))`. -/
theorem tetraPoint_of_nonpos_of_nonpos (w : Fin 4 → EuclideanSpace ℝ (Fin 3)) {x y : ℝ} (hx : x ≤ 0)
    (hy : y ≤ 0) :
    tetraPoint w x y =
      tetraRadius x y • tetraDir (w 2) (w 3) (expNegInvGlue (-x)) (expNegInvGlue (-y)) := by
  rw [tetraPoint, tetraVector_of_nonpos_of_nonpos w hx hy, tetraDir]

/-- For `y ≤ 0 ≤ x` the point `Knot.tetraPoint w x y` is `Knot.tetraRadius x y` times the vector
`Knot.tetraDir (w 3) (w 0) (expNegInvGlue (-y)) (expNegInvGlue x)`. -/
theorem tetraPoint_of_nonneg_of_nonpos (w : Fin 4 → EuclideanSpace ℝ (Fin 3)) {x y : ℝ} (hx : 0 ≤ x)
    (hy : y ≤ 0) :
    tetraPoint w x y =
      tetraRadius x y • tetraDir (w 3) (w 0) (expNegInvGlue (-y)) (expNegInvGlue x) := by
  rw [tetraPoint, tetraVector_of_nonneg_of_nonpos w hx hy, tetraDir]

/-! ### The arcs -/

/-- The arc from `a` to `b` inside the closed unit ball. -/
def tetraInLeg (a b : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x ^ 2 + y ^ 2 = 1 ∧
    q = tetraRadius x y • tetraDir a b (expNegInvGlue x) (expNegInvGlue y)}

/-- The arc from `a` to `b` outside the open unit ball. -/
def tetraOutLeg (a b : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | ∃ x y : ℝ, x ≤ 0 ∧ 0 ≤ y ∧ x ^ 2 + y ^ 2 = 1 ∧
    q = tetraRadius x y • tetraDir a b (expNegInvGlue y) (expNegInvGlue (-x))}

/-- The closed curve of the points `Knot.tetraPoint w x y`, for `(x, y)` on the unit circle, is
the union of two arcs inside the ball and two arcs outside. -/
theorem setOf_tetraPoint (w : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    {q | ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ q = tetraPoint w x y} =
      tetraInLeg (w 0) (w 1) ∪ tetraOutLeg (w 1) (w 2) ∪ tetraInLeg (w 2) (w 3) ∪
        tetraOutLeg (w 3) (w 0) := by
  ext q
  simp only [mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨x, y, h, rfl⟩
    have h' : (-x) ^ 2 + (-y) ^ 2 = 1 := by simpa using h
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · exact Or.inl (Or.inl (Or.inl ⟨x, y, hx, hy, h, tetraPoint_of_nonneg_of_nonneg w hx hy⟩))
    · refine Or.inr ⟨-x, -y, neg_nonpos.2 hx, neg_nonneg.2 hy, h', ?_⟩
      rw [tetraPoint_of_nonneg_of_nonpos w hx hy, tetraRadius_neg_neg, neg_neg]
    · exact Or.inl (Or.inl (Or.inr ⟨x, y, hx, hy, h, tetraPoint_of_nonpos_of_nonneg w hx hy⟩))
    · refine Or.inl (Or.inr ⟨-x, -y, neg_nonneg.2 hx, neg_nonneg.2 hy, h', ?_⟩)
      rw [tetraPoint_of_nonpos_of_nonpos w hx hy, tetraRadius_neg_neg]
  · rintro (((⟨x, y, hx, hy, h, rfl⟩ | ⟨x, y, hx, hy, h, rfl⟩) | ⟨x, y, hx, hy, h, rfl⟩) |
      ⟨x, y, hx, hy, h, rfl⟩)
    · exact ⟨x, y, h, (tetraPoint_of_nonneg_of_nonneg w hx hy).symm⟩
    · exact ⟨x, y, h, (tetraPoint_of_nonpos_of_nonneg w hx hy).symm⟩
    · refine ⟨-x, -y, by simpa using h, ?_⟩
      rw [tetraPoint_of_nonpos_of_nonpos w (neg_nonpos.2 hx) (neg_nonpos.2 hy), tetraRadius_neg_neg,
        neg_neg, neg_neg]
    · refine ⟨-x, -y, by simpa using h, ?_⟩
      rw [tetraPoint_of_nonneg_of_nonpos w (neg_nonneg.2 hx) (neg_nonpos.2 hy), tetraRadius_neg_neg,
        neg_neg]

/-- The arc outside the ball from `a` to `b` lies in the arc outside the ball from `b` to `a`. -/
theorem tetraOutLeg_subset_comm (a b : EuclideanSpace ℝ (Fin 3)) :
    tetraOutLeg a b ⊆ tetraOutLeg b a := by
  rintro q ⟨x, y, hx, hy, h, rfl⟩
  refine ⟨-y, -x, neg_nonpos.2 hy, neg_nonneg.2 hx, by linarith [neg_sq x, neg_sq y], ?_⟩
  rw [tetraRadius_swap_neg, neg_neg, tetraDir_comm]

/-- The arc outside the ball from `a` to `b` is the arc outside the ball from `b` to `a`. -/
theorem tetraOutLeg_comm (a b : EuclideanSpace ℝ (Fin 3)) : tetraOutLeg a b = tetraOutLeg b a :=
  (tetraOutLeg_subset_comm a b).antisymm (tetraOutLeg_subset_comm b a)

/-- A unit vector `a` lies on the arc `Knot.tetraOutLeg a b`. -/
theorem left_mem_tetraOutLeg {a : EuclideanSpace ℝ (Fin 3)} (b : EuclideanSpace ℝ (Fin 3))
    (ha : ‖a‖ = 1) : a ∈ tetraOutLeg a b := by
  refine ⟨0, 1, le_rfl, zero_le_one, by norm_num, ?_⟩
  rw [tetraRadius_eq_one (by simp), neg_zero, expNegInvGlue.zero,
    tetraDir_left b ha (expNegInvGlue.pos_of_pos one_pos), one_smul]

/-- A unit vector `b` lies on the arc `Knot.tetraOutLeg a b`. -/
theorem right_mem_tetraOutLeg (a : EuclideanSpace ℝ (Fin 3)) {b : EuclideanSpace ℝ (Fin 3)}
    (hb : ‖b‖ = 1) : b ∈ tetraOutLeg a b := by
  rw [tetraOutLeg_comm]
  exact left_mem_tetraOutLeg a hb

/-- A point of the arc outside the ball from `a` to `b` is `a`, or `b`, or has norm greater
than `1`. -/
theorem eq_or_eq_or_one_lt_norm_of_mem_tetraOutLeg {a b : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1)
    (hab : inner ℝ a b = -(1 / 3 : ℝ)) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ tetraOutLeg a b) :
    q = a ∨ q = b ∨ 1 < ‖q‖ := by
  obtain ⟨x, y, hx, hy, h, rfl⟩ := hq
  rcases hx.eq_or_lt with rfl | hx'
  · have hy1 : y = 1 := by nlinarith
    subst hy1
    left
    rw [tetraRadius_eq_one (by simp), neg_zero, expNegInvGlue.zero,
      tetraDir_left b ha (expNegInvGlue.pos_of_pos one_pos), one_smul]
  rcases hy.eq_or_lt with rfl | hy'
  · have hx1 : x = -1 := by nlinarith
    subst hx1
    right; left
    rw [tetraRadius_eq_one (by simp), neg_neg, expNegInvGlue.zero,
      tetraDir_right a hb (expNegInvGlue.pos_of_pos one_pos), one_smul]
  · right; right
    have hr := one_lt_tetraRadius h (mul_neg_of_neg_of_pos hx' hy')
    have hpos : 0 < expNegInvGlue y + expNegInvGlue (-x) := by
      have := expNegInvGlue.pos_of_pos hy'
      have := expNegInvGlue.nonneg (-x)
      linarith
    rw [norm_smul, norm_tetraDir ha hb hab hpos, mul_one, Real.norm_of_nonneg (by linarith)]
    exact hr

/-! ### The arcs inside the ball are the images of the segments -/

/-- For unit vectors `a`, `b` with inner product `-1/3` and `α + β > 0` the vector `Knot.tetraDir a
b α β` is the combination `(α / (α + β)) • a + (β / (α + β)) • b` divided by its norm. -/
theorem tetraDir_eq_smul {a b : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : inner ℝ a b = -(1 / 3 : ℝ)) {α β : ℝ} (h : 0 < α + β) :
    tetraDir a b α β =
      ‖(α / (α + β)) • a + (β / (α + β)) • b‖⁻¹ • ((α / (α + β)) • a + (β / (α + β)) • b) := by
  have hsum : α / (α + β) + β / (α + β) = 1 := by
    field_simp
  have hp : (α / (α + β)) • a + (β / (α + β)) • b ≠ 0 :=
    combo_ne_zero ha hb hab (by rw [hsum]; exact one_pos)
  have hV : α • a + β • b = (α + β) • ((α / (α + β)) • a + (β / (α + β)) • b) := by
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h.ne', mul_div_cancel₀ _ h.ne']
  rw [tetraDir, hV, norm_smul, Real.norm_of_nonneg h.le, smul_smul]
  congr 1
  have := norm_ne_zero_iff.2 hp
  field_simp

/-- On the arcs inside the ball the distance from the origin is the profile of
`Knot.ballSqueeze` at the norm of the point of the segment on the same ray. -/
theorem tetraRadius_eq_ballProfile {a b : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : inner ℝ a b = -(1 / 3 : ℝ)) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 + y ^ 2 = 1) :
    tetraRadius x y = ballProfile ‖(expNegInvGlue x / (expNegInvGlue x + expNegInvGlue y)) • a +
      (expNegInvGlue y / (expNegInvGlue x + expNegInvGlue y)) • b‖ := by
  have hG : 0 < expNegInvGlue x + expNegInvGlue y := by
    rw [← tetraWeight_of_nonneg hx hy]
    exact tetraWeight_pos h
  have hsum : expNegInvGlue x / (expNegInvGlue x + expNegInvGlue y) + expNegInvGlue y /
      (expNegInvGlue x + expNegInvGlue y) = 1 := by
    field_simp
  have hn := norm_sq_combo ha hb hab (expNegInvGlue x / (expNegInvGlue x + expNegInvGlue y))
      (expNegInvGlue y / (expNegInvGlue x + expNegInvGlue y))
  have hn0 := norm_nonneg
      ((expNegInvGlue x / (expNegInvGlue x + expNegInvGlue y)) • a +
      (expNegInvGlue y / (expNegInvGlue x + expNegInvGlue y)) • b)
  rcases hx.eq_or_lt with rfl | hx'
  · have hy1 : y = 1 := by nlinarith
    subst hy1
    rw [expNegInvGlue.zero, zero_div, zero_add, div_self (expNegInvGlue.pos_of_pos one_pos).ne']
      at hn ⊢
    have h1 : ‖(0 : ℝ) • a + (1 : ℝ) • b‖ = 1 := by
      rw [zero_smul, zero_add, one_smul, hb]
    rw [h1, ballProfile_of_one_le le_rfl, tetraRadius_eq_one (by simp)]
  rcases hy.eq_or_lt with rfl | hy'
  · have hx1 : x = 1 := by nlinarith
    subst hx1
    rw [expNegInvGlue.zero, zero_div, add_zero, div_self (expNegInvGlue.pos_of_pos one_pos).ne']
      at hn ⊢
    have h1 : ‖(1 : ℝ) • a + (0 : ℝ) • b‖ = 1 := by
      rw [zero_smul, add_zero, one_smul, ha]
    rw [h1, ballProfile_of_one_le le_rfl, tetraRadius_eq_one (by simp)]
  have hgx := expNegInvGlue.pos_of_pos hx'
  have hgy := expNegInvGlue.pos_of_pos hy'
  have hprod : 0 < expNegInvGlue x / (expNegInvGlue x + expNegInvGlue y) *
      (expNegInvGlue y / (expNegInvGlue x + expNegInvGlue y)) := by positivity
  have hn' : ‖(expNegInvGlue x / (expNegInvGlue x + expNegInvGlue y)) • a +
      (expNegInvGlue y / (expNegInvGlue x + expNegInvGlue y)) • b‖ ^ 2 =
      1 - 8 / 3 * (expNegInvGlue x / (expNegInvGlue x + expNegInvGlue y) *
        (expNegInvGlue y / (expNegInvGlue x + expNegInvGlue y))) := by
    rw [hn]
    have hβ : expNegInvGlue y / (expNegInvGlue x + expNegInvGlue y) = 1 - expNegInvGlue x /
        (expNegInvGlue x + expNegInvGlue y) := by linarith
    rw [hβ]
    ring
  have hlt : ‖(expNegInvGlue x / (expNegInvGlue x + expNegInvGlue y)) • a +
      (expNegInvGlue y / (expNegInvGlue x + expNegInvGlue y)) • b‖ < 1 := by
    by_contra hge
    have := not_lt.1 hge
    nlinarith
  rw [ballProfile_of_lt_one hn0 hlt, hn']
  have e1 : 1 -
      (1 - 8 / 3 *
      (expNegInvGlue x / (expNegInvGlue x + expNegInvGlue y) *
      (expNegInvGlue y / (expNegInvGlue x + expNegInvGlue y)))) =
      8 / 3 * (expNegInvGlue x * expNegInvGlue y / (expNegInvGlue x + expNegInvGlue y) ^ 2) := by
    field_simp
    ring
  rw [e1, Real.log_mul (by norm_num) (by positivity),
    Real.log_div (mul_pos hgx hgy).ne' (pow_pos hG 2).ne', Real.log_mul hgx.ne' hgy.ne',
    Real.log_pow, log_expNegInvGlue hx', log_expNegInvGlue hy', tetraRadius,
    tetraDenom_of_nonneg hx hy h]
  have hD : 0 < x + y + x * y *
      (1 - Real.log (8 / 3) + 2 * Real.log (expNegInvGlue x + expNegInvGlue y)) := by
    rw [← tetraDenom_of_nonneg hx hy h]
    exact tetraDenom_pos h
  have key : 1 -
      (Real.log (8 / 3) +
      (-x⁻¹ + -y⁻¹ - ((2 : ℕ) : ℝ) * Real.log (expNegInvGlue x + expNegInvGlue y))) =
      (x + y + x * y * (1 - Real.log (8 / 3) + 2 * Real.log (expNegInvGlue x + expNegInvGlue y))) /
        (x * y) := by
    field_simp
    push_cast
    ring
  rw [key, inv_div]

/-- The point of the arc inside the ball with the parameter `(x, y)` is the image under
`Knot.ballSqueeze` of a point of the segment. -/
theorem tetraRadius_smul_tetraDir_eq_ballSqueeze {a b : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hab : inner ℝ a b = -(1 / 3 : ℝ)) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ 2 + y ^ 2 = 1) :
    tetraRadius x y • tetraDir a b (expNegInvGlue x) (expNegInvGlue y) =
      ballSqueeze ((expNegInvGlue x / (expNegInvGlue x + expNegInvGlue y)) • a +
        (expNegInvGlue y / (expNegInvGlue x + expNegInvGlue y)) • b) := by
  have hG : 0 < expNegInvGlue x + expNegInvGlue y := by
    rw [← tetraWeight_of_nonneg hx hy]
    exact tetraWeight_pos h
  rw [tetraDir_eq_smul ha hb hab hG, tetraRadius_eq_ballProfile ha hb hab hx hy h, smul_smul,
    ballSqueeze_apply]

/-- **The arc inside the ball from `a` to `b` is the image of the straight segment** under the
homeomorphism `Knot.ballSqueeze`. -/
theorem tetraInLeg_eq_image_segment {a b : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : inner ℝ a b = -(1 / 3 : ℝ)) : tetraInLeg a b = ballSqueeze '' segment ℝ a b := by
  ext q
  constructor
  · rintro ⟨x, y, hx, hy, h, rfl⟩
    have hG : 0 < expNegInvGlue x + expNegInvGlue y := by
      rw [← tetraWeight_of_nonneg hx hy]
      exact tetraWeight_pos h
    refine ⟨_, ⟨expNegInvGlue x / (expNegInvGlue x + expNegInvGlue y), expNegInvGlue y /
      (expNegInvGlue x + expNegInvGlue y),
      div_nonneg (expNegInvGlue.nonneg x) hG.le, div_nonneg (expNegInvGlue.nonneg y) hG.le, ?_,
        rfl⟩,
      (tetraRadius_smul_tetraDir_eq_ballSqueeze ha hb hab hx hy h).symm⟩
    field_simp
  · rintro ⟨p, ⟨s, t, hs, ht, hst, rfl⟩, rfl⟩
    have hcont : Continuous expNegInvGlue := expNegInvGlue.contDiff (n := 0) |>.continuous
    have hden : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), 0 < expNegInvGlue (Real.cos θ) +
        expNegInvGlue (Real.sin θ) := by
      intro θ hθ
      have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hsn : 0 ≤ Real.sin θ :=
          Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      rw [← tetraWeight_of_nonneg hc hsn]
      exact tetraWeight_pos (by rw [Real.cos_sq_add_sin_sq])
    have hf : ContinuousOn
        (fun θ : ℝ => expNegInvGlue (Real.sin θ) /
        (expNegInvGlue (Real.cos θ) + expNegInvGlue (Real.sin θ)))
        (Icc 0 (Real.pi / 2)) :=
      ContinuousOn.div (hcont.comp Real.continuous_sin).continuousOn
        ((hcont.comp Real.continuous_cos).add (hcont.comp Real.continuous_sin)).continuousOn
        fun θ hθ => (hden θ hθ).ne'
    have hmem : t ∈
        Icc ((fun θ : ℝ => expNegInvGlue (Real.sin θ) /
        (expNegInvGlue (Real.cos θ) + expNegInvGlue (Real.sin θ))) 0)
        ((fun θ : ℝ => expNegInvGlue (Real.sin θ) /
          (expNegInvGlue (Real.cos θ) + expNegInvGlue (Real.sin θ))) (Real.pi / 2)) := by
      simp only [Real.sin_zero, Real.cos_zero, Real.sin_pi_div_two, Real.cos_pi_div_two,
        expNegInvGlue.zero, zero_div, zero_add,
        div_self (expNegInvGlue.pos_of_pos one_pos).ne']
      exact ⟨ht, by linarith⟩
    obtain ⟨θ, hθ, hθt⟩ := intermediate_value_Icc (by positivity) hf hmem
    have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hsn : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hG := hden θ hθ
    refine ⟨Real.cos θ, Real.sin θ, hc, hsn, Real.cos_sq_add_sin_sq θ, ?_⟩
    rw [tetraRadius_smul_tetraDir_eq_ballSqueeze ha hb hab hc hsn (Real.cos_sq_add_sin_sq θ)]
    have hs' : expNegInvGlue (Real.cos θ) /
        (expNegInvGlue (Real.cos θ) + expNegInvGlue (Real.sin θ)) = s := by
      have : expNegInvGlue (Real.cos θ) /
          (expNegInvGlue (Real.cos θ) + expNegInvGlue (Real.sin θ)) +
          expNegInvGlue (Real.sin θ) / (expNegInvGlue (Real.cos θ) + expNegInvGlue (Real.sin θ)) =
            1 := by
        field_simp
      simp only at hθt
      linarith
    simp only at hθt
    rw [hs', hθt]

end Knot
