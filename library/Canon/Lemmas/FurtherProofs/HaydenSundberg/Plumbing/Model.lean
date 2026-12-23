/-
Two plumbed bands in space, and the discs pushed into space-time that they bound.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A model of the knot of Hayden and Sundberg and of its two discs

A point of `ℂ × ℝ` is a place of the plane and a height, and a point of `ℂ × ℝ × ℝ` has a time in
addition.  Two rectangles of space contain the vertical axis above the origin: the second one is
flat, of height `2` and half length `4`, and the first one, of height `3` and half length `2`, makes
a full turn about the axis.  A band runs across the boundary of each of them, and the two bands
share a square at the height `0`.  Their union is a surface with one boundary curve, the knot of
the model.  The sheet consists of this surface at the time `1` and of the knot at the times before.
Pushed to later times the two rectangles become two discs, which have their boundaries on the
sheet: compressed along the one or the other the sheet becomes the one or the other of the two
discs of Hayden and Sundberg.

The depths of the rectangles are chosen so that the discs meet in three points, one of them on the
sheet, so that between the other two they look like a line and a parabola, and so that near the
point on the sheet their difference is the height.

## Main definitions

* `turn`, `firstCoord`: the turn of the first rectangle, and the place seen from it.
* `firstDepth`, `secondDepth`: how far the rectangles are pushed.
* `firstBand`, `secondBand`, `knot`, `sheet`: the bands, their boundary, and the sheet.
* `firstDisc`, `secondDisc`: the two discs.
-/

open Set
open scoped ContDiff

noncomputable section

namespace FurtherProofs.HaydenSundberg.Plumbing

/-- The direction of the first rectangle at the height `z`: it makes one full turn, clockwise,
between the heights `3 / 4` and `5 / 4`. -/
def turn (z : ℝ) : Circle := Circle.exp (-(2 * Real.pi * Real.smoothTransition (2 * z - 3 / 2)))

/-- The place of a point of space as it is seen from the first rectangle: the real part is the
coordinate along the rectangle, and the imaginary part the coordinate across it. -/
def firstCoord (p : ℂ × ℝ) : ℂ := (turn p.2)⁻¹ * p.1

/-- The time by which the first rectangle is pushed: positive inside it, `0` on its boundary and
negative outside. -/
def firstDepth (p : ℂ × ℝ) : ℝ := min (min (p.2 * (3 - p.2)) (3 / 4)) (2 - |(firstCoord p).re|)

/-- The time by which the second rectangle is pushed: positive inside it, `0` on its boundary and
negative outside. -/
def secondDepth (p : ℂ × ℝ) : ℝ := min (p.2 * (2 - p.2)) (4 - |p.1.im|)

/-- The band across the boundary of the first rectangle. -/
def firstBand : Set (ℂ × ℝ) := {p | firstDepth p = 0 ∧ |(firstCoord p).im| ≤ 1}

/-- The band across the boundary of the second rectangle. -/
def secondBand : Set (ℂ × ℝ) := {p | secondDepth p = 0 ∧ |p.1.re| ≤ 1}

/-- The boundary of the union of the two bands: the edges of each band, except for their parts
inside the other band at the height `0`. -/
def knot : Set (ℂ × ℝ) :=
  {p | firstDepth p = 0 ∧ |(firstCoord p).im| = 1 ∧ (p.2 = 0 → 1 ≤ |p.1.re|)} ∪
    {p | secondDepth p = 0 ∧ |p.1.re| = 1 ∧ (p.2 = 0 → 1 ≤ |p.1.im|)}

/-- The sheet: the knot at the times from `0` to `1`, and the two bands at the time `1`. -/
def sheet : Set (ℂ × ℝ × ℝ) :=
  {p | (p.1, p.2.1) ∈ knot ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ 1} ∪
    {p | (p.1, p.2.1) ∈ firstBand ∪ secondBand ∧ p.2.2 = 1}

/-- The first rectangle, pushed to later times. -/
def firstDisc : Set (ℂ × ℝ × ℝ) :=
  {p | (firstCoord (p.1, p.2.1)).im = 0 ∧ 0 ≤ firstDepth (p.1, p.2.1) ∧
    p.2.2 = 1 + firstDepth (p.1, p.2.1)}

/-- The second rectangle, pushed to later times. -/
def secondDisc : Set (ℂ × ℝ × ℝ) :=
  {p | p.1.re = 0 ∧ 0 ≤ secondDepth (p.1, p.2.1) ∧ p.2.2 = 1 + secondDepth (p.1, p.2.1)}

/-- The turn is continuous. -/
@[fun_prop]
theorem continuous_turn : Continuous turn := by
  unfold turn
  have := Real.smoothTransition.continuous
  fun_prop

/-- The turn is smooth. -/
theorem contDiff_turn : ContDiff ℝ ∞ fun z => (turn z : ℂ) := by
  simp only [turn, Circle.coe_exp]
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))).neg).mul contDiff_const).cexp

/-- There is no turn up to the height `3 / 4`. -/
theorem turn_of_le {z : ℝ} (h : z ≤ 3 / 4) : turn z = 1 := by
  rw [turn, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, neg_zero, Circle.exp_zero]

/-- The turn is complete from the height `5 / 4` on. -/
theorem turn_of_ge {z : ℝ} (h : 5 / 4 ≤ z) : turn z = 1 := by
  rw [turn, Real.smoothTransition.one_of_one_le (by linarith), mul_one, Circle.exp_neg,
    Circle.exp_two_pi, inv_one]

/-- The place seen from the first rectangle depends continuously on the point. -/
@[fun_prop]
theorem continuous_firstCoord : Continuous firstCoord := by
  unfold firstCoord
  fun_prop

/-- The first coordinate is the place away from the turn. -/
theorem firstCoord_of_le {p : ℂ × ℝ} (h : p.2 ≤ 3 / 4) : firstCoord p = p.1 := by
  simp [firstCoord, turn_of_le h]

/-- The first coordinate is the place away from the turn. -/
theorem firstCoord_of_ge {p : ℂ × ℝ} (h : 5 / 4 ≤ p.2) : firstCoord p = p.1 := by
  simp [firstCoord, turn_of_ge h]

/-- Seen from the first rectangle a place keeps its distance from the axis. -/
theorem norm_firstCoord (p : ℂ × ℝ) : ‖firstCoord p‖ = ‖p.1‖ := by
  simp [firstCoord, Circle.norm_coe]

/-- The depth of the first rectangle is continuous. -/
@[fun_prop]
theorem continuous_firstDepth : Continuous firstDepth := by
  unfold firstDepth
  fun_prop

/-- The depth of the second rectangle is continuous. -/
@[fun_prop]
theorem continuous_secondDepth : Continuous secondDepth := by
  unfold secondDepth
  fun_prop

end FurtherProofs.HaydenSundberg.Plumbing

end
