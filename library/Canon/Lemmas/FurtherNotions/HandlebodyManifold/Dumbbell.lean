/-
A standard 1-handle on the half-space of dimension four and a half tube that runs once through it.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.HalfSpace

/-!
# The standard 1-handle and its tube

The feet of the standard 1-handle are two half-balls round points of an axis in the boundary of the
half-space.  A half tube round the segment of the axis between them runs once through the handle:
its fibres are arcs of circles through the points `-1` and `1` of the axis, which the gluing of the
feet carries to each other.

## Main definitions

* `FurtherNotions.RelativeHandlebody.beside t y`: coordinates along the axis and beside it.
* `FurtherNotions.RelativeHandlebody.modelFoot`: the feet.
* `FurtherNotions.RelativeHandlebody.modelTube`: the half tube.
* `FurtherNotions.RelativeHandlebody.dumbbell r`: the half-balls of radius `r` in the feet with the
  segment between them.
-/

open Set

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The point of the half-space of dimension four with the coordinate `t` on the axis, the second
coordinate, and the other coordinates `y`. -/
def beside (t : ℝ) (y : EuclideanHalfSpace 3) : EuclideanHalfSpace 4 :=
  ⟨!₂[y.1 0, t, y.1 1, y.1 2], y.2⟩

/-- The two feet of the standard 1-handle: half-balls round two points of the axis. -/
def modelFoot (b : Bool) (v : EuclideanHalfSpace 4) : EuclideanHalfSpace 4 :=
  ⟨!₂[8 / 15 * v.1 0, (if b then 1 else -1) * (17 / 15 - 8 / 15 * v.1 1), 8 / 15 * v.1 2,
    8 / 15 * v.1 3], mul_nonneg (by norm_num) v.2⟩

/-- The standard half tube: for `s` in `[0, 1]` its core is the segment of the axis between the
feet. -/
def modelTube (s : ℝ) (w : EuclideanHalfSpace 3) : EuclideanHalfSpace 4 :=
  beside ((1 + ‖w.1‖ ^ 2) * ((16 ^ s / 4) ^ 2 - 1) /
      ((16 ^ s / 4 + 1) ^ 2 + ‖w.1‖ ^ 2 * (16 ^ s / 4 - 1) ^ 2))
    ⟨(4 * (16 ^ s / 4) / ((16 ^ s / 4 + 1) ^ 2 + ‖w.1‖ ^ 2 * (16 ^ s / 4 - 1) ^ 2)) • w.1,
      mul_nonneg (by positivity) w.2⟩

/-- The half-balls of radius `r` in the feet of the standard 1-handle and the segment of the axis
between them. -/
def dumbbell (r : ℝ) : Set (EuclideanHalfSpace 4) :=
  {x | (∃ b v, ‖v.1‖ ≤ r ∧ modelFoot b v = x) ∨ ∃ t ∈ Icc (-1 : ℝ) 1, beside t ⟨0, le_rfl⟩ = x}

end FurtherNotions.RelativeHandlebody

end
