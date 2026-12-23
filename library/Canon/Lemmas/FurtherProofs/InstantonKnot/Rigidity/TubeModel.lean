/-
Formulas for the tubes about the circles of latitude on the projective plane.
-/
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Formulas for the tubes about the circles of latitude

The points of a line in the projective plane with a fixed distance from a pole are a circle of
latitude `t`, where `t` between zero and one is the share of the area on one side of it.  A tube
about it has coordinates in which the Kähler form is constant.  The coordinates have a frame, which
is orthonormal along the circle; its coefficients in a frame of the metric of Fubini and Study are
the entries of a matrix.  If the place is moved towards the axis, the matrix becomes the identity,
and this makes the metric flat near the circle.

The standard connection has the Kähler form as its curvature.  A function on the slices of the tube
which is harmonic near the axis makes the connection flat there.  The self-dual curvature which this
costs has one component, and it is cancelled by a term that depends on the axis of the holonomy.

## Main definitions

* `FurtherProofs.InstantonKnot.latitudeScale`: the square of the scale of the coordinates.
* `FurtherProofs.InstantonKnot.latitudeMatrix`: the frame of the coordinates.
* `FurtherProofs.InstantonKnot.frozenMatrix`: the frame of the metric which is flat near the axis.
* `FurtherProofs.InstantonKnot.tubePotential`: the function which is harmonic near the axis.
* `FurtherProofs.InstantonKnot.tubeForm`: the change of the connection.
* `FurtherProofs.InstantonKnot.rotationAxis`: the axis of a rotation.
-/

open scoped Quaternion

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The square of the scale of the coordinates about the circle of latitude `t`. -/
def latitudeScale (t : ℝ) : ℝ := 4 * t * (1 - t)

/-- The coefficients of the frame of the coordinates about the circle of latitude `t`, at the place
`y` of the slice. -/
def latitudeMatrix (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 4) (Fin 4) ℝ :=
  let l := latitudeScale t
  let r := √(1 - l * (y 1 ^ 2 + y 2 ^ 2))
  let s := √((1 - 4 * (1 - t) * y 0) * (1 + 4 * t * y 0 - 4 * t * (y 1 ^ 2 + y 2 ^ 2))) / r
  let a := (t - l * y 0) / r ^ 2
  !![s, 0, -2 * r * a * y 2, 2 * r * a * y 1;
    0, 1 / s, 0, 0;
    0, -2 * a * y 1 / s, r + l * y 1 ^ 2 / r, l * y 1 * y 2 / r;
    0, -2 * a * y 2 / s, l * y 1 * y 2 / r, r + l * y 2 ^ 2 / r]

/-- The frame which is that of the coordinates up to the distance `2 * R` from the axis, and that of
the metric of Fubini and Study from the distance `4 * R` on. -/
def frozenMatrix (t R : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 4) (Fin 4) ℝ :=
  (latitudeMatrix t (Real.smoothTransition ((‖y‖ ^ 2 / (4 * R ^ 2) - 1) / 3) • y))⁻¹ *
    latitudeMatrix t y

/-- A function which is harmonic up to the distance `R / 2` from the axis, and zero from the
distance `R` on. -/
def tubePotential (R : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.smoothTransition (2 - 4 * (y 0 ^ 2 / R ^ 2)) *
    Real.smoothTransition (2 - 4 * ((y 1 ^ 2 + y 2 ^ 2) / R ^ 2)) *
      (y 0 ^ 2 / 2 - (y 1 ^ 2 + y 2 ^ 2) / 4)

/-- The difference of the flattened connection and the standard one, in the frame of the
coordinates. -/
def tubeForm (t R : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] :=
  let w (i : Fin 3) : ℝ := fderiv ℝ (tubePotential R) y (EuclideanSpace.single i 1)
  WithLp.toLp 2 fun i => (√(latitudeScale t) * ![w 0, 0, w 2, -w 1] i) • (⟨0, 1, 0, 0⟩ : ℍ[ℝ])

/-- The axis of the rotation that belongs to a unit quaternion, cut off near the trivial rotation:
a unit vector if the imaginary part has at least the length `r`. -/
def rotationAxis (r : ℝ) (h : ℍ[ℝ]) : ℍ[ℝ] :=
  (√(r ^ 2 + Real.smoothTransition (2 * (1 - h.re ^ 2) / r ^ 2 - 1) * (1 - h.re ^ 2 - r ^ 2)))⁻¹ •
    h.im

end FurtherProofs.InstantonKnot
