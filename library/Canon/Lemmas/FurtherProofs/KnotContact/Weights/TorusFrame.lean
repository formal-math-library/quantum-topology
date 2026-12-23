/-
Quaternion frames over the coordinates of a conormal torus.
-/
import Canon.Lemmas.KnotContact.CappingFilling

/-!
# Frames over the coordinates of a conormal torus

A point `(s, θ)` of the universal cover of the unit conormal torus of a knot gives two orthogonal
unit vectors, the covector and the tangent of the knot.  They lift to the unit quaternions, which
cover the frames of `ℝ³` twice.  For a Seifert normal field the lift changes its sign along both
periods; this is the parity by which the classes of the boundary of a disc and the winding of
the tangent make a whole number of fibre spheres.

## Main definitions

* `KnotContact.IsTorusFrame K N R`: `R` is such a lift.
-/

noncomputable section

namespace KnotContact

open scoped Quaternion
open Quaternion

/-- The unit quaternions `R (s, θ)` carry the frame `(i, j)` to the covector with the coordinates
`(s, θ)` and the tangent of the knot at `s`, and change their sign along both periods. -/
structure IsTorusFrame (K : SpaceKnot) (N : ℝ → Space)
    (R : ℝ × ℝ → Metric.sphere (0 : ℍ[ℝ]) 1) : Prop where
  /-- The frame is continuous. -/
  continuous : Continuous R
  /-- It gives the covector and the tangent. -/
  adPair_eq : ∀ a : ℝ × ℝ,
    adPair (R a) = (imQuat (torusPoint K N a.1 a.2).2, imQuat (unitTangent K a.1))
  /-- Once along the knot it changes its sign. -/
  add_left : ∀ a : ℝ × ℝ, R (a.1 + 2 * Real.pi, a.2) = -R a
  /-- Once about the knot it changes its sign. -/
  add_right : ∀ a : ℝ × ℝ, R (a.1, a.2 + 2 * Real.pi) = -R a

end KnotContact
