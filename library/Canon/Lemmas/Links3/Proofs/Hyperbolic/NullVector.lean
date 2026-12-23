import Canon.Lemmas.Hyperbolic.Reflection.LinearCoordinates
import Canon.Published3.Hyperbolic.LightCone

/-!
# Null vectors and points at infinity

The proofs on reflection groups use the null vector of a point of the Riemann sphere and the point
of a null vector, in the coordinates `v` of `ℝ⁴`. They are the official ones, whose null vectors
carry the proof that they lie in the open positive light cone.

## Main results

* `Published3.Links.NullVector.coe_idealVector`: the null vector of a point at infinity.
* `Published3.Links.NullVector.idealPoint_eq_nullPoint`: the point at infinity of a null vector.
-/

namespace Published3.Links.NullVector

open Hyperbolic HyperboloidModel

/-- The null vectors of a point at infinity are equal. -/
theorem coe_idealVector (w : OnePoint ℂ) : (idealVector w : Fin 4 → ℝ) = nullLift w := by
  induction w using OnePoint.rec with
  | infty => rfl
  | coe z =>
    rw [nullLift_coe, add_comm 1]
    rfl

/-- The points at infinity of a null vector are equal. -/
theorem idealPoint_eq_nullPoint (v : lightCone 3) : idealPoint v = nullPoint v := by
  unfold idealPoint nullPoint
  congr

end Published3.Links.NullVector
