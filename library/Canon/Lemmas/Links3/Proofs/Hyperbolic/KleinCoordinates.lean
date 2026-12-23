import Canon.Lemmas.Links3.Proofs.Hyperbolic.StraightSimplices
import Canon.Manifold3.GromovNorm.Proofs.DegreeBound.StraightChart
import Canon.Published3.Hyperbolic.ProjectiveModel

/-!
# The projective coordinates of hyperbolic 3-space

The proofs give the points of the upper half-space the coordinates of the projective model, the
ratios of the coordinates of the points of the hyperboloid. Officially the projective model is a
homeomorphism from the hyperboloid to the unit ball.

## Main result

* `Published3.Links.KleinCoordinates.projectiveModel_toSheet`
-/

open Manifold3.GromovThurston Published3.Links.StraightSimplices

namespace Published3.Links.KleinCoordinates

/-- **The projective model.** The coordinates of a point of the upper half-space are those of the
point of the unit ball that the official homeomorphism assigns to it. -/
theorem projectiveModel_toSheet (p : Hyperbolic.UpperHalfSpace) :
    (Published3.Hyperbolic.projectiveModel 3 (toSheet p) : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 (kleinMap p) :=
  PiLp.ext fun _ => (div_eq_inv_mul _ _).symm

end Published3.Links.KleinCoordinates
