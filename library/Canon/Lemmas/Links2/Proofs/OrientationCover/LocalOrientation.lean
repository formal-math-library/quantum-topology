/-
The local orientations of the orientation covering.
-/
import Canon.Lemmas.Manifold.OrientationCover.Basic
import Canon.Published2.OrientationCover

/-!
# The orientation that a point of the orientation covering stands for

A point of the orientation covering is a point `x` of the manifold with an orientation of the
tangent space at `x`.  The proofs read this orientation as one of the model vector space, which is
the tangent space.

* `Published2.Links.OrientationCover.orient_eq_localOrientation`: it is the official local
  orientation.
-/

open Module Manifold

namespace Published2.Links.OrientationCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **Local orientations.** For every point of the orientation covering of a manifold the
orientation `Manifold.TwistedIBundle.Cover.orient` of the proofs is the official one. -/
theorem orient_eq_localOrientation (ξ : Published2.OrientationCover I M) :
    TwistedIBundle.Cover.orient (I := I) (S := M) ξ = ξ.localOrientation := rfl

end Published2.Links.OrientationCover
