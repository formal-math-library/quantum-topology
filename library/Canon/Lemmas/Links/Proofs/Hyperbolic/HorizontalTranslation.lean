import Canon.Lemmas.Hyperbolic.Rigidity.Lines
import Canon.Published.Hyperbolic.HorizontalTranslation

/-!
# Horizontal translations of the upper half-space, in two forms

The translation of the upper half-space model of hyperbolic space by a vector parallel to the
boundary is written in the library twice. The two isometries are equal.

## Main results

* `Published.Links.Hyperbolic.horizTranslation_eq`: the two isometries agree.
-/

namespace Published.Links.Hyperbolic

/-- The isometry `Hyperbolic.HalfSpaceModel.horizTranslation` of the upper half-space is equal to
`Published.Hyperbolic.horizontalTranslation`, in every dimension and for every vector. -/
theorem horizTranslation_eq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    _root_.Hyperbolic.HalfSpaceModel.horizTranslation v =
      Published.Hyperbolic.horizontalTranslation v :=
  rfl

end Published.Links.Hyperbolic
