/-
Orientation data of instanton homology exist.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.EndFraming
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.Geometry

/-!
# Orientation data exist

A closed three-manifold with an oriented frame has a vector field of length one for each metric.  So
the generators of its instanton homology can be oriented.

## Main result

* `FurtherProofs.InstantonKnot.nonempty_orientationData`: the orientations.
-/

open scoped Manifold ContDiff
open InstantonFloer.Admissible

namespace FurtherProofs.InstantonKnot

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {w : Set M}

/-- **Orientation data exist** if the manifold has an oriented frame. -/
theorem nonempty_orientationData (e : InstantonFloer.Closed.OrientedFrame o) (a : FloerData o w) :
    Nonempty (OrientationData a) :=
  let ⟨ξ⟩ := nonempty_unitField e a.metric
  let ⟨d, _⟩ := exists_orientationData a ξ
  ⟨d⟩

end FurtherProofs.InstantonKnot
