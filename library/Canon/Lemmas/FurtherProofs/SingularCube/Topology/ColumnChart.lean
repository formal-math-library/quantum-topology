/-
Charts of space over open sets of the plane.
-/
import Canon.Skein.Module

/-!
# Charts of space over open sets of the plane

A chart of space may carry the lines parallel to the first axis upwards onto vertical lines.  Then
its range consists of all points over an open set of the plane.

## Main definition

* `FurtherProofs.SingularCube.IsColumnChart`: such a chart.
-/

noncomputable section

namespace FurtherProofs.SingularCube

/-- The map `φ` is a chart of space that carries the lines parallel to the first axis upwards onto
vertical lines. -/
structure IsColumnChart (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  isOrientedBall : Skein.IsOrientedBall (Manifold.Orientation.euclidean 3) φ
  injective : Function.Injective φ
  exists_shift : ∃ a > (0 : ℝ), ∀ q (h : ℝ), φ (q + h • EuclideanSpace.single 0 1) =
    φ q + (a * h) • EuclideanSpace.single 2 1

end FurtherProofs.SingularCube
