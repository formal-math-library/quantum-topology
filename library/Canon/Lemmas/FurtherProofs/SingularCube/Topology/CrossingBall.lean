/-
Balls of space in which a link is the picture of a crossing.
-/
import Canon.Diagram.ResolutionCube
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Picture

/-!
# Balls of space in which a link is the picture of a crossing

## Main definition

* `FurtherProofs.SingularCube.IsCrossingBall`: such a ball.
-/

open Diagram
open scoped Manifold

noncomputable section

namespace FurtherProofs.SingularCube

/-- In the ball of the map `φ`, which carries the lines parallel to the first axis upwards into
vertical lines, the link `L` is the picture of a crossing, and over the shadow of the inscribed cube
it has no other points. -/
structure IsCrossingBall {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  isOrientedBall : Skein.IsOrientedBall (Manifold.Orientation.euclidean 3) φ
  isVerticalChart : IsVerticalChart φ
  mem_iff : ∀ q, ‖q‖ ≤ 1 → (φ q ∈ L.carrier ↔ q ∈ longArcs)
  exists_eq : ∀ x ∈ L.carrier, vertProj x ∈ vertProj '' (φ '' tetraCube) → ∃ q, ‖q‖ ≤ 1 ∧ φ q = x

end FurtherProofs.SingularCube
