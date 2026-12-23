/-
The strands of a cube of resolutions and the circles of the diagram.
-/
import Canon.Lemmas.InstantonFloer.CubeExample.Surface
import Canon.Lemmas.FurtherProofs.SingularCube.Edges

/-!
# The strands of a cube of resolutions

A cube of resolutions of a diagram consists of links that differ in one ball for each crossing.
The four ends of the strands in a ball are the four darts of the crossing, and at a vertex where no
crossing is left the components of the link are the circles of the corresponding state.

## Main definitions

* `FurtherProofs.SingularCube.IsStandard`: in the balls the links are given by formulas.
* `FurtherProofs.SingularCube.cornerVertex`: the four ends in a ball in their order.
* `FurtherProofs.SingularCube.Corners`: the darts, arcs and circles of the diagram in the links.
-/

open Diagram KhovanovB SingularInstanton Metric
open scoped Manifold

noncomputable section

namespace FurtherProofs.SingularCube

/-- In the balls the links are the smooth pairs of arcs of `InstantonFloer.CubeExample`. -/
def IsStandard {N : ℕ} {n : (Fin N → ZMod 3) → ℕ}
    (link : ∀ v, Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n v))
    (chart : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ v i, (link v).carrier ∩ chart i '' closedBall 0 1 =
    chart i '' (Knot.saddleTurn (v i) '' InstantonFloer.CubeExample.innerArcs)

/-- The ends of the two strands in the ball of a crossing, counterclockwise when they are seen from
above, where `0` and `2` are the ends of the upper strand. -/
def cornerVertex (k : ZMod 4) : EuclideanSpace ℝ (Fin 3) := Knot.tetraVertex (![0, 3, 1, 2] k)

/-- The darts, arcs and circles of the diagram `P` in the links of a cube of resolutions. -/
structure Corners (P : PD) {n : (Fin P.numCrossings → ZMod 3) → ℕ}
    (link : ∀ v, Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n v))
    (chart : Fin P.numCrossings → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) where
  /-- The dart of a crossing at the end `0` of the upper strand. -/
  turn : Fin P.numCrossings → ZMod 4
  /-- A point on each arc of the diagram, away from the balls. -/
  point : P.mirror.Edge → EuclideanSpace ℝ (Fin 3)
  point_notMem : ∀ e i, point e ∉ chart i '' closedBall 0 1
  /-- The component of the link at a vertex that is a given circle. -/
  component : ∀ v : Fin P.numCrossings → Fin 2,
    P.mirror.Circle (mirrorState v) ≃ Fin (n (vertexIndex v))
  corner_mem : ∀ v (d : P.mirror.Dart), chart d.1 (cornerVertex (d.2 - turn d.1)) ∈
    Set.range (link (vertexIndex v) (component v (circleAt v d)))
  point_mem : ∀ v e, point e ∈
    Set.range (link (vertexIndex v) (component v (P.mirror.circleOf (mirrorState v) e)))

end FurtherProofs.SingularCube
