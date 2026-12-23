/-
The smoothings of a marked diagram in space.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Corners
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Smoothing
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.StrandChart

/-!
# The smoothings of a marked diagram in space

## Main definition

* `FurtherProofs.SingularCube.PlanarCube P p`: links in space whose projections are the diagram
  `P` and its smoothings, with charts at the crossings and at a marked point on the arc `p`.
-/

open Diagram KhovanovB SingularInstanton Set
open scoped Manifold

noncomputable section

namespace FurtherProofs.SingularCube

/-- The link of the diagram `P` and its smoothings in charts at the crossings, and a chart at a
marked point on the arc `p`.  The links without crossings project to disjoint circles. -/
structure PlanarCube (P : PD) (p : P.mirror.Edge) where
  /-- The numbers of components. -/
  size : (P.Crossing → ZMod 3) → ℕ
  /-- The links. -/
  link : ∀ v, Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (size v)
  /-- The charts at the crossings. -/
  chart : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  isChartSystem : IsChartSystem (link fun _ => 2) chart
  carrier_eq : ∀ v, (link v).carrier = smoothing (link fun _ => 2) chart v
  injOn_vertProj : ∀ v, (∀ i, v i ≠ 2) → InjOn vertProj (link v).carrier
  vertProj_deriv_ne_zero : ∀ v, (∀ i, v i ≠ 2) → ∀ j s, vertProj (deriv (link v j) s) ≠ 0
  /-- The darts, arcs and circles of the diagram. -/
  corners : Corners P link chart
  point_notMem : ∀ e i, corners.point e ∉ range (chart i)
  /-- The chart at the marked point. -/
  strand : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  isStrandChart : IsStrandChart (link fun _ => 2) strand
  disjoint_range : ∀ i, Disjoint (range strand) (range (chart i))
  point_notMem_strand : ∀ e, corners.point e ∉ range strand
  strand_mem : ∀ v : P.Crossing → Fin 2, strand 0 ∈
    range (link (vertexIndex v) (corners.component v (P.mirror.circleOf (mirrorState v) p)))

end FurtherProofs.SingularCube
