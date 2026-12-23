/-
Walls in four-orbifolds with a bundle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Line

/-!
# Walls in four-orbifolds

A closed three-orbifold in a four-orbifold with a bundle is a wall if for another metric a
neighbourhood of it is a piece of a cylinder.

## Main definitions

* `FurtherProofs.Orbifold.Wall F N r`: walls with a neighbourhood of the length `2 r + 8`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}

/-- **A wall**: a closed three-orbifold `N` in a four-orbifold with the bundle `F`.  For the metric
`metric` a neighbourhood of it is a piece of the cylinder over `N` of the length `2 r + 8`.  Off a
compact set this is the given metric. -/
structure Wall (F : QuaternionBundle T) (N : SliceDatum J) (r : ℝ) where
  /-- The metric near the wall. -/
  metric : T.Stretch
  /-- The metric is the given one off this set. -/
  core : Set M
  isCompact_core : IsCompact core
  metric_eq_one {x : M} : x ∉ core → metric.toFun x = 1
  isStraight (x : M) : IsStraight (metric.toFun x)
  /-- The cylinder. -/
  map : OpenPartialHomeomorph (ℝ × N.Slice) M
  source_eq : map.source = Ioo (-(r + 4)) (r + 4) ×ˢ univ
  isIdentification : N.bundle.cylinder.toMetricBundle.IsIdentification
    (F.stretch metric).toMetricBundle map
  /-- The cylinder may become longer or shorter. -/
  isStraight_mul {c : ℝ} {x : M} : 0 < c → x ∈ map.target →
    IsStraight ((1 + (c - 1) • Matrix.single 0 0 1) * metric.toFun x)
  /-- The place on the cylinder; the other points lie on its one side or on the other. -/
  place : M → ℝ
  continuous_place : Continuous place
  place_map {p : ℝ × N.Slice} : p ∈ map.source → place (map p) = p.1
  mem_target_iff {x : M} : x ∈ map.target ↔ |place x| < r + 4
  target_subset : map.target ⊆ core

end FurtherProofs.Orbifold
