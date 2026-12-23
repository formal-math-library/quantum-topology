/-
Small parts of a manifold with the volume in the coordinates of a map.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Volume
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Boxes

A smooth map from a normed space to a Riemannian manifold of the same dimension is a diffeomorphism
near each point at which its differential is injective, and there the volume has a smooth positive
density.  Such a part of the source is a box.

## Main definition

* `FurtherProofs.InstantonKnot.Box T q`: such a part.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] {n : ℕ}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasureSpace P]

/-- A part of the source of the map `q` on which it is a diffeomorphism, with the density of the
volume. -/
structure Box (T : MetricFrame I N n) (q : P → N) where
  /-- The diffeomorphism. -/
  map : PartialDiffeomorph 𝓘(ℝ, P) I P N ∞
  eqOn : EqOn map q map.source
  /-- The density of the volume. -/
  density : P → ℝ
  contDiffOn_density : ContDiffOn ℝ ∞ density map.source
  density_pos (p : P) : p ∈ map.source → 0 < density p
  map_withDensity : Measure.map map ((volume.restrict map.source).withDensity fun p =>
    ENNReal.ofReal (density p)) = T.volume.restrict map.target

end FurtherProofs.InstantonKnot
