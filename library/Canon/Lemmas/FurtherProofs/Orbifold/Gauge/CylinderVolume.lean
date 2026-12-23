/-
The volume of the cylinder over a Riemannian orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Volume

/-!
# The volume of the cylinder over an orbifold

The volume of the cylinder over a Riemannian orbifold is the product of the length on the line and
the volume of the slice.
-/

open scoped Manifold
open Set MeasureTheory

namespace FurtherProofs.Orbifold.MetricFrame

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {n : ℕ}

/-- **The volume of the cylinder** is the product of the length and the volume of the slice. -/
theorem volume_cylinder (T : MetricFrame I X n) :
    T.cylinder.volume = (MeasureTheory.volume : Measure ℝ).prod T.volume := by
  have h1 : T.cylinder.volume = ((T.cover.cylinder.volume).restrict (univ ×ˢ range lift)).map
      (Prod.map id proj) := by
    rw [← range_id (α := ℝ), ← range_prodMap]
    rfl
  rw [h1, T.cover.volume_cylinder, ← Measure.prod_restrict, Measure.restrict_univ,
    ← Measure.map_prod_map _ _ measurable_id continuous_proj.measurable, Measure.map_id]
  rfl

end FurtherProofs.Orbifold.MetricFrame
