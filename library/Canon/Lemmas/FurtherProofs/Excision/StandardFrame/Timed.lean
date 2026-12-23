/-
Charts of time and space with the product metric and the structure of a unit vector field.
-/
import Canon.Lemmas.FurtherProofs.Excision.StandardFrame.Data

/-!
# Charts of time and space

A chart of a 3-manifold with a metric and a vector field gives a chart of the line times the
manifold, with the product metric and the almost complex structure that sends time to the field.
Isometries of space that keep orientation and fields give changes of these charts.

## Main definitions

* `FarTopology.Excision.SpaceChart`: charts of space with a metric and a field.
* `FarTopology.Excision.SpaceChart.timed`: the chart of time and space.

## Main results

* `FarTopology.Excision.SpaceChart.meets_timed`: changes of these charts.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb InstantonWeb.CylinderModel GaugeAnalysis
open GaugeAnalysis.ExcisionCylinderDatum (structureOf blockOne_mul_structureOf jacobian_mulVec)
open GaugeAnalysis.WebProductCylinder (jacobian_joinTime joinTime_spaceProj spaceProj_joinTime)

noncomputable section

namespace FarTopology.Excision

/-- A chart of space with the matrix of a metric and a vector field. -/
structure SpaceChart (M : Type) where
  /-- The chart. -/
  chart : Coord 3 → M
  /-- The metric. -/
  gram : Coord 3 → Matrix (Fin 3) (Fin 3) ℝ
  /-- The field. -/
  field : Coord 3 → Coord 3

namespace SpaceChart

variable {M M' W : Type} {c : SpaceChart M} {d : SpaceChart M'} {φ : Coord 3 → Coord 3}

/-- The chart of time and space, with the product metric and the structure that sends time to the
field. -/
def timed (c : SpaceChart M) (E : ℝ × M → W) : FramedChart 4 W where
  chart z := E (z 0, c.chart (spaceProj z))
  gram z := blockOne (c.gram (spaceProj z))
  field z := structureOf (c.gram (spaceProj z)) fun k => c.field (spaceProj z) k

/-- At the point `r` the map `φ` is an isometry that keeps orientation and carries the field of `c`
to that of `d`. -/
structure IsIsometry (c : SpaceChart M) (d : SpaceChart M') (φ : Coord 3 → Coord 3)
    (r : Coord 3) : Prop where
  contDiffAt : ContDiffAt ℝ ∞ φ r
  gram_eq : (jacobian φ r)ᵀ * d.gram (φ r) * jacobian φ r = c.gram r
  field_eq : fderiv ℝ φ r (c.field r) = d.field (φ r)
  det_pos : 0 < (jacobian φ r).det
  posDef : (d.gram (φ r)).PosDef

theorem meets_timed {E : ℝ × M → W} {E' : ℝ × M' → W} {z z' : Coord 4} (h0 : z' 0 = z 0)
    (hz : φ (spaceProj z) = spaceProj z') (h : ∀ᶠ r in 𝓝 (spaceProj z), c.IsIsometry d φ r)
    (he : ∀ᶠ r in 𝓝 z, E' (r 0, d.chart (φ (spaceProj r))) = E (r 0, c.chart (spaceProj r))) :
    (c.timed E).Meets (d.timed E') z z' := by
  refine ⟨fun r => joinTime (r 0) (φ (spaceProj r)), ?_, ?_⟩
  · show joinTime (z 0) (φ (spaceProj z)) = z'
    rw [hz, ← h0, joinTime_spaceProj]
  filter_upwards [spaceProj.continuous.continuousAt.eventually h, he] with r hr hr'
  have hj := jacobian_joinTime (hr.contDiffAt.differentiableAt (by simp))
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact contDiff_joinTime.contDiffAt.comp r
      ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 4 => ℝ)).contDiffAt.prodMk
        (hr.contDiffAt.comp r spaceProj.contDiff.contDiffAt))
  · simpa [timed] using hr'
  · simp only [timed, spaceProj_joinTime, hj]
    rw [blockOne_mul_structureOf hr.posDef hr.det_pos hr.gram_eq, jacobian_mulVec, hr.field_eq]
  · simp only [timed, spaceProj_joinTime, hj]
    rw [blockOne_transpose, blockOne_mul, blockOne_mul, hr.gram_eq]

end SpaceChart

end FarTopology.Excision
