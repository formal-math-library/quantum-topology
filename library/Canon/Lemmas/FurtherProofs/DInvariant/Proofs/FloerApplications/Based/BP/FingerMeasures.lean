import Canon.Lemmas.FloerApplications.Based.BP.CrossingMeasure
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound

/-!
# FingerMeasures on based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.BP.FingerMeasures`
that concern the diagram, for a `FarFloer.Based.BasedDiagram`, whose circles need not be
`genus + k - 1` in number.
-/

open Set Metric Filter Topology Manifold3 HeegaardFloer

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Based.BP

open _root_.FarFloer.Based _root_.FarFloer.Based.BP

open FloerAnalysis FloerAnalysis.BP

variable (D : BasedDiagram)

/-- A function that vanishes near a crossing has point measure zero there. -/
theorem pointMeasureAt_eq_zero {f : D.Surface → ℤ}
    (hf : ∀ x ∉ circleSet D.lower ∪ circleSet D.upper, ∀ᶠ y in 𝓝 x, f y = f x) {p : D.Surface}
    (hp : p ∈ circleSet D.lower ∩ circleSet D.upper) (h0 : ∀ᶠ y in 𝓝 p, f y = 0) :
    pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) f p = 0 := by
  obtain ⟨e, ht, hps, he0, hsub, hax⟩ := FarFloer.Based.BP.exists_crossing_chart D hp h0
  rw [pointMeasureAt_eq_of_chart (a := range ∘ D.lower) (b := range ∘ D.upper)
      (FarFloer.Based.BP.eq_on_regions hf)
    (CornerChart.isCrossingChart_onUniv ht hps he0 hax)]
  have hval : ∀ i, f (quadrantPoint (CornerChart.onUniv e) i) = 0 := fun i =>
    hsub (e.map_target (ht ▸ sector_subset_ball i (CornerChart.middle_mem_sector i)))
  simp only [hval, Int.cast_zero, Finset.sum_const_zero, zero_div]

end FurtherProofs.DInvariant.FarFloer.Based.BP
