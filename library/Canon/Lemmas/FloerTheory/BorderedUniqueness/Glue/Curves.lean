/-
Diagrams of other curves in the whole chart at the puncture of a bordered diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedMoves.Curves

/-!
# Curves off the chart

α-curves that are the rays in the whole chart at the puncture of a diagram and β-circles off the
chart form, when they cross, a diagram with the same surface and the same chart.  Curves of a
smaller radius are such curves when they meet the chart as those of the diagram do.

## Main definitions

* `FloerTheory.BorderedUniqueness.Glue.curvesDiagram`: the diagram.
* `FloerTheory.BorderedUniqueness.Glue.alphaWiden`, `betaWiden`: curves of the whole chart from
  curves of a smaller radius.
-/

open scoped Manifold ContDiff Topology
open Set Metric BorderedFloer
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves endDisc endDisc_subset_source)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Glue

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The disc of radius one is the chart. -/
theorem endDisc_one (H : AnalyticBorderedDiagram Z) : endDisc H 1 = H.endChart.source := by
  rw [endDisc, ← H.endChart_spec.2.2.1, H.endChart.symm_image_target_eq_source]

/-- The diagram with the same surface and chart and the curves `A` and `B`. -/
def curvesDiagram (A : AlphaCurves H 1) (B : BetaCurves H 1) (hx : A.Crosses B) :
    AnalyticBorderedDiagram Z :=
  { H with
    alpha := A.alpha
    arc := A.arc
    beta := B.beta
    circle_spec := ⟨fun j => ⟨(B.circle_spec.1 j).1, endDisc_one H ▸ (B.circle_spec.1 j).2⟩,
      fun i => ⟨(A.circle_spec.1 i).1, endDisc_one H ▸ (A.circle_spec.1 i).2⟩,
      B.circle_spec.2, A.circle_spec.2⟩
    arc_spec := A.arc_spec
    arc_rays := fun i z hz => by
      have h := A.arc_rays i z hz
      rwa [Complex.ofReal_one, one_mul] at h
    transverse := hx
    connected := ⟨A.connected, B.connected⟩ }

/-- β-circles of any radius that miss the chart are β-circles of the whole chart. -/
def betaWiden {r : ℝ} (B : BetaCurves H r)
    (h : ∀ j, Disjoint (range (B.beta j)) H.endChart.source) : BetaCurves H 1 where
  beta := B.beta
  circle_spec := ⟨fun j => ⟨(B.circle_spec.1 j).1, (h j).mono_right (endDisc_subset_source le_rfl)⟩,
    B.circle_spec.2⟩
  connected := B.connected

/-- α-curves of any radius that are in the chart those of the diagram are α-curves of the whole
chart. -/
def alphaWiden {r : ℝ} (A : AlphaCurves H r)
    (hA : ∀ i, Disjoint (range (A.alpha i)) H.endChart.source)
    (hc : ∀ i, range (A.arc i) ∩ H.endChart.source = range (H.arc i) ∩ H.endChart.source) :
    AlphaCurves H 1 where
  alpha := A.alpha
  arc := A.arc
  circle_spec := ⟨fun i => ⟨(A.circle_spec.1 i).1, (hA i).mono_right (endDisc_subset_source le_rfl)⟩,
    A.circle_spec.2⟩
  arc_spec := A.arc_spec
  arc_rays i z hz := by
    have hs : H.endChart.symm z ∈ H.endChart.source :=
      H.endChart.map_target (H.endChart_spec.2.2.1 ▸ hz)
    have h := Set.ext_iff.1 (hc i) (H.endChart.symm z)
    simp only [mem_inter_iff, hs, and_true] at h
    rw [Complex.ofReal_one, one_mul, h]
    exact H.arc_rays i z hz
  connected := A.connected

end FloerTheory.BorderedUniqueness.Glue

end
