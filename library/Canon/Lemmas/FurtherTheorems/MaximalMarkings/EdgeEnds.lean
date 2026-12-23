/-
Any edge of a marking may be drawn from the outer circle of a chart.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.LowerStar
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.RowChart
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Turn

/-!
# The edge which starts at the outer circle

A chart of a piece of a marking from a disc with a row of holes draws one edge from each circle.
Any hole may be put outside, so another chart draws a given edge from the outer circle.

## Main result

* `FurtherTheorems.MaximalMarkings.IsDrawnCut.exists_isRoot`
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {M N : Marking X} {R b r : ℝ} {a : Finset ℂ} {φ : ℂ → S} {A : Set S}

/-- **Any edge may start at the outer circle.**  Another chart of the piece draws a given edge from
the outer circle, and a round cut remains one. -/
theorem IsDrawnCut.exists_isRoot (h : IsDrawnCut R a φ b r N M)
    (hA : A ∈ seamsIn M.edges (φ '' openHoledDisc R a)) :
    ∃ R' a' φ' b' r', IsDrawnCut R' a' φ' b' r' N M ∧
      φ' '' openHoledDisc R' a' = φ '' openHoledDisc R a ∧ IsRoot R' a' φ' A := by
  have hR := h.isLowerChart.isRowDisc
  obtain ⟨B, p, hB, he⟩ := h.isLowerChart.exists_isLowerStar
  obtain ⟨v, hv, rfl⟩ := he.subset hA
  have hs := hB.subset_lowerHalf hR hv
  have hc := (hB.isArc v hv).isPreconnected
  have hvB := (hB.isArc v hv).right_mem
  rcases hv with rfl | ⟨q, hq, rfl⟩
  · exact ⟨R, a, φ, b, r, h, rfl, _, hs, hc, hvB, rfl⟩
  obtain ⟨R', a', b', r', ρ, h', hb', hρ, hρ0, hρs, hρp, -⟩ :=
    exists_isRowMap_turn hR h.isRoundCut hq
  exact ⟨R', a', φ ∘ ρ, b', r', hρ.isDrawnCut h' hb' hρs hρp h, hρ.image_openHoledDisc φ,
    hρ.isRoot_image h' hs hc (hρ0 ▸ hvB)⟩

end FurtherTheorems.MaximalMarkings
