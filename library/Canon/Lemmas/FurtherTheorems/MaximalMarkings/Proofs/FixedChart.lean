/-
Round cuts of a piece may all be drawn in one chart.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.EdgeEnds
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.GapMap
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Rigid
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.RoundMap
import Canon.Surface.GraphMarking.Witnesses.Pieces

/-!
# Round cuts in a fixed chart

A marking may have one cut more than another one, a round circle in a chart of a piece.  How many
holes lie to the left of the circle and how many inside determines this cut up to isotopy, and each
such cut is a round circle in every given chart of the piece.

## Main results

* `FurtherTheorems.MaximalMarkings.IsDrawnCut.isSame`: round circles in the same position.
* `FurtherTheorems.MaximalMarkings.IsDrawnCut.exists_isSame`: a round cut in another chart.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M N N' : Marking X} {R R' b b' r r' : ℝ} {a a' : Finset ℂ} {φ φ' : ℂ → S}

/-- **Round cuts in the same position** are the same up to isotopy. -/
theorem IsDrawnCut.isSame (h : IsDrawnCut R a φ b r N M) (h' : IsDrawnCut R a φ b' r' N' M)
    (hl : (leftHoles a b r).card = (leftHoles a b' r').card)
    (hi : (innerHoles a b r).card = (innerHoles a b' r').card) : IsSame N N' := by
  have hR := h.isLowerChart.isRowDisc
  obtain ⟨A, hAM, hA⟩ := h.isLowerChart.exists_isRoot
  obtain ⟨ρ, hρ, hρ0, hρs, hρp⟩ := exists_isRowMap hR hR h.isRoundCut h'.isRoundCut rfl hl hi
  exact (hρ.isDrawnCut hR h'.isRoundCut hρs hρp h).isSame_of_isRoot h' (hρ.image_openHoledDisc φ)
    hAM (hρ.isRoot hR hρ0 hA) hA

/-- **Round cuts in another chart.**  A round cut in one chart of a piece is one in each other chart
up to isotopy. -/
theorem IsDrawnCut.exists_isSame (h : IsDrawnCut R a φ b r N M) (h' : IsLowerChart M R' a' φ')
    (hU : φ '' openHoledDisc R a = φ' '' openHoledDisc R' a') :
    ∃ b' r' N', IsDrawnCut R' a' φ' b' r' N' M ∧ IsSame N N' := by
  have hR' := h'.isRowDisc
  obtain ⟨B, p, hB, he⟩ := h'.exists_isLowerStar
  have hv : -R' * Complex.I ∈ vertices R' a' := mem_insert _ _
  have hA := he.superset (mem_image_of_mem _ hv)
  obtain ⟨R₁, a₁, φ₁, b₁, r₁, h₁, hU₁, hA₁⟩ := h.exists_isRoot (hU ▸ hA)
  have hR₁ := h₁.isLowerChart.isRowDisc
  have hcard : a₁.card = a'.card := by
    have hT := Marking.isOfType_image (by linarith [hR₁.half_lt]) (fun z hz => (hR₁.mem z hz).2)
      hR₁.pairwise h₁.isLowerChart.isPieceChart
    have hT' := Marking.isOfType_image (by linarith [hR'.half_lt]) (fun z hz => (hR'.mem z hz).2)
      hR'.pairwise h'.isPieceChart
    rw [hU₁, hU] at hT
    have := (hT.type_unique hT').2.2
    omega
  have hle : (leftHoles a₁ b₁ r₁).card + (innerHoles a₁ b₁ r₁).card ≤ a'.card := by
    rw [← hcard, leftHoles, innerHoles, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.2 fun _ _ h => not_lt.2 h.2.le)]
    exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))).trans Finset.card_image_le
  obtain ⟨b', r', hb', hl, hi⟩ := hR'.exists_isRoundCut hle
  obtain ⟨ρ, hρ, hρ0, hρs, hρp⟩ := exists_isRowMap hR₁ hR' h₁.isRoundCut hb' hcard hl.symm hi.symm
  obtain ⟨N', hN'⟩ := h'.exists_isDrawnCut hb'
  exact ⟨b', r', N', hN', (hρ.isDrawnCut hR' hb' hρs hρp h₁).isSame_of_isRoot hN'
    ((hρ.image_openHoledDisc φ₁).trans (hU₁.trans hU)) hA.1 (hρ.isRoot hR' hρ0 hA₁)
    ⟨_, hB.subset_lowerHalf hR' hv, (hB.isArc _ hv).isPreconnected, (hB.isArc _ hv).right_mem, rfl⟩⟩

end FurtherTheorems.MaximalMarkings
