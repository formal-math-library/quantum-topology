/-
Round cuts drawn in the pieces of a marking.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.AddCut
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawnCut
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Moves

/-!
# Round cuts drawn in the pieces of a marking

Each round circle about a real point in the chart of a piece of a marking is a cut of another
marking, with edges in the lower half.

## Main results

* `FurtherTheorems.MaximalMarkings.IsLowerChart.exists_isDrawnCut_isDrawnBelow`: the marking, with its
  distinguished edges.
* `FurtherTheorems.MaximalMarkings.IsLowerChart.exists_isDrawnCut`
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M N : Marking X} {R b r : ℝ} {a : Finset ℂ} {φ : ℂ → S}

/-- **A round cut may be drawn** in a chart of a piece.  The distinguished edge inside leads to the
cut; that outside leads to the outer circle or, if there are two holes, to the cut. -/
theorem IsLowerChart.exists_isDrawnCut_isDrawnBelow (h : IsLowerChart M R a φ)
    (hb : IsRoundCut R a b r) {q : ℂ} (hq : q = -R * Complex.I ∨
      (outerHoles a b r).card = 2 ∧ q = b - r * Complex.I) :
    ∃ N : Marking X, IsDrawnCut R a φ b r N M ∧
      Marking.AgreeOutside (φ '' openHoledDisc R a) N M ∧
      IsDrawnBelow N R a {sphere (b : ℂ) r}
        {s | q ∈ s ∨ b - r * Complex.I ∈ s ∧ s ⊆ closedBall (b : ℂ) r} φ := by
  have hφ := h.isPieceChart
  obtain ⟨N, -, hNc, hNp, hNs, hNe⟩ := hb.exists_marking_of_pieceStars (isCutSystem M) hφ hq
    (seamsIn M.edges) (seamsIn M.distinguished) fun U hU _ => isPieceStar M hU
  have hO : φ '' sphere (b : ℂ) r ⊆ φ '' openHoledDisc R a := image_mono hb.subset
  have hag : Marking.AgreeOutside (φ '' openHoledDisc R a) N M := by
    refine agreeOutside_of_stars hφ.2.2.1 ?_
      (sep_eq_self_iff_mem_true.2 fun c hc => not_subset_piece (isCutSystem M) hφ.2.2.1 hc) ?_ hNs
    · rw [hNc]
      exact (sep_insert (isCutSystem M) hφ.2.2.1 hO).1
    · rw [hNp, insert_sdiff_of_mem]
      exact hO (mem_image_of_mem φ (by simp [abs_of_pos hb.pos]))
  refine ⟨N, ⟨h, hb, hNc, hNp, hag.2.2.2.2.1, fun A hA => ?_⟩, hag,
    hb.isDrawnBelow h.isRowDisc.half_lt (isCutSystem M) hφ hNc (hNp ▸ subset_insert _ _) hNe⟩
  obtain ⟨s, hs, hsc, hsA, -⟩ := hNe A hA
  exact ⟨s, hs, hsc, hsA⟩

/-- **Every round circle is a cut** of a marking with one more cut. -/
theorem IsLowerChart.exists_isDrawnCut (h : IsLowerChart M R a φ) (hb : IsRoundCut R a b r) :
    ∃ N : Marking X, IsDrawnCut R a φ b r N M :=
  (h.exists_isDrawnCut_isDrawnBelow hb (Or.inl rfl)).imp fun _ => And.left

end FurtherTheorems.MaximalMarkings
