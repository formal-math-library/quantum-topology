/-
The maps of third Reidemeister moves are the matrices that the source draws.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdDifference
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdZero
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.ThirdMatrixMap

/-!
# The maps of third moves are the source's matrices

Two maps of one third move exist in all surroundings of the disc, and their difference vanishes
there.  So the matrix that the source draws, at its parameter `y = 0`, is the only map of the move.

* `KhovanovStudies.LasagnaBraid.HasThirdMatrix.isReidemeisterMap_iff`: **it is the only one**, for the
  four moves and for the moves undone.
-/

open FoamCat FloerLinks.ThirdMove

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' : GlFoam.DrawnDiagram} {f f' : GradedChainMap N D D' 0}

/-- **The only map of a third move is the source's matrix** at `y = 0`, entry by entry, whatever
lies outside the disc. -/
theorem HasThirdMatrix.isReidemeisterMap_iff (hN : 2 ≤ N) (h : HasThirdMatrix f) :
    IsReidemeisterMap disc f' ↔ f' = f := by
  have hf := h.isReidemeisterMap
  refine ⟨fun hf' => ?_, fun e => e ▸ hf⟩
  obtain ⟨u, s, hs, hA, hs', hA', F, -⟩ | ⟨u, s, hs, hA, hs', hA', F, -⟩ := h
  · obtain ⟨d, hd, e⟩ := exists_isThirdDifference (l := true) hN hs hA hs' hA' hf hf'
    exact e (hd.eq_zero hN _)
  · obtain ⟨d, hd, e⟩ := exists_isThirdDifference (l := false) hN hs' hA' hs hA hf hf'
    exact e (hd.eq_zero_undone hN _)

end KhovanovStudies.LasagnaBraid
