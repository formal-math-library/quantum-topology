/-
Good paths of doubly pointed diagrams are generic.
-/
import Canon.Lemmas.FloerAnalysis.TR.DiscIndex
import Canon.Lemmas.FloerAnalysis.TR.Proofs.GenericRegularity
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.ValidDiagram

/-!
# Good paths are generic

At a generic path all non-constant discs are regular, so good paths are generic.

## Main results

* `FloerAnalysis.DoublyPointed.holdsForGenericPath_isGood`: genericity.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- **Good paths are generic.** -/
theorem DoublyPointed.holdsForGenericPath_isGood (P : DoublyPointed) (A : AnalyticData P.D) :
    A.HoldsForGenericPath (P.IsGood A) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  refine TR.holdsForGenericPath_regularDiscs A hp ENNReal.ofNat_ne_top
    (TR.hasDiscIndex_of_smooth hp ENNReal.ofNat_ne_top (TR.hasSmoothDiscs A))
    fun J hJ => ⟨J.2, fun x y φ u hu ⟨z, hz⟩ => ?_⟩
  obtain ⟨hd, -⟩ := TR.mem_moduliSpace_iff_isDisc.1 hu
  exact hJ x y u hd ⟨z, ⟨-Complex.I, by simp⟩, fun h => hz (h.trans (hd.1.1 _ rfl))⟩

end FurtherProofs.RationalSurgery.FloerAnalysis
