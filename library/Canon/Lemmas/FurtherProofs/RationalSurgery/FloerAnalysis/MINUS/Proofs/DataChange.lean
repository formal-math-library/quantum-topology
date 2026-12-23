/-
Good paths for two choices of data give equivalent minus complexes.
-/
import Canon.Lemmas.FloerAnalysis.CONT.DataChange
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.Valid
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.GenericGoodPaths
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.RelativeGradings

/-!
# The minus complex and the data

Regularity of all non-constant discs does not mention the data, and it is generic for all data.
So two choices of data of a valid diagram have a common good path, and if the good paths of each
single choice give minus complexes equivalent up to shifts, so do those of the two choices.

## Main results

* `FloerAnalysis.DoublyPointed.areEquivalentForGoodPaths_self`: the change of data.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.DoublyPointed

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- **The change of data.**  If for each single choice of data of a valid diagram the minus
complexes of any two good paths are equivalent up to shifts, then so are those of good paths for
any two choices. -/
theorem areEquivalentForGoodPaths_self {P : DoublyPointed} (hP : P.IsValid)
    (hfix : ∀ (A : AnalyticData P.D) (J J' : P.Path), P.IsGood A J → P.IsGood A J' →
      P.AreRelativelyEquivalent J P J') :
    P.AreEquivalentForGoodPaths IsGood P := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro A A' J J' hJ hJ'
  refine A.rel_of_two_data A'
    (fun K => P.D.IsMinusRegular 3 K) (R := fun K K' => P.AreRelativelyEquivalent K P K')
    (fun _ _ _ h h' => h.trans h' hP.exists_isRelativeGrading)
    (fun K K' hK hK' hr hr' => hfix A K K' ⟨hK, hr⟩ ⟨hK', hr'⟩)
    (fun K K' hK hK' hr hr' => hfix A' K K' ⟨hK, hr⟩ ⟨hK', hr'⟩)
    (fun B _ => ?_) hJ.1 hJ.2 hJ'.1 hJ'.2
  obtain ⟨G, hG, hGd, hGP⟩ := P.holdsForGenericPath_isGood B
  exact ⟨G, hG, hGd, fun K hK => (hGP K hK).2⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.DoublyPointed
