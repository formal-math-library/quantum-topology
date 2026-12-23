/-
Doubling nice diagrams with sided fingers.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.DoublesNiceDiagrams
import Canon.Lemmas.FloerAnalysis.BP.Proofs.FingerPieces
import Canon.Lemmas.FloerAnalysis.BP.Proofs.SidedFingerExists
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BP.SidedFingerNice

/-!
# Nice diagrams are doubled by sided fingers

Every further point off the circles of a nice diagram is the end of a sided finger, and the diagram
of a sided finger is nice and a finger model.  So free stabilisations of nice diagrams are doubled,
given that nice diagrams count polygons.

## Main results

* `FloerAnalysis.BP.IsSidedFinger.exists_isFingerModel`: the finger model.
* `FloerAnalysis.BP.doublesNiceDiagrams_of_counts`: the doubling.
-/

open Set Function Metric HeegaardFloer Manifold3
open scoped Manifold

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.BP

open _root_.FloerAnalysis _root_.FloerAnalysis.BP
open FurtherProofs.RationalSurgery

/-- **The finger model of a sided finger**, with its two bigons. -/
theorem IsSidedFinger.exists_isFingerModel {D : PointedDiagram} {R : Set D.Surface}
    {φ : ℂ → D.Surface} {C : Finset ℝ} {j : Fin D.k} (h : IsSidedFinger D R φ C j) :
    ∃ x₀ y₀, h.isStraightFinger.isFingerDisc.pairData.IsFingerModel (φ '' halfMoon)
      (φ '' fingerTip) (φ '' lensSet) j x₀ y₀ ∧
      ∀ t : D.Generator, ∀ G ∈ ({φ '' halfMoon, φ '' fingerTip} : Set (Set D.Surface)),
        IsPolygonDomain (range ∘ h.isStraightFinger.isFingerDisc.pairData.addPair.lower)
          (range ∘ h.isStraightFinger.isFingerDisc.pairData.addPair.upper) 1
          (appendPoint ((t : SymmetricProductSpace D.Surface D.d), x₀))
          (appendPoint ((t : SymmetricProductSpace D.Surface D.d), y₀)) (G.indicator 1) :=
  h.isStraightFinger.isFingerDisc.exists_isFingerModel h.start_stabilised h.eulerMeasure_fingerTip

/-- **Doubling nice diagrams**, given the count by polygons in nice diagrams. -/
theorem doublesNiceDiagrams_of_counts
    (hcount : ∀ E : PointedDiagram, IsNiceForW E →
      ∀ A : AnalyticData E, A.HoldsForGenericPath (CountsAsNice E)) : DoublesNiceDiagrams :=
  doublesNiceDiagrams_of_sidedFingers
    (fun E hn _ hR _ hq hqw hRu => exists_isSidedFinger E hn hR hq hqw hRu)
    (fun _ _ _ _ _ h hn => h.isNiceForW_stabilised hn)
    (fun _ _ _ _ _ h _ => h.exists_isFingerModel) hcount

end FurtherProofs.RationalSurgery.FloerAnalysis.BP

end
