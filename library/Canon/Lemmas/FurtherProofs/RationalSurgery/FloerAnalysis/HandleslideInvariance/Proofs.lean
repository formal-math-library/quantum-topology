/-
Proof: the hat complex is invariant under handleslides.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.HS.Proofs.Invariance
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.TrianglesAndAssociativity.Proofs

/-!
# Invariance of the hat complex under handleslides: proof

A handleslide is compared with small translates in a quadruple: the triangle maps at the top
generators compose to a map with a triangular leading part, so they are filtered homotopy
equivalences.

## Main results

* `FloerAnalysis.handleslide_areHatEquivalentForGenericPaths`: the equivalence with partners of
  all filtrations, as users consume it.
-/

open Set

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis

/-- A handleslide gives equivalent hat complexes, each level having a partner. -/
theorem handleslide_areHatEquivalentForGenericPaths (D D' : PointedDiagram)
    (z : Finset D.Surface) (z' : Finset D'.Surface)
    (hz : ∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i))
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (hSlide : D.IsHandleslide (z : Set D.Surface) D' (z' : Set D'.Surface))
    (data : AnalyticData D) (data' : AnalyticData D') :
    AreHatEquivalentForGenericPaths data z data' z' :=
  HS.areEquivalent_of_triangleFacts
    (fun M Δ u hadm hu hv => HS.holdsForGenericPaths_triangleFacts
      (triangles_and_associativity_proved M Δ u hu hadm hv).2.2)
    D D' z z' hz hD hD' hSlide data data'

end FurtherProofs.RationalSurgery.FloerAnalysis

end
