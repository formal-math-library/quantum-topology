/-
Lemmas of `FloerInputs`, with lighter imports.
-/
import Canon.FloerAnalysis.CountsInNiceDiagrams.Proofs
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.HAT.CodeCount

/-!
# The Floer inputs of the branched double covers

The lemmas of `FloerAnalysis.BDC.Proofs.FloerInputs` that the proofs of the Floer groups use.

## Main results

* `FloerAnalysis.BDC.countsPolygons_of_nice'`
-/

open Set HeegaardFloer

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.BDC

open CodeCells (CountsPolygons')

/-- On a nice diagram a generic path counts the polygons. -/
theorem countsPolygons_of_nice' (D : PointedDiagram) (A : AnalyticData D)
    (hnice : Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w)) :
    A.HoldsForGenericPath fun J => CountsPolygons' D J :=
  (counts_in_nice_diagrams_polygonDomain D A hnice).imp
    fun S ⟨hS, hd, h⟩ => ⟨hS, hd, fun K hK x y φ hw hμ =>
      ⟨fun f hf hp => ((h K hK x y φ hw hμ).1 f hf hp).2, (h K hK x y φ hw hμ).2⟩⟩

end FloerAnalysis.BDC
