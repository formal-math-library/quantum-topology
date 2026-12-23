/-
The stabilising trisection diagram of genus three.
-/
import Canon.Lemmas.HandleCalculus.DiagramModels.StabilisingPairs
import Canon.Lemmas.HandleCalculus.DiagramModels.StabilisingSmooth
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Trisection.DiagramCurves

/-!
# The stabilising diagram

* `HandleCalculus.DiagramModels.stabilisingDiagram`: the diagram on the standard surface of genus
  three, with parameters `(3; 1, 1, 1)`.
-/

open Set Surface
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.DiagramModels

/-- The stabilising diagram on the standard surface of genus three. -/
def stabilisingDiagram : Trisection.Diagram :=
  .ofCurves { carrier := standard 3, orientation := standardOrientation 3 } (k := fun _ => 1)
    (γ := fun c i => stabilisingCurve c i)
    { isSmoothEmbedding := isSmoothEmbedding_stabilisingCurve
      transverse := transverse_stabilisingCurve
      noTriple := noTriple_stabilisingCurve
      heegaard := exists_isHeegaardDiagram_stabilising }

end HandleCalculus.DiagramModels
