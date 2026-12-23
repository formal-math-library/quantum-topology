/-
Lemmas of `RealisationOne`, with lighter imports.
-/
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.Shape
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.HAT.CodeCount

/-!
# Realising functions of index one on a nice diagram

The lemmas of `FloerAnalysis.HAT.Proofs.RealisationOne` that the proofs of the Floer groups use.

## Main results

* `FloerAnalysis.CodeCells.indexOneDomainsArePolygons'`
-/

noncomputable section

open Set Filter Metric Topology Complex HeegaardFloer

open FloerAnalysis.NICE (circlePoint arc norm_of_mem_arc IsDiscMap exists_isDiscMap)

open scoped Real

namespace FloerAnalysis

namespace CodeCells

open Cells (cellPair)

variable {D : PointedDiagram}

variable {x y : D.Generator} {F : (cellPair D).Dart → ℤ}
  {W : (cellPair D).Dart → Prop}

/-- **On a nice diagram every non-negative domain of index one avoiding the basepoints is an
empty bigon or square.** -/
theorem indexOneDomainsArePolygons'
    (hnice : Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w)) :
    IndexOneDomainsArePolygons' D := fun x y φ f hf hw hμ hpos =>
  Cells.isEmptyPolygon_of_index_one hnice hf hpos
    ((hf.isWFree_iff fun m => D.w_notMem m).1 hw) (D.maslovIndex_eq_measures x y hμ hf)

end CodeCells

end FloerAnalysis
