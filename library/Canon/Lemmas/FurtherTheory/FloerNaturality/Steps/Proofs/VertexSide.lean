/-
The side of a vertex of the system of a based manifold.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Steps.Proofs.SideFunctor
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlacedOfKnotDiagram
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.StageVertex

/-!
# The side of a vertex

The interior of the lower handlebody of a vertex is a side of the based manifold.

## Main definitions

* `FloerAnalysis.FloerVertex.side`: the side of a vertex.
-/

open Set FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.FloerVertex

open Canon FurtherTheory.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- The side of a vertex. -/
def side (n : FloerVertex X f s) : BasedSide X where
  carrier := interior n.diagram.lowerBody
  exists_isSplittingSet := by
    have hc := n.diagram.isDiagram.complexStructure
    obtain ⟨N, -, -, hN⟩ := Bridge.exists_node_of_isSmoothHeegaardSplitting (M := X.toClosed)
      (Grid.isSmoothHeegaardSplitting_of_isEmbedding hc.isHeegaardSplitting hc.contMDiff
        hc.isEmbedding hc.injective_mfderiv hc.range_eq)
    have hlow : N.middle.lowSide = interior n.diagram.lowerBody := by
      rw [MOV.interior_fst_eq hc.isHeegaardSplitting, ← hN, compl_compl]
    obtain ⟨g, hg, hU, -⟩ := N.middle.exists_isMorseFunction_isSplittingSet
    exact ⟨g, hg, hlow ▸ hU⟩
  mem_frontier := by
    have hc := n.diagram.isDiagram.complexStructure
    have h : X.basepoint ∈ n.diagram.lowerBody ∩ n.diagram.upperBody := by
      rw [← hc.range_eq, ← n.inclusion_basepoint]
      exact mem_range_self _
    rw [frontier, interior_interior, (MOV.closure_interior_fst (M := X.toClosed)
      hc.isHeegaardSplitting).1, MOV.interior_fst_eq hc.isHeegaardSplitting]
    exact ⟨h.1, fun hn => hn h.2⟩

end FloerAnalysis.FloerVertex

end
