/-
Lemmas of `ContinuationEdge`, with lighter imports.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Regular
import Canon.Lemmas.FloerTheory.Naturality.ContinuationGenusZero
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerTheory.Naturality.ContinuationMap

/-!
# Continuation edges

The lemmas of `FloerTheory.Naturality.Proofs.ContinuationEdge`
that the proofs of the Floer groups use.

## Main results

* `FloerTheory.ContinuationEdge.exists_bijective_of_mem_genericPaths'`
-/

open scoped Manifold ContDiff Polynomial ENNReal

open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.ContinuationEdge

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {f : Flavour}
  {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- Between two generic paths of an admissible diagram there is a continuation map, and it is
bijective. -/
theorem exists_bijective_of_mem_genericPaths' (hadm : D.IsAdmissibleFor f s)
    {J J' : D.StructurePath} (hJ : J ∈ FloerAnalysis.GenericPaths D)
    (hJ' : J' ∈ FloerAnalysis.GenericPaths D) :
    ∃ m, IsContinuationMap D univ f s J J' m ∧ Function.Bijective m := by
  rcases Nat.eq_zero_or_pos D.genus with h0 | hg
  · exact exists_bijective_isContinuationMap_of_genus_eq_zero D h0 hJ.1
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hd : 0 < D.genus + 1 - 1 := by omega
  have h := FloerTheory.GenericPaths.isRegular_of_mem hd hJ
  have h' := FloerTheory.GenericPaths.isRegular_of_mem hd hJ'
  exact exists_bijective_isContinuationMap' D hd hadm h.1 h.2 h'.1 h'.2

end FloerTheory.ContinuationEdge

end
