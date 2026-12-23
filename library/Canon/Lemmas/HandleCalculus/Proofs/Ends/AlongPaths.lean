/-
Nodes joined along generic paths of tame functions.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.GenericPath
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Joined

/-!
# Nodes joined along generic paths

Two tame Morse functions on a four-manifold with standard ends are joined by a tame family which
is Morse except at finitely many births.  Nodes of nearby Morse members are joined, so if those
on the two sides of a birth are joined, any two nodes of any two tame Morse functions are joined.

## Main results

* `HandleCalculus.Ends.areNodesJoined_of_births`: for any two tame Morse functions.
-/

noncomputable section

open Set Filter Function Canon HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M] {E : Ends 4 M}

/-- If the nodes on the two sides of each birth of a tame family are joined, then any two nodes
of any two tame Morse functions are joined. -/
theorem areNodesJoined_of_births
    (hbirth : ∀ F : ℝ → M → ℝ, E.IsTameFamily F → ∀ (c : ℝ) (z : M), IsBirthPoint 4 F c z →
      (∀ x, x ≠ z → IsCriticalPoint (𝓡 4) (F c) x →
        IsNondegenerateCriticalPoint (𝓡 4) (F c) x) →
      ∀ ε > 0, ∃ s ∈ Ioo (c - ε) c, ∃ t ∈ Ioo c (c + ε), E.AreNodesJoined (F s) (F t))
    {f g : M → ℝ} (hf : E.IsMorse f) (hg : E.IsMorse g) : E.AreNodesJoined f g := by
  obtain ⟨F, hF, h0, h1, T, hT, hTm, hTb⟩ := exists_generic_path hf hg
  have := AreChainJoined.of_finite T.finite_toSet (a := 0) (b := 1)
    (fun t ht htT => (hTm t ht htT).exists_isNodeOf)
    (fun t ht htT => hF.eventually_areNodesJoined (hTm t ht htT))
    (fun c hc _ ε hε => by
      obtain ⟨z, hz, hne⟩ := hTb c hc
      exact hbirth F hF c z hz hne ε hε)
    zero_le_one (fun h => (hT h).1.false) fun h => (hT h).2.false
  rwa [h0, h1] at this

end HandleCalculus.Ends

end
