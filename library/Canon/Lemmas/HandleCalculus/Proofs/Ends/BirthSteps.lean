/-
Nodes on the two sides of a birth of a tame family.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.AlongPaths
import Canon.Lemmas.HandleCalculus.Proofs.Ends.BirthNodes
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Scaling

/-!
# Crossing a birth on a manifold with standard ends

The two sides of a birth of a tame family are joined by tame paths of Morse functions to two
functions which differ by an inserted birth.  The nodes at the ends of such a path are joined and
inserted births are made by moves, so the nodes on the two sides of a birth are joined, and with
them those of any two tame Morse functions.

## Main results

* `HandleCalculus.Ends.AreMorseHomotopic.areNodesJoined`: the ends of a tame path are joined;
* `HandleCalculus.Ends.IsTameFamily.exists_areNodesJoined_of_isBirthPoint`: the two sides of a
  birth are joined;
* `HandleCalculus.Ends.IsMorse.areNodesJoined`: any two tame Morse functions are joined.
-/

noncomputable section

open Set Filter Function Canon HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {E : Ends 4 M}

variable [T2Space M] [SigmaCompactSpace M] {f g : M → ℝ}

/-- The nodes of the two ends of a tame path of Morse functions are joined. -/
theorem AreMorseHomotopic.areNodesJoined (h : E.AreMorseHomotopic f g) :
    E.AreNodesJoined f g := by
  obtain ⟨H, hH, hm, rfl, rfl⟩ := h
  exact AreChainJoined.of_path isPreconnected_Icc
    (fun t ht => (hH.isMorse (hm t ht)).exists_isNodeOf)
    (fun t ht => hH.eventually_areNodesJoined (hH.isMorse (hm t ht)))
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)

/-- The two sides of a birth of a tame family are joined. -/
theorem IsTameFamily.exists_areNodesJoined_of_isBirthPoint {F : ℝ → M → ℝ}
    (hF : E.IsTameFamily F) {c : ℝ} {z : M} (hz : IsBirthPoint 4 F c z)
    (hnd : ∀ x, x ≠ z → IsCriticalPoint (𝓡 4) (F c) x →
      IsNondegenerateCriticalPoint (𝓡 4) (F c) x) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ Ioo (c - ε) c, ∃ t ∈ Ioo c (c + ε), E.AreNodesJoined (F s) (F t) := by
  obtain ⟨L, hL, hout⟩ := hF.exists_isCompact_critical c
  obtain ⟨j, a, b, ψ, G, G', t₁, t₂, h₁, h₂, hlt, hψ, -, -, p₁, K, p₂, p₃⟩ :=
    exists_isBirth_of_isBirthPoint_of_isCompact (n := 3) hF.contMDiff hz hL hout hnd hε
      (R := E.AreMorseHomotopic) fun H γ K hH hγ hK heq hm =>
        ⟨H, (hF.comp hγ).congr hH hK heq, hm, rfl, rfl⟩
  have hG : E.IsMorse G := p₁.symm.isMorse_left
  have hG' : E.IsMorse G' := p₃.symm.isMorse_left
  have hK : E.IsMorse K := p₃.isMorse_left
  have hR : E.AreNodesJoined (F t₁) (F t₂) := by
    refine (p₁.areNodesJoined.trans hG.exists_isNodeOf ?_).trans hG'.exists_isNodeOf
      (p₃.symm.areNodesJoined.trans hK.exists_isNodeOf p₂.symm.areNodesJoined)
    intro N N' hN hN'
    obtain ⟨G'', N₀', hp, hN₀', hmv⟩ := exists_move_step hψ hG hN
    exact .trans _ _ _ hmv (hp.symm.areNodesJoined N₀' N' hN₀' hN')
  rw [abs_sub_lt_iff] at h₁ h₂
  rcases mul_neg_iff.1 hlt with ⟨hc₁, hc₂⟩ | ⟨hc₁, hc₂⟩
  · exact ⟨t₂, ⟨by linarith, by linarith⟩, t₁, ⟨by linarith, by linarith⟩, hR.symm⟩
  · exact ⟨t₁, ⟨by linarith, by linarith⟩, t₂, ⟨by linarith, by linarith⟩, hR⟩

/-- **Cerf's theorem with standard ends**: any two nodes of any two tame Morse functions are
joined by moves. -/
theorem IsMorse.areNodesJoined (hf : E.IsMorse f) (hg : E.IsMorse g) : E.AreNodesJoined f g :=
  areNodesJoined_of_births
    (fun _ hF _ _ hz hnd _ hε => hF.exists_areNodesJoined_of_isBirthPoint hz hnd hε) hf hg

end HandleCalculus.Ends

end
