/-
Ordered functions joined along generic paths of tame functions.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.OrderedSteps.Birth
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Scaling

/-!
# Ordered steps along generic paths

Nearby members of a tame family share an ordered rearrangement up to a flow map, so the
rearrangements of the ends of a path of Morse functions are joined by ordered steps.  A generic
path has only births besides, and each is also inserted in an ordered rearrangement, so any two
ordered functions are joined by ordered steps.

## Main results

* `HandleCalculus.Ends.IsTameFamily.eventually_areRearrangementsJoined`: nearby members;
* `HandleCalculus.Ends.AreMorseHomotopic.areRearrangementsJoined`: the ends of a tame path;
* `HandleCalculus.Ends.IsOrdered.eqvGen_isOrderedStep`: any two ordered functions.
-/

noncomputable section

open Set Filter Function Canon HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M] {E : Ends 4 M} {f g : M → ℝ}

/-- An ordered function is its own rearrangement. -/
theorem IsOrdered.isRearrangement (hf : E.IsOrdered f) : E.IsRearrangement f f :=
  let ⟨X, φ, N, hX, _, hN, hs⟩ := hf.isMorse.exists_adapted_fieldNode
  ⟨X, φ, N, hX, hN, hs, hf, hX⟩

/-- The rearrangements of nearby Morse members of a tame family are joined. -/
theorem IsTameFamily.eventually_areRearrangementsJoined {F : ℝ → M → ℝ} (hF : E.IsTameFamily F)
    {t₀ : ℝ} (hf : E.IsMorse (F t₀)) :
    ∀ᶠ t in 𝓝 t₀, AreChainJoined E.IsRearrangement E.IsOrderedStep (F t₀) (F t) := by
  obtain ⟨Ψ, -, hΨf, -, -, hshare⟩ := hF.exists_flowMap_shared hf
  obtain ⟨X, φ, N, hX, hXad, hN, hs⟩ := hf.exists_adapted_fieldNode
  obtain ⟨h, hh, hhX⟩ := hX.exists_isOrdered hf hN
  filter_upwards [hshare X hX hXad, hF.eventually_isMorse hf] with t hXt hft
  obtain ⟨hh', hstep⟩ := IsRearrangement.exists_comp_symm (Ψ t) (hΨf t) hft.isMorse.1
    (h := h) ⟨X, φ, N, hXt, hN, hs, hh, hhX⟩
  intro k k' hk hk'
  exact .trans _ _ _ (hf.areRearrangementsJoined_self k h hk ⟨X, φ, N, hX, hN, hs, hh, hhX⟩)
    (.trans _ _ _ (.rel _ _ hstep) (hft.areRearrangementsJoined_self _ k' hh' hk'))

/-- The rearrangements of the two ends of a tame path of Morse functions are joined. -/
theorem AreMorseHomotopic.areRearrangementsJoined (h : E.AreMorseHomotopic f g) :
    AreChainJoined E.IsRearrangement E.IsOrderedStep f g := by
  obtain ⟨H, hH, hm, rfl, rfl⟩ := h
  exact .of_path isPreconnected_Icc
    (fun t ht => (hH.isMorse (hm t ht)).exists_isRearrangement)
    (fun t ht => hH.eventually_areRearrangementsJoined (hH.isMorse (hm t ht)))
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)

/-- **Ordered steps.**  Any two ordered functions on a manifold with standard ends are joined by
tame paths of ordered functions and births between ordered functions. -/
theorem IsOrdered.eqvGen_isOrderedStep (hf : E.IsOrdered f) (hg : E.IsOrdered g) :
    Relation.EqvGen E.IsOrderedStep f g := by
  obtain ⟨F, hF, h0, h1, T, hT, hTm, hTb⟩ := exists_generic_path hf.isMorse hg.isMorse
  refine (?_ : AreChainJoined E.IsRearrangement E.IsOrderedStep (F 0) (F 1)) f g
    (h0.symm ▸ hf.isRearrangement) (h1.symm ▸ hg.isRearrangement)
  refine AreChainJoined.of_finite T.finite_toSet
    (fun t ht htT => (hTm t ht htT).exists_isRearrangement)
    (fun t ht htT => hF.eventually_areRearrangementsJoined (hTm t ht htT)) ?_
    zero_le_one (fun h => (hT h).1.false) fun h => (hT h).2.false
  intro c hc _ ε hε
  obtain ⟨z, hz, hnd⟩ := hTb c hc
  obtain ⟨L, hL, hout⟩ := hF.exists_isCompact_critical c
  obtain ⟨j, a, b, ψ, G, G', t₁, t₂, h₁, h₂, hlt, hψ, -, -, p₁, K, p₂, p₃⟩ :=
    exists_isBirth_of_isBirthPoint_of_isCompact (n := 3) hF.contMDiff hz hL hout hnd hε
      (R := E.AreMorseHomotopic) fun H γ K hH hγ hK heq hm =>
        ⟨H, (hF.comp hγ).congr hH hK heq, hm, rfl, rfl⟩
  have hG : E.IsMorse G := p₁.symm.isMorse_left
  have hG' : E.IsMorse G' := p₃.symm.isMorse_left
  have hGG' : AreChainJoined E.IsRearrangement E.IsOrderedStep G G' := by
    intro h k hh hk
    have hho : E.IsOrdered h := let ⟨_, _, _, _, _, _, ho, _⟩ := hh; ho
    obtain ⟨h', hstep, hh', hom⟩ := hψ.exists_isOrderedStep hG hho (hh.areMorseHomotopic hG)
    exact .trans _ _ _ (.rel _ _ hstep)
      (hom.symm.areRearrangementsJoined h' k hh'.isRearrangement hk)
  have hR : AreChainJoined E.IsRearrangement E.IsOrderedStep (F t₁) (F t₂) :=
    (p₁.areRearrangementsJoined.trans hG.exists_isRearrangement hGG').trans
      hG'.exists_isRearrangement
      (p₃.symm.areRearrangementsJoined.trans p₃.isMorse_left.exists_isRearrangement
        p₂.symm.areRearrangementsJoined)
  rw [abs_sub_lt_iff] at h₁ h₂
  rcases mul_neg_iff.1 hlt with ⟨hc₁, hc₂⟩ | ⟨hc₁, hc₂⟩
  · exact ⟨t₂, ⟨by linarith, by linarith⟩, t₁, ⟨by linarith, by linarith⟩, hR.symm⟩
  · exact ⟨t₁, ⟨by linarith, by linarith⟩, t₂, ⟨by linarith, by linarith⟩, hR⟩

end HandleCalculus.Ends

end
