/-
Nodes joined along generic families of functions on a four-manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Chain
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Node
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.GenericPath

/-!
# Nodes joined along generic paths

Two Morse functions on a compact four-manifold are joined by a family which is Morse off finitely
many births. So if every Morse function has a certificate (a node, or a field with a node),
certificates of nearby Morse members of a family are joined by steps, and those on the two sides
of a birth are joined, then any two certificates of any two Morse functions are joined.

## Main definitions

* `HandleCalculus.Cerf.AreNodesJoined f g`: all nodes of `f` and `g` are joined by moves.

## Main results

* `HandleCalculus.Cerf.areChainJoined_of_local`: for any two Morse functions.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- Any node of `f` is joined by moves to any node of `g`. -/
def AreNodesJoined (f g : M → ℝ) : Prop :=
  AreChainJoined IsNodeOf Node.IsMove f g

variable [T2Space M] [CompactSpace M]

/-- If every Morse function has a certificate, those of nearby Morse members of a family are
joined and those on the two sides of a birth are joined, then any two certificates of any two
Morse functions are joined. -/
theorem areChainJoined_of_local {α : Type*} {C : (M → ℝ) → α → Prop} {R : α → α → Prop}
    (hex : ∀ g : M → ℝ, IsMorseFunction (𝓡 4) g → ∃ a, C g a)
    (hnear : ∀ F : ℝ → M → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (uncurry F) →
      ∀ t, IsMorseFunction (𝓡 4) (F t) → ∀ᶠ t' in 𝓝 t, AreChainJoined C R (F t) (F t'))
    (hbirth : ∀ F : ℝ → M → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (uncurry F) →
      ∀ (c : ℝ) (z : M), IsBirthPoint 4 F c z →
      (∀ x, x ≠ z → IsCriticalPoint (𝓡 4) (F c) x →
        IsNondegenerateCriticalPoint (𝓡 4) (F c) x) →
      ∀ ε > 0, ∃ s ∈ Ioo (c - ε) c, ∃ t ∈ Ioo c (c + ε), AreChainJoined C R (F s) (F t))
    {f g : M → ℝ} (hf : IsMorseFunction (𝓡 4) f) (hg : IsMorseFunction (𝓡 4) g) :
    AreChainJoined C R f g := by
  obtain ⟨F, hF, h0, h1, T, hT, hTm, hTb⟩ := exists_generic_path hf hg
  have := AreChainJoined.of_finite T.finite_toSet (a := 0) (b := 1)
    (fun t ht htT => hex _ (hTm t ht htT)) (fun t ht htT => hnear F hF t (hTm t ht htT))
    (fun c hc _ ε hε => by
      obtain ⟨z, hz, hne⟩ := hTb c hc
      exact hbirth F hF c z hz hne ε hε)
    zero_le_one (fun h => (hT h).1.false) fun h => (hT h).2.false
  rwa [h0, h1] at this

end HandleCalculus.Cerf

end
