/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Exteriors.Cut
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.TwoThickenings

/-!
# Two thickenings of the strips of a ribbon graph

A manifold is split in two parts, and the strips of a ribbon graph in it are those of ribbon graphs
in both parts.  Then the blocks of the graph and the blocks of both parts thicken the same strips.

## Main results

* `FurtherTheory.GraphHQFT.IsSplit.exists_thickenings`: both thickenings agree on the boundary.
-/

open Set Filter Topology Manifold RibbonGraphB FieldTheoryResults.CutOpen
open FurtherTheorems.GraphHQFT (unitTile)
open FieldTheoryResults.SurgeryHQFT (box)
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.CutOpen.Thickening

variable {W ι ι' : Type*} [TopologicalSpace W] [T2Space W] [CompactSpace W] [Finite ι] [Finite ι']
  {T : Thickening W ι} {T' : Thickening W ι'} {A : Set W}

omit [Finite ι'] in
/-- The homotopy that closes the slits preserves sets that the flow preserves and that consist of
whole half-planes across the slits. -/
theorem press_mem_iff (hA : ∀ t w, T.flow t w ∈ A ↔ w ∈ A)
    (hb : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ unitTile, ∀ u' ∈ unitTile,
      T.block a (s, u) ∈ A → T.block a (s, u') ∈ A)
    (x : T.exterior) (l : unitInterval) : T.press (x, l) ∈ A ↔ (x : W) ∈ A := by
  obtain ⟨x, hx⟩ := x
  rcases exists_pos_eq hx with h | ⟨a, s, hs, ζ, hζ, u, hu, rfl⟩
  · rw [press_far h]
  · have hσ := (edge_mem hζ).1
    have hp : ∀ v, -(edge ζ).1 ≤ v →
        (T.pos a s ζ v ∈ A ↔ T.block a (s, 0, 0) ∈ A) := fun v hv => by
      have h₀ : ((0, 0) : ℝ × ℝ) ∈ unitTile := ⟨by norm_num, by norm_num⟩
      have h₁ : chord ζ (max (-v) 0) ∈ unitTile :=
        chord_mem hζ ⟨le_max_right _ _, max_le (by linarith) hσ.1⟩
      rw [pos, hA]
      exact ⟨hb a s hs _ h₁ _ h₀, hb a s hs _ h₀ _ h₁⟩
    rw [press_pos a hs hζ hu, hp _ (lower_mem hσ hu l.2).1]
    exact (hp _ ((neg_nonpos.2 hσ.1).trans hu.1)).symm

/-- **Two thickenings agree on a set** that both flows preserve in the same way, if all blocks that
meet it end there and both have the same ends. -/
theorem agree_of_ends (h : ∀ t w, T.flow t w ∈ A ↔ w ∈ A) (h' : ∀ t w, T'.flow t w ∈ A ↔ w ∈ A)
    (he : ∀ t, ∀ w ∈ A, T.flow t w = T'.flow t w)
    (hT : ∀ a, ∀ p ∈ box, T.block a p ∈ A → p.1 = 1 ∧ ∃ b, ∀ v ∈ unitTile,
      T'.block b (1, v) = T.block a (1, v) ∧ T'.block b (1, v) ∈ A)
    (hT' : ∀ b, ∀ p ∈ box, T'.block b p ∈ A → p.1 = 1 ∧ ∃ a, ∀ v ∈ unitTile,
      T.block a (1, v) = T'.block b (1, v) ∧ T'.block b (1, v) ∈ A) :
    T.Agree T' A ∧ (∀ (x : T.exterior) l, T.press (x, l) ∈ A ↔ (x : W) ∈ A) ∧
      ∀ (x : T'.exterior) l, T'.press (x, l) ∈ A ↔ (x : W) ∈ A := by
  refine ⟨⟨fun t w => (h t w).2, fun t w hw => (he t w hw).symm, fun a s hs v hv e => ?_,
    fun a s hs v hv e => ?_⟩, press_mem_iff h fun a s hs v hv v' hv' e => ?_,
    press_mem_iff h' fun a s hs v hv v' hv' e => ?_⟩
  · obtain ⟨rfl, b, hb⟩ := hT a (s, v) ⟨hs, hv⟩ e
    exact ⟨b, 1, by norm_num, fun v hv => (hb v hv).1⟩
  · obtain ⟨rfl, b, hb⟩ := hT' a (s, v) ⟨hs, hv⟩ e
    exact ⟨b, 1, by norm_num, fun v hv => (hb v hv).1⟩
  · obtain ⟨rfl, b, hb⟩ := hT a (s, v) ⟨hs, hv⟩ e
    exact mem_of_eq_of_mem (hb v' hv').1.symm (hb v' hv').2
  · obtain ⟨rfl, b, hb⟩ := hT' a (s, v) ⟨hs, hv⟩ e
    exact (hb v' hv').2

end FieldTheoryResults.CutOpen.Thickening

namespace FurtherTheory.GraphHQFT.IsSplit

variable {W W' V : HQFT.Cobordism.{0} 2} {S ι L N κ κ' : Type*} {i : S → W.W} {i' : S → W'.W}
  {j : W.W → V.W} {j' : W'.W → V.W} {tile : ι → ℝ × ℝ → S} {Γ : RibbonGraph W}
  {Γ' : RibbonGraph W'} {Δ : RibbonGraph V} {t : ι → Fin Γ.arcs × Bool}
  {t' : ι → Fin Γ'.arcs × Bool} {s : L → W.W} {s' : N → W'.W} {tileL : κ → ℝ × ℝ → L}
  {tileN : κ' → ℝ × ℝ → N} {u : κ → Fin Γ.arcs × Bool} {u' : κ' → Fin Γ'.arcs × Bool}
  {b : κ → Fin Δ.arcs × Bool} {b' : κ' → Fin Δ.arcs × Bool}

/-- A block of one part that meets the boundary ends there like a block of the whole graph. -/
theorem exists_block_eq (h : IsSplit i i' j j') (hc : ∀ c, ∃ top, Γ.legs c top ≠ [])
    (hs : Γ.IsTiled s tileL u) (hΔ : Δ.IsTiled (j ∘ s) tileL b) (hd : Disjoint (range s) (range i))
    {a : Γ.Flank ⊕ Γ'.Flank} {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (e : unionBlock Γ Γ' j j' a p ∈ range (j ∘ s)) : p.1 = 1 ∧ ∃ d : Δ.Flank, ∀ v ∈ unitTile,
      RibbonGraph.block d (1, v) = unionBlock Γ Γ' j j' a (1, v) ∧
        RibbonGraph.block d (1, v) ∈ range (j ∘ s) := by
  obtain ⟨l, e⟩ := e
  rcases a with a | a
  · obtain ⟨h₁, c, κ, rfl⟩ := hs.exists_eq_flank hc hp (h.isClosedEmbedding.injective e)
    exact ⟨h₁, _, fun v hv => ⟨(hΔ.block_eq c κ hv).trans (congrArg j (hs.block_eq c κ hv)).symm,
      _, (hΔ.block_eq c κ hv).symm⟩⟩
  · obtain ⟨m, e, -⟩ := h.exists_eq _ _ e
    exact (hd.ne_of_mem (mem_range_self l) (mem_range_self m) e.symm).elim

/-- **Two thickenings that agree on the boundary**: by the blocks of both parts, and by those of the
whole graph. -/
theorem exists_thickenings (h : IsSplit i i' j j') (hΓ : Γ.IsTiled i tile t)
    (hΓ' : Γ'.IsTiled i' tile t') (hs : Γ.IsTiled s tileL u) (hs' : Γ'.IsTiled s' tileN u')
    (hΔ : Δ.IsTiled (j ∘ s) tileL b) (hΔ' : Δ.IsTiled (j' ∘ s') tileN b')
    (hb : (𝓡∂ (2 + 1)).boundary V.W = range (j ∘ s) ∪ range (j' ∘ s'))
    (hd : Disjoint (range s) (range i)) (hd' : Disjoint (range s') (range i'))
    (hc : ∀ c, ∃ top, Γ.legs c top ≠ []) (hc' : ∀ c, ∃ top, Γ'.legs c top ≠ [])
    (hc₁ : ∀ c, ∃ top, Δ.legs c top ≠ []) (hcore : Δ.core = j '' Γ.core ∪ j' '' Γ'.core) :
    ∃ (T : Thickening V.W (Γ.Flank ⊕ Γ'.Flank)) (T' : Thickening V.W Δ.Flank),
      T.block = unionBlock Γ Γ' j j' ∧ T'.block = RibbonGraph.block ∧
      T.exterior = j '' Γ.exterior ∪ j' '' Γ'.exterior ∧ T'.exterior = Δ.exterior ∧
      LocallyConnectedSpace T.exterior ∧ LocallyConnectedSpace T'.exterior ∧ T.slits = T'.slits ∧
      T.Agree T' ((𝓡∂ (2 + 1)).boundary V.W) ∧
      (∀ t w, T.flow t w ∈ (𝓡∂ (2 + 1)).boundary V.W ↔ w ∈ (𝓡∂ (2 + 1)).boundary V.W) ∧
      (∀ (w : T.exterior) l, T.press (w, l) ∈ (𝓡∂ (2 + 1)).boundary V.W ↔
        (w : V.W) ∈ (𝓡∂ (2 + 1)).boundary V.W) ∧
      ∀ (w : T'.exterior) l, T'.press (w, l) ∈ (𝓡∂ (2 + 1)).boundary V.W ↔
        (w : V.W) ∈ (𝓡∂ (2 + 1)).boundary V.W := by
  obtain ⟨F, F', h₁, h₂, h₃, h₄, h₅⟩ := h.exists_flows hΓ hΓ' hs hs' hΔ hΔ' hb hd hd'
  have hT : ∀ (a : Γ.Flank ⊕ Γ'.Flank), ∀ p ∈ box,
      unionBlock Γ Γ' j j' a p ∈ (𝓡∂ (2 + 1)).boundary V.W → p.1 = 1 ∧ ∃ d : Δ.Flank,
        ∀ v ∈ unitTile, RibbonGraph.block d (1, v) = unionBlock Γ Γ' j j' a (1, v) ∧
          RibbonGraph.block d (1, v) ∈ (𝓡∂ (2 + 1)).boundary V.W := by
    intro a p hp e
    rw [hb] at e ⊢
    rcases e with e | e
    · obtain ⟨e, d, hd⟩ := h.exists_block_eq hc hs hΔ hd hp e
      exact ⟨e, d, fun v hv => ⟨(hd v hv).1, Or.inl (hd v hv).2⟩⟩
    · obtain ⟨e, d, hd⟩ := h.symm.exists_block_eq hc' hs' hΔ' hd' (a := a.swap) hp
        (by cases a <;> exact e)
      exact ⟨e, d, fun v hv => ⟨(hd v hv).1.trans (by cases a <;> rfl), Or.inr (hd v hv).2⟩⟩
  have hT' : ∀ (d : Δ.Flank), ∀ p ∈ box, RibbonGraph.block d p ∈ (𝓡∂ (2 + 1)).boundary V.W →
      p.1 = 1 ∧ ∃ a, ∀ v ∈ unitTile, unionBlock Γ Γ' j j' a (1, v) = RibbonGraph.block d (1, v) ∧
        RibbonGraph.block d (1, v) ∈ (𝓡∂ (2 + 1)).boundary V.W := by
    intro d p hp e
    rw [hb] at e ⊢
    rcases e with ⟨l, e⟩ | ⟨n, e⟩
    · obtain ⟨h₁, c, κ, rfl⟩ := hΔ.exists_eq_flank hc₁ hp e
      exact ⟨h₁, .inl (u c, κ == (u c).2), fun v hv => ⟨(congrArg j (hs.block_eq c κ hv)).trans
        (hΔ.block_eq c κ hv).symm, Or.inl ⟨_, (hΔ.block_eq c κ hv).symm⟩⟩⟩
    · obtain ⟨h₁, c, κ, rfl⟩ := hΔ'.exists_eq_flank hc₁ hp e
      exact ⟨h₁, .inr (u' c, κ == (u' c).2), fun v hv => ⟨(congrArg j' (hs'.block_eq c κ hv)).trans
        (hΔ'.block_eq c κ hv).symm, Or.inr ⟨_, (hΔ'.block_eq c κ hv).symm⟩⟩⟩
  obtain ⟨h₆, h₇, h₈⟩ := Thickening.agree_of_ends (T := h.thickening hΓ hΓ' hc hc' F h₃)
    (T' := RibbonGraph.thickening hc₁ F' h₄) h₁ h₂ h₅ hT hT'
  refine ⟨_, _, rfl, rfl, h.exterior_thickening hΓ hΓ' hc hc' F h₃,
    RibbonGraph.exterior_thickening hc₁ F' h₄, h.locallyConnectedSpace_exterior hΓ hΓ' hc hc' F h₃,
    ?_, (h.slits_thickening hΓ hΓ' hc hc' F h₃).trans hcore.symm, h₆, h₁, h₇, h₈⟩
  rw [RibbonGraph.exterior_thickening]
  exact Δ.locallyConnectedSpace_exterior

end FurtherTheory.GraphHQFT.IsSplit

end
