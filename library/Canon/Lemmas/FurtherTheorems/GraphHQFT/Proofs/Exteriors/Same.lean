/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Exteriors.Pair

/-!
# Two ribbon graphs with the same strips

Two ribbon graphs in a manifold have the same strips and end in the same tiles of the boundary.  So
the blocks of both graphs thicken the same strips.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.exists_thickenings`: both thickenings agree on the boundary.
-/

open Set Filter Topology Manifold RibbonGraphB FieldTheoryResults.CutOpen
open FurtherTheorems.GraphHQFT (unitTile)
open FieldTheoryResults.SurgeryHQFT (box)
open scoped ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {S ι : Type*} {i : S → W.W} {tile : ι → ℝ × ℝ → S}
  {Γ Δ : RibbonGraph W} {t : ι → Fin Γ.arcs × Bool} {u : ι → Fin Δ.arcs × Bool}

/-- The graph ends in the tiles of two disjoint surfaces. -/
theorem IsTiled.sum (h : Γ.IsTiled i tile t) {S' ι' : Type*} {i' : S' → W.W}
    {tile' : ι' → ℝ × ℝ → S'} {t' : ι' → Fin Γ.arcs × Bool} (h' : Γ.IsTiled i' tile' t')
    (hd : Disjoint (range i) (range i')) : Γ.IsTiled (Sum.elim i i')
      (Sum.elim (fun a q => .inl (tile a q)) fun a q => .inr (tile' a q)) (Sum.elim t t') where
  notMem_legs a := by cases a <;> apply_rules [h.notMem_legs, h'.notMem_legs]
  injective_tip := h.injective_tip.sumElim h'.injective_tip fun a b e => by
    have h₀ : ((1 / 2, 0) : ℝ × ℝ) ∈ unitTile := ⟨by norm_num, by norm_num⟩
    exact hd.ne_of_mem (mem_range_self _) (mem_range_self _) ((h.apply_tile a _ h₀).trans
      ((congrArg (fun c => Γ.arc c.1 (1 / 2, level c.2, 0)) e).trans (h'.apply_tile b _ h₀).symm))
  apply_tile a q hq := by
    cases a
    exacts [h.apply_tile _ q hq, h'.apply_tile _ q hq]
  exists_tile_eq m hm := by
    rcases m with m | m
    · obtain ⟨a, q, hq, e⟩ := h.exists_tile_eq m hm
      exact ⟨.inl a, q, hq, congrArg Sum.inl e⟩
    · obtain ⟨a, q, hq, e⟩ := h'.exists_tile_eq m hm
      exact ⟨.inr a, q, hq, congrArg Sum.inr e⟩

/-- The ends of the blocks of both graphs are the same. -/
theorem IsTiled.exists_block_eq (hΓ : Γ.IsTiled i tile t) (hΔ : Δ.IsTiled i tile u)
    (hi : (𝓡∂ (2 + 1)).boundary W.W = range i) (hc : ∀ c, ∃ top, Γ.legs c top ≠ []) (a : Γ.Flank)
    (p : ℝ × ℝ × ℝ) (hp : p ∈ box) (h : block a p ∈ (𝓡∂ (2 + 1)).boundary W.W) :
    p.1 = 1 ∧ ∃ b : Δ.Flank, ∀ v ∈ unitTile, block b (1, v) = block a (1, v) ∧
      block b (1, v) ∈ (𝓡∂ (2 + 1)).boundary W.W := by
  rw [hi] at h ⊢
  obtain ⟨m, e⟩ := h
  obtain ⟨h₁, c, κ, rfl⟩ := hΓ.exists_eq_flank hc hp e
  exact ⟨h₁, (u c, κ == (u c).2), fun v hv => ⟨(hΔ.block_eq c κ hv).trans (hΓ.block_eq c κ hv).symm,
    _, (hΔ.block_eq c κ hv).symm⟩⟩

/-- **Two thickenings of the same strips** by the blocks of two graphs, which agree on the
boundary. -/
theorem exists_thickenings (hΓ : Γ.IsTiled i tile t) (hΔ : Δ.IsTiled i tile u)
    (hi : (𝓡∂ (2 + 1)).boundary W.W = range i) (hc : ∀ c, ∃ top, Γ.legs c top ≠ [])
    (hc' : ∀ c, ∃ top, Δ.legs c top ≠ []) (hcore : Γ.core = Δ.core) :
    ∃ (T : Thickening W.W Γ.Flank) (T' : Thickening W.W Δ.Flank), T.block = block ∧
      T'.block = block ∧ T.exterior = Γ.exterior ∧ T'.exterior = Δ.exterior ∧
      LocallyConnectedSpace T.exterior ∧ LocallyConnectedSpace T'.exterior ∧ T.slits = T'.slits ∧
      T.Agree T' ((𝓡∂ (2 + 1)).boundary W.W) ∧
      (∀ t w, T.flow t w ∈ (𝓡∂ (2 + 1)).boundary W.W ↔ w ∈ (𝓡∂ (2 + 1)).boundary W.W) ∧
      (∀ (w : T.exterior) l, T.press (w, l) ∈ (𝓡∂ (2 + 1)).boundary W.W ↔
        (w : W.W) ∈ (𝓡∂ (2 + 1)).boundary W.W) ∧
      ∀ (w : T'.exterior) l, T'.press (w, l) ∈ (𝓡∂ (2 + 1)).boundary W.W ↔
        (w : W.W) ∈ (𝓡∂ (2 + 1)).boundary W.W := by
  have hid : ∀ w : W.W, Function.Injective (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) id w) := fun w => by
    rw [mfderiv_id]
    exact Function.injective_id
  obtain ⟨F, F', h₁, h₂, h₃, h₄, h₅⟩ := exists_flows_of_pointsOut Γ.isCompact_body.isClosed
    Δ.isCompact_body.isClosed (fun x hx => by
      obtain ⟨m, rfl⟩ := hi.subset hx
      exact ⟨tileVector i tile m, tileVector_apply_zero (fun m => hi.superset ⟨m, rfl⟩)
        hΓ.continuousOn m, hΓ.pointsOut contMDiff_id hid m, hΔ.pointsOut contMDiff_id hid m⟩)
    (fun x hx _ => (Γ.exists_pointsOut_body hx).imp fun v h => h.2)
    fun x hx _ => (Δ.exists_pointsOut_body hx).imp fun v h => h.2
  obtain ⟨h₆, h₇, h₈⟩ := Thickening.agree_of_ends (T := thickening hc F h₃)
    (T' := thickening hc' F' h₄) h₁ h₂ h₅ (hΓ.exists_block_eq hΔ hi hc) fun b p hp h => by
      obtain ⟨h₁, a, ha⟩ := hΔ.exists_block_eq hΓ hi hc' b p hp h
      exact ⟨h₁, a, fun v hv => ⟨(ha v hv).1, mem_of_eq_of_mem (ha v hv).1.symm (ha v hv).2⟩⟩
  refine ⟨_, _, rfl, rfl, exterior_thickening hc F h₃, exterior_thickening hc' F' h₄, ?_, ?_, hcore,
    h₆, h₁, h₇, h₈⟩
  · rw [exterior_thickening]
    exact Γ.locallyConnectedSpace_exterior
  · rw [exterior_thickening]
    exact Δ.locallyConnectedSpace_exterior

end FurtherTheory.GraphHQFT.RibbonGraph

end
