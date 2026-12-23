/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.FurtherTheory.GraphHQFT.Exterior.Flow
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Coordinates
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Thickening
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.HalfAtlas

/-!
# The strips of a ribbon graph as slits

The exterior of a thickened ribbon graph is the manifold cut open along the strips of the graph.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.nonempty_closing`: the strips can be closed.
-/

open Set Filter Topology AlgebraicTopology RibbonGraphB FieldTheoryResults.CutOpen
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold unitInterval

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

/-- The strips with their blocks and a flow out of them. -/
def thickening (hΓ : ∀ c, ∃ top, Γ.legs c top ≠ []) (F : Flow ℝ W.W)
    (hF : ∀ t < 0, ∀ w ∈ Γ.body, F t w ∈ interior Γ.body) : Thickening W.W Γ.Flank where
  block := block
  continuousOn := continuousOn_block
  injOn := injOn_block
  eq_of_eq hp hq h := (block_eq_block hp hq h).imp_right fun h => h.imp_right fun h u hu =>
    h _ hu.1 _ hu.2
  mem_interior_iff hp := by
    rw [iUnion_block hΓ]
    exact block_mem_interior_iff hp
  flow := F
  flow_mem := by rwa [iUnion_block hΓ]

theorem body_thickening (hΓ : ∀ c, ∃ top, Γ.legs c top ≠ []) (F : Flow ℝ W.W)
    (hF : ∀ t < 0, ∀ w ∈ Γ.body, F t w ∈ interior Γ.body) : (thickening hΓ F hF).body = Γ.body :=
  iUnion_block hΓ

theorem exterior_thickening (hΓ : ∀ c, ∃ top, Γ.legs c top ≠ []) (F : Flow ℝ W.W)
    (hF : ∀ t < 0, ∀ w ∈ Γ.body, F t w ∈ interior Γ.body) :
    (thickening hΓ F hF).exterior = Γ.exterior := by
  rw [Thickening.exterior, body_thickening, exterior]

variable (Γ) in
theorem locallyConnectedSpace_exterior : LocallyConnectedSpace Γ.exterior := by
  have : CompactSpace Γ.exterior := isCompact_iff_compactSpace.1 Γ.isClosed_exterior.isCompact
  obtain ⟨cs, -⟩ := Manifold3.exists_smoothStructure_halfSpace Γ.isTopologicalManifold_exterior
  have hc : Convex ℝ {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ v 0} :=
    convex_halfSpace_ge (f := fun v : EuclideanSpace ℝ (Fin 3) => v 0)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
  have := hc.locallyPathConnectedSpace
  have : LocallyConnectedSpace (EuclideanHalfSpace 3) :=
    inferInstanceAs (LocallyConnectedSpace {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ v 0})
  exact ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) Γ.exterior

variable (Γ) in
/-- **A closing of the strips** of a ribbon graph: the strips are slits of the exterior, and a
homotopy from the inclusion closes them. -/
structure Closing where
  /-- The homotopy. -/
  press : C(I × Γ.exterior, W.W)
  press_zero : ∀ e, press (0, e) = e
  isClosing : IsClosing (homotopySlice press 1) Γ.core
  press_mem_core_iff : ∀ e, press (1, e) ∈ Γ.core ↔ e.1 ∈ Γ.body
  press_sheet : ∀ (a : Γ.Flank), ∀ p ∈ stripBox,
    ∃ h, press (1, ⟨sheet a p, h⟩) = block a (p.1, 0, p.2)
  press_mem_body : ∀ t e, e.1 ∈ Γ.body → press (t, e) ∈ Γ.body
  press_of_mem_core : ∀ t e, e.1 ∈ Γ.core → press (t, e) = e
  press_notMem_support : ∀ t e, press (1, e) ∉ Γ.support → press (t, e) ∉ Γ.support
  /-- Points near a sheet go to its block. -/
  eventually_mem : ∀ e : Γ.exterior, e.1 ∈ Γ.body → e.1 ∉ Γ.core →
    ∀ᶠ e' in 𝓝 e, ∃ a : Γ.Flank, e.1 ∈ block a '' box ∧ press (1, e') ∈ block a '' box

/-- **The strips can be closed**, if every coupon has an arc. -/
theorem nonempty_closing (hΓ : ∀ c, ∃ top, Γ.legs c top ≠ []) : Nonempty Γ.Closing := by
  obtain ⟨F, -, h₂⟩ := Γ.exists_flow
  have hT := exterior_thickening hΓ F h₂
  have hloc := Γ.locallyConnectedSpace_exterior
  have hbody := body_thickening hΓ F h₂
  have hslits : (thickening hΓ F h₂).slits = Γ.core := rfl
  have hsupp : Γ.support ⊆ Γ.body := by
    rintro w (h | h) <;> obtain ⟨i, p, ⟨hs, ht, hz⟩, rfl⟩ := mem_iUnion.1 h
    · exact Γ.mem_body_iff.2 (Or.inl ⟨i, p, ⟨hs, ht, by rw [hz]; norm_num⟩, rfl⟩)
    · exact Γ.mem_body_iff.2 (Or.inr ⟨i, p, ⟨by rw [hs]; norm_num, ht, by rw [hz]; norm_num⟩, rfl⟩)
  set T := thickening hΓ F h₂
  let u : Γ.exterior ≃ₜ T.exterior := Homeomorph.setCongr hT.symm
  have hu : ∀ e, (u e : W.W) = e := fun e => rfl
  have : LocallyConnectedSpace T.exterior := hT ▸ hloc
  exact ⟨{
    press := T.press.comp ⟨fun x => (u x.2, x.1), by fun_prop⟩
    press_zero := fun e => Thickening.press_zero (u e)
    isClosing := T.isClosing_close.comp_homeomorph u
    press_mem_core_iff := fun e => hbody ▸ Thickening.close_mem_slits_iff (u e)
    press_sheet := fun a p hp => by
      have h : sheet a p ∈ T.exterior := Thickening.edge_notMem_interior a hp.1 hp.2
      exact ⟨hT ▸ h, Thickening.close_edge ⟨_, h⟩ a hp.1 hp.2 rfl⟩
    press_mem_body := fun t e he => hbody ▸ Thickening.press_mem_body (x := u e) (hbody.symm ▸ he) t
    press_of_mem_core := fun t e he => Thickening.press_of_mem_slits (x := u e) he t
    press_notMem_support := fun t e he => Thickening.press_notMem (x := u e)
      (fun s _ w _ hn hs => hn (hbody.symm ▸ hsupp hs)) (fun a s hs => block_mem_support a hs) he t
    eventually_mem := fun e he he' => u.continuous.continuousAt.eventually
      (Thickening.eventually_close (x := u e) (hbody.symm ▸ he) he') }⟩

end FurtherTheory.GraphHQFT.RibbonGraph

end
