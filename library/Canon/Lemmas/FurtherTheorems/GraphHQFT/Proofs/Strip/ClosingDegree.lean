/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Exists
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Closing

/-!
# Degrees of paths and cycles when the strips of a graph are closed

The exterior of a thickened graph is pressed to the complement of the graph until its strips are
closed.  The degrees of paths change by those of the tracks of their ends.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.Closing.shift`: the degrees of the tracks.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.Closing.deg_eq`: the degrees of paths.
* `FurtherTheory.GraphHQFT.RibbonGraph.Closing.isLocalCycleAt`: cycles represent the orientation.
-/

open Set Function RibbonGraphB AlgebraicTopology DefectTQFT DefectTQFT.SurgeryHQFT
open scoped Manifold unitInterval

universe w'

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {G : Type w'} [Group G]

/-- The path of a point that is pressed off the graph. -/
def Closing.track (K : Γ.Closing) (e : Γ.exterior) (h : K.press (1, e) ∉ Γ.support) :
    Path (⟨e, K.press_zero e ▸ K.press_notMem_support 0 e h⟩ : ↥Γ.supportᶜ)
      ⟨K.press (1, e), h⟩ where
  toFun t := ⟨K.press (t, e), K.press_notMem_support t e h⟩
  continuous_toFun := (K.press.continuous.comp (Continuous.prodMk_left e)).subtype_mk _
  source' := Subtype.ext (K.press_zero e)
  target' := rfl

open scoped Classical in
/-- The degrees of these paths. -/
def Closing.shift (K : Γ.Closing) (D : PathDegree ↥Γ.supportᶜ G) (e : Γ.exterior) : G :=
  if h : K.press (1, e) ∉ Γ.support then D.deg (K.track e h) else 1

/-- The degree of a pressed path. -/
theorem Closing.deg_eq (K : Γ.Closing) (D : PathDegree ↥Γ.supportᶜ G) {a b : Γ.exterior}
    (p : Path a b) (hp : ∀ s, K.press (1, p s) ∉ Γ.support) {v v' w w' : ↥Γ.supportᶜ}
    (q : Path v v') (hq : ∀ s, (q s : W.W) = p s) (δ : Path w w')
    (hδ : ∀ s, (δ s : W.W) = K.press (1, p s)) :
    D.deg δ = (K.shift D a)⁻¹ * D.deg q * K.shift D b := by
  let f₀ : C(I, ↥Γ.supportᶜ) := ⟨fun s => ⟨p s, hq s ▸ (q s).2⟩, by fun_prop⟩
  let f₁ : C(I, ↥Γ.supportᶜ) := ⟨fun s => ⟨K.press (1, p s), hp s⟩, by fun_prop⟩
  let H : f₀.Homotopy f₁ :=
    { toFun := fun z => ⟨K.press (z.1, p z.2), K.press_notMem_support _ _ (hp _)⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun s => Subtype.ext (K.press_zero _)
      map_one_left := fun s => rfl }
  let i : Path (0 : I) 1 := ⟨.id I, rfl, rfl⟩
  have h := D.deg_congr (Path.Homotopic.map_trans_evalAt H i)
  have h₀ : K.shift D a = D.deg (H.evalAt 0) := by
    rw [Closing.shift, dif_pos (by simpa using hp 0)]
    exact D.deg_eq_of_apply_eq _ _ fun s =>
      Subtype.ext (congrArg (fun e => K.press (s, e)) p.source.symm)
  have h₁ : K.shift D b = D.deg (H.evalAt 1) := by
    rw [Closing.shift, dif_pos (by simpa using hp 1)]
    exact D.deg_eq_of_apply_eq _ _ fun s =>
      Subtype.ext (congrArg (fun e => K.press (s, e)) p.target.symm)
  rw [D.deg_trans, D.deg_trans, ← h₀, ← h₁] at h
  rw [D.deg_eq_of_apply_eq q (i.map f₀.continuous) fun s => Subtype.ext (hq s),
    D.deg_eq_of_apply_eq δ (i.map f₁.continuous) fun s => Subtype.ext (hδ s), mul_assoc, h,
    inv_mul_cancel_left]

/-- Points of the strips are not moved. -/
theorem Closing.shift_eq_one (K : Γ.Closing) (D : PathDegree ↥Γ.supportᶜ G) {e : Γ.exterior}
    (he : e.1 ∈ Γ.core) : K.shift D e = 1 := by
  unfold Closing.shift
  split_ifs with h
  · rfl
  · rw [← D.deg_refl ⟨e, K.press_of_mem_core 1 e he ▸ h⟩]
    exact D.deg_eq_of_apply_eq _ _ fun s => Subtype.ext (K.press_of_mem_core s e he)

/-- Cycles in the exterior represent the orientation if they do so when the strips are closed. -/
theorem Closing.isLocalCycleAt (K : Γ.Closing) {o : Manifold.Orientation (𝓡∂ (2 + 1)) W.W}
    {c : singularChain Γ.exterior 3}
    (hc : singularChainBoundary Γ.exterior 3 c ∈ singularChainsIn Γ.exterior {e | e.1 ∈ Γ.body} 2)
    {w : W.W} (hw : w ∉ Γ.body)
    (h : Manifold.IsLocalCycleAt o (singularChainPush 3 (homotopySlice K.press 1) c) w) :
    Manifold.IsLocalCycleAt o (singularChainPush 3 ⟨Subtype.val, continuous_subtype_val⟩ c) w := by
  rw [show (⟨Subtype.val, continuous_subtype_val⟩ : C(Γ.exterior, W.W)) = homotopySlice K.press 0
    from ContinuousMap.ext fun e => (K.press_zero e).symm]
  refine h.of_homologousRel ⟨-prismOperator K.press 3 c, _, Submodule.neg_mem _
    (prismOperator_mem_singularChainsIn K.press 2 (T := {w}ᶜ) (fun e he t h => hw ?_) hc), ?_⟩
  · exact mem_of_eq_of_mem (Eq.symm h) (K.press_mem_body t e he)
  · rw [map_neg, singularChainBoundary_prismOperator_succ]
    abel

end FurtherTheory.GraphHQFT.RibbonGraph

end
