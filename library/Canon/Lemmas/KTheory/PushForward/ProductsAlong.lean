/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.PointFramesPull

/-!
# Products of twistings for another group

A product of twistings may be read for another group that acts through a homomorphism, and pulled
back along maps to its factors.  The product of the pulled back classes is that of the classes,
pulled back.

## Main definitions

* `KTheory.CompactOperatorBundle.Pairing.along`: the product for the other group.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.IsProduct.pullClass`: products of classes.
-/

noncomputable section

open Topology

namespace KTheory.CompactOperatorBundle.Pairing

variable {G K X₁ X₂ X Y₁ Y₂ Y H₁ H₂ H P₁ P₂ P Q₁ Q₂ Q : Type*} [Group G] [TopologicalSpace G]
  [Group K] [TopologicalSpace K]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y₁] [MulAction K Y₁] [ContinuousSMul K Y₁]
  [TopologicalSpace Y₂] [MulAction K Y₂] [ContinuousSMul K Y₂]
  [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q₁] [MulAction K Q₁]
  [TopologicalSpace Q₂] [MulAction K Q₂] [TopologicalSpace Q] [MulAction K Q]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {σ₁ : CompactOperatorBundle K Y₁ H₁ Q₁}
  {σ₂ : CompactOperatorBundle K Y₂ H₂ Q₂} {σ : CompactOperatorBundle K Y H Q}
  {f : EquivariantMap G (X₁ × X₂) X} {g₁ : Y₁ → X₁} {F₁ : Q₁ → P₁} {g₂ : Y₂ → X₂} {F₂ : Q₂ → P₂}

/-- **A product of twistings for another group**, pulled back along maps to its factors. -/
def along (μ : Pairing τ₁ τ₂ τ f) {φ : K →ₜ* G} (h₁ : IsBundleMapAlong φ.toMonoidHom σ₁ τ₁ g₁ F₁)
    (h₂ : IsBundleMapAlong φ.toMonoidHom σ₂ τ₂ g₂ F₂) {f' : EquivariantMap K (Y₁ × Y₂) (Along φ X)}
    (h : ∀ q, (f'.1 q).out = f.1 (g₁ q.1, g₂ q.2)) : Pairing σ₁ σ₂ (τ.along φ) f' where
  tensor := μ.tensor
  inner_tensor := μ.inner_tensor
  dense_tensor := μ.dense_tensor
  left := μ.left
  left_tensor := μ.left_tensor
  right := μ.right
  right_tensor := μ.right_tensor
  frame p q := Along.mk φ (μ.frame (F₁ p) (F₂ q))
  continuous_frame := μ.continuous_frame.comp
    (h₁.continuous_map.prodMap h₂.continuous_map)
  proj_frame p q := (μ.proj_frame (F₁ p) (F₂ q)).trans ((congrArg f.1 (Prod.ext (h₁.proj_map p)
    (h₂.proj_map q))).trans (h (σ₁.proj p, σ₂.proj q)).symm)
  frame_smul k p q := (congrArg₂ μ.frame (h₁.map_smul k p) (h₂.map_smul k q)).trans
    (μ.frame_smul (φ k) (F₁ p) (F₂ q))
  frame_act_left p q u := by
    obtain ⟨w, hw, e⟩ := μ.frame_act_left (F₁ p) (F₂ q) u
    exact ⟨w, hw, (congrArg (μ.frame · (F₂ q)) (h₁.map_act p u)).trans e⟩
  frame_act_right p q v := by
    obtain ⟨w, hw, e⟩ := μ.frame_act_right (F₁ p) (F₂ q) v
    exact ⟨w, hw, (congrArg (μ.frame (F₁ p)) (h₂.map_act q v)).trans e⟩

/-- **The product of pulled back classes.** -/
theorem IsProduct.pullClass {μ : Pairing τ₁ τ₂ τ f} {x y z} (h : μ.IsProduct x y z) {ψ : K →* G}
    (hψ : Continuous ψ)
    (h₁ : IsBundleMapAlong ψ σ₁ τ₁ g₁ F₁) (hg₁ : IsProperMap g₁)
    (h₂ : IsBundleMapAlong ψ σ₂ τ₂ g₂ F₂) (hg₂ : IsProperMap g₂) {g : Y → X} {F : Q → P}
    (h₀ : IsBundleMapAlong ψ σ τ g F) (hg : IsProperMap g) {f' : EquivariantMap K (Y₁ × Y₂) Y}
    (hf' : IsHomeomorph f'.1) {μ' : Pairing σ₁ σ₂ σ f'} (hl : μ'.left = μ.left)
    (hr : μ'.right = μ.right) (hF : ∀ p q, F (μ'.frame p q) = μ.frame (F₁ p) (F₂ q)) :
    μ'.IsProduct (h₁.pullClass hg₁ hψ x) (h₂.pullClass hg₂ hψ y) (h₀.pullClass hg hψ z) :=
  IsProduct.restrict hψ (isPairingMap_of_comp hl hr hF (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
    hf' (h₁.pullSections_translate hg₁) (h₂.pullSections_translate hg₂)
    (h₀.pullSections_translate hg) h

/-- The product of pulled back classes, for classes equal to these. -/
theorem IsProduct.pullClass_eq {μ : Pairing τ₁ τ₂ τ f} {x y z} (h : μ.IsProduct x y z) {ψ : K →* G}
    {hψ : Continuous ψ}
    {h₁ : IsBundleMapAlong ψ σ₁ τ₁ g₁ F₁} {hg₁ : IsProperMap g₁}
    {h₂ : IsBundleMapAlong ψ σ₂ τ₂ g₂ F₂} {hg₂ : IsProperMap g₂} {g : Y → X} {F : Q → P}
    {h₀ : IsBundleMapAlong ψ σ τ g F} {hg : IsProperMap g} {f' : EquivariantMap K (Y₁ × Y₂) Y}
    (hf' : IsHomeomorph f'.1) {μ' : Pairing σ₁ σ₂ σ f'} (hl : μ'.left = μ.left)
    (hr : μ'.right = μ.right) (hF : ∀ p q, F (μ'.frame p q) = μ.frame (F₁ p) (F₂ q)) {x' y' z'}
    (hx : h₁.pullClass hg₁ hψ x = x') (hy : h₂.pullClass hg₂ hψ y = y')
    (hz : h₀.pullClass hg hψ z = z') : μ'.IsProduct x' y' z' := by
  subst hx hy hz
  exact h.pullClass hψ h₁ hg₁ h₂ hg₂ h₀ hg hf' hl hr hF

end KTheory.CompactOperatorBundle.Pairing
