/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.ClassPullback

/-!
# Products with pulled back classes

## Main results

* `KTheory.CompactOperatorBundle.Pairing.IsProduct.mapSource`: the product with the first factor
  pulled back.
-/

open Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X₁ X₂ X Y₁ H₁ H₂ H P₁ P₂ P Q₁ : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y₁] [MulAction G Y₁] [ContinuousSMul G Y₁]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q₁] [MulAction G Q₁]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {σ₁ : CompactOperatorBundle G Y₁ H₁ Q₁}
  {f : EquivariantMap G (X₁ × X₂) X} {g₁ : Y₁ → X₁} {F₁ : Q₁ → P₁}

/-- **The product with the first factor pulled back.** -/
theorem Pairing.IsProduct.mapSource {μ : Pairing τ₁ τ₂ τ f} {x y z}
    (h : μ.IsProduct x y z) (h₁ : IsBundleMap σ₁ τ₁ g₁ F₁) (hg₁ : IsProperMap g₁)
    {f' : EquivariantMap G (Y₁ × X₂) X} (hk : IsHomeomorph f'.1)
    (hf' : ∀ q, f'.1 q = f.1 (g₁ q.1, q.2)) :
    (μ.mapSource h₁ τ₂.isBundleMap_id hf').IsProduct
      (h₁.isBundleMapAlong_id.pullClass hg₁ continuous_id x) y z :=
  h.pullClass_eq (h₁ := h₁.isBundleMapAlong_id) (hg₁ := hg₁)
    (h₂ := τ₂.isBundleMap_id.isBundleMapAlong_id) (hg₂ := isProperMap_id)
    (h₀ := τ.isBundleMap_id.isBundleMapAlong_id) (hg := isProperMap_id)
    (hψ := continuous_id) hk rfl rfl
    (fun _ _ => rfl) rfl (pullClass_self _ _) (pullClass_self _ _)

end KTheory.CompactOperatorBundle
