/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.Exchange
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.FramesProduct
import Canon.Lemmas.FurtherProofs.PushForward.StablePush

/-!
# Exterior products of push-forwards in multiples

If two classes are push-forwards after multiplication with twistings of a point, so is their
exterior product.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.exists_multiple`: products of multiples of twistings.
* `KTheory.CompactOperatorBundle.IsStablePush.prod`: the exterior product.
-/

open Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

namespace Pairing

open EquivariantMap

variable {G X₁ X₂ X H P P₁ P₂ P₁' P₂' P' Q₁ Q₂ Q₀ : Type} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P₁] [MulAction G P₁]
  [TopologicalSpace P₂] [MulAction G P₂] [TopologicalSpace P₁'] [MulAction G P₁']
  [TopologicalSpace P₂'] [MulAction G P₂'] [TopologicalSpace P'] [MulAction G P']
  [TopologicalSpace Q₁] [MulAction G Q₁] [TopologicalSpace Q₂] [MulAction G Q₂]
  [TopologicalSpace Q₀] [MulAction G Q₀] {τ : CompactOperatorBundle G X H P}
  {τ₁ : CompactOperatorBundle G X₁ H P₁} {τ₂ : CompactOperatorBundle G X₂ H P₂}
  {τ₁' : CompactOperatorBundle G X₁ H P₁'} {τ₂' : CompactOperatorBundle G X₂ H P₂'}
  {τ' : CompactOperatorBundle G X H P'} {Y : Type} [TopologicalSpace Y] [Unique Y] [MulAction G Y]
  [ContinuousSMul G Y] {σ₁ : CompactOperatorBundle G Y H Q₁} {σ₂ : CompactOperatorBundle G Y H Q₂}
  {σ₀ : CompactOperatorBundle G Y H Q₀} {f : EquivariantMap G (X₁ × X₂) X}

/-- **The product of two multiples** by twistings of a point is a multiple of the product. -/
theorem exists_multiple (hf : IsHomeomorph f.1) (μ : Pairing τ₁ τ₂ τ f) (μ' : Pairing τ₁' τ₂' τ' f)
    (ν₁ : Pairing τ₁ σ₁ τ₁' EquivariantMap.fst) (ν₂ : Pairing τ₂ σ₂ τ₂' EquivariantMap.fst)
    (κ : Pairing σ₁ σ₂ σ₀ EquivariantMap.fst) :
    ∃ ν : Pairing τ σ₀ τ' EquivariantMap.fst, ∀ {z₁ z₂ z z₁' z₂' z' c₁ c₂ c},
      μ.IsProduct z₁ z₂ z → ν₁.IsProduct z₁ c₁ z₁' → ν₂.IsProduct z₂ c₂ z₂' →
        κ.IsProduct c₁ c₂ c → μ'.IsProduct z₁' z₂' z' → ν.IsProduct z c z' := by
  have hfst : ∀ {Z : Type} [TopologicalSpace Z] [MulAction G Z],
      IsHomeomorph (EquivariantMap.fst : EquivariantMap G (Z × Y) Z).1 := fun {Z} _ _ =>
    (Homeomorph.prodUnique Z Y).isHomeomorph
  obtain ⟨R, _, _, τ₃, ⟨ρ⟩⟩ := exists_pairing_of_tensor τ₁' τ₂ μ.inner_tensor μ.dense_tensor f hf
  obtain ⟨ν₃, h₃⟩ := exists_isAssociated
    (ν₂.exchange (f' := flip EquivariantMap.fst) fun _ _ => rfl)
    (μ'.exchange (f' := flip f) fun _ _ => rfl) (ρ.exchange (f' := flip f) fun _ _ => rfl)
    (g' := flip EquivariantMap.fst) (isHomeomorph_flip hf) fun _ _ _ => rfl
  obtain ⟨ν₄, h₄⟩ := exists_exchange ν₁ ρ μ (g' := EquivariantMap.fst) hfst hf hf hfst
    fun _ _ _ => rfl
  obtain ⟨ν, h₅⟩ := exists_isAssociated ν₄ (ν₃.exchange (f' := EquivariantMap.fst) fun _ _ => rfl) κ
    (g' := EquivariantMap.fst) hfst fun _ _ _ => rfl
  refine ⟨ν, fun hz h₁ h₂ hc hz' => ?_⟩
  obtain ⟨b, hb⟩ :=
    (ρ.existsUnique_isProduct hf h₁.augmentation_product hz.augmentation_right).exists
  have e₁ := IsProduct.assoc h₃ (isHomeomorph_flip hfst) (h₂.comm (fun _ _ => rfl) rfl rfl)
    (hb.comm (fun _ _ => rfl) rfl rfl) (hz'.comm (fun _ _ => rfl) rfl rfl)
  exact IsProduct.assoc h₅ hfst (h₄ h₁ hb hz) hc (e₁.comm (fun _ _ => rfl) rfl rfl)

end Pairing

variable {G V₁ V₂ X X₁ X₂ H P P₁ P₂ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace V₁] [MulAction G V₁] [ContinuousSMul G V₁]
  [TopologicalSpace V₂] [MulAction G V₂] [ContinuousSMul G V₂]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X₁] [T2Space X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [T2Space X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P₁] [MulAction G P₁]
  [TopologicalSpace P₂] [MulAction G P₂] {τ : CompactOperatorBundle G X H P}
  {τ₁ : CompactOperatorBundle G X₁ H P₁} {τ₂ : CompactOperatorBundle G X₂ H P₂}
  {f : EquivariantMap G (X₁ × X₂) X}

/-- **Exterior products of push-forwards in multiples.** -/
theorem IsStablePush.prod (hf : IsHomeomorph f.1) (μ : Pairing τ₁ τ₂ τ f)
    {J₁ : EquivariantMap G V₁ X₁} {hJ₁ : IsOpenEmbedding J₁.1} {J₂ : EquivariantMap G V₂ X₂}
    {hJ₂ : IsOpenEmbedding J₂.1} {J : EquivariantMap G (V₁ × V₂) X} (hJ : IsOpenEmbedding J.1)
    (h : ∀ v w, J.1 (v, w) = f.1 (J₁.1 v, J₂.1 w)) {u₁ u₂ u z₁ z₂ z}
    (hu : (trivialPairing G V₁ V₂).IsProduct u₁ u₂ u) (h₁ : τ₁.IsStablePush hJ₁ u₁ z₁)
    (h₂ : τ₂.IsStablePush hJ₂ u₂ z₂) (hz : μ.IsProduct z₁ z₂ z) : τ.IsStablePush hJ u z := by
  obtain ⟨Q₁, _, _, σ₁, c₁, R₁, _, _, τ₁', ν₁, D₁, z₁', hc₁, hz₁', hD₁⟩ := h₁
  obtain ⟨Q₂, _, _, σ₂, c₂, R₂, _, _, τ₂', ν₂, D₂, z₂', hc₂, hz₂', hD₂⟩ := h₂
  have he : IsHomeomorph (EquivariantMap.fst : EquivariantMap G
      (WithTrivialAction G PUnit.{1} × WithTrivialAction G PUnit.{1}) _).1 :=
    (Homeomorph.prodUnique _ _).isHomeomorph
  obtain ⟨Q, _, _, σ, ⟨κ⟩⟩ := exists_pairing_of_tensor σ₁ σ₂ μ.inner_tensor μ.dense_tensor
    EquivariantMap.fst he
  obtain ⟨R, _, _, τ', ⟨μ'⟩⟩ := exists_pairing_of_tensor τ₁' τ₂' μ.inner_tensor μ.dense_tensor f hf
  obtain ⟨ν, hν⟩ := Pairing.exists_multiple hf μ μ' ν₁ ν₂ κ
  obtain ⟨c, hc, hc₀⟩ := κ.exists_isProduct_one he hc₁ hc₂
  obtain ⟨z', hz'⟩ := (μ'.existsUnique_isProduct hf hz₁'.augmentation_product
    hz₂'.augmentation_product).exists
  obtain ⟨D, hD⟩ := PointFrames.exists_prod hf μ' hJ₁ hJ₂ hJ h D₁ D₂
  exact ⟨Q, _, _, σ, c, R, _, _, τ', ν, D, z', hc₀, hν hz hz₁' hz₂' hc hz',
    hD hu hD₁ hD₂ hz'⟩

end KTheory.CompactOperatorBundle
