/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.Exchange

/-!
# Products of four twistings

In a product of four twistings, bracketed in pairs, the two factors in the middle may be exchanged.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.exists_middleExchange`: the exchange, with products of
  classes.
-/

open Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

namespace Pairing

open EquivariantMap

variable {G X₁ X₂ X X₁' X₂' X' Y₁ Y₂ Y₀ H₁ H₂ H K₁ K₂ K₀ H₁' H₂' H' : Type}
  {P P₁ P₂ P₁' P₂' P' Q₁ Q₂ Q₀ : Type} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [TopologicalSpace X₁'] [MulAction G X₁'] [ContinuousSMul G X₁']
  [TopologicalSpace X₂'] [MulAction G X₂'] [ContinuousSMul G X₂']
  [TopologicalSpace Y₁] [MulAction G Y₁] [ContinuousSMul G Y₁]
  [TopologicalSpace Y₂] [MulAction G Y₂] [ContinuousSMul G Y₂]
  [TopologicalSpace Y₀] [MulAction G Y₀] [ContinuousSMul G Y₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁] [Nontrivial K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂] [Nontrivial K₂]
  [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀] [Nontrivial K₀]
  [NormedAddCommGroup H₁'] [InnerProductSpace ℂ H₁'] [CompleteSpace H₁'] [Nontrivial H₁']
  [NormedAddCommGroup H₂'] [InnerProductSpace ℂ H₂'] [CompleteSpace H₂'] [Nontrivial H₂']
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H']
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P₁] [MulAction G P₁]
  [TopologicalSpace P₂] [MulAction G P₂] [TopologicalSpace P₁'] [MulAction G P₁']
  [TopologicalSpace P₂'] [MulAction G P₂'] [TopologicalSpace P'] [MulAction G P']
  [TopologicalSpace Q₁] [MulAction G Q₁] [TopologicalSpace Q₂] [MulAction G Q₂]
  [TopologicalSpace Q₀] [MulAction G Q₀] {τ : CompactOperatorBundle G X H P}
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ₁' : CompactOperatorBundle G X₁' H₁' P₁'} {τ₂' : CompactOperatorBundle G X₂' H₂' P₂'}
  {τ' : CompactOperatorBundle G X' H' P'}
  {σ₁ : CompactOperatorBundle G Y₁ K₁ Q₁} {σ₂ : CompactOperatorBundle G Y₂ K₂ Q₂}
  {σ₀ : CompactOperatorBundle G Y₀ K₀ Q₀} {f : EquivariantMap G (X₁ × X₂) X}
  {f' : EquivariantMap G (X₁' × X₂') X'} {g₁ : EquivariantMap G (X₁ × Y₁) X₁'}
  {g₂ : EquivariantMap G (X₂ × Y₂) X₂'} {k : EquivariantMap G (Y₁ × Y₂) Y₀}
  {g : EquivariantMap G (X × Y₀) X'}

/-- **The exchange of the middle factors** of a product of four twistings. -/
theorem exists_middleExchange (hf : IsHomeomorph f.1) (hf' : IsHomeomorph f'.1)
    (hg₁ : IsHomeomorph g₁.1) (hg₂ : IsHomeomorph g₂.1) (hk : IsHomeomorph k.1)
    (hg : IsHomeomorph g.1) (h : ∀ x₁ x₂ y₁ y₂, g.1 (f.1 (x₁, x₂), k.1 (y₁, y₂)) =
      f'.1 (g₁.1 (x₁, y₁), g₂.1 (x₂, y₂))) (μ : Pairing τ₁ τ₂ τ f) (μ' : Pairing τ₁' τ₂' τ' f')
    (ν₁ : Pairing τ₁ σ₁ τ₁' g₁) (ν₂ : Pairing τ₂ σ₂ τ₂' g₂) (κ : Pairing σ₁ σ₂ σ₀ k) :
    ∃ ν : Pairing τ σ₀ τ' g, ∀ {z₁ z₂ z z₁' z₂' z' c₁ c₂ c},
      μ.IsProduct z₁ z₂ z → ν₁.IsProduct z₁ c₁ z₁' →
      ν₂.IsProduct z₂ c₂ z₂' → κ.IsProduct c₁ c₂ c → μ'.IsProduct z₁' z₂' z' →
        ν.IsProduct z c z' := by
  obtain ⟨K, _, _, _, _, T, hT, hd⟩ := exists_tensorSpace H₁' H₂
  let e : EquivariantMap G (X₁' × X₂) (X₁' × X₂) := ⟨ContinuousMap.id _, fun _ _ => rfl⟩
  have he : IsHomeomorph e.1 := IsHomeomorph.id
  obtain ⟨R, _, _, τ₃, ⟨ρ⟩⟩ := exists_pairing_of_tensor τ₁' τ₂ hT hd e he
  let a : EquivariantMap G ((X₁' × X₂) × Y₂) X' :=
    ⟨⟨fun q => f'.1 (q.1.1, g₂.1 (q.1.2, q.2)), by fun_prop⟩, fun u q =>
      (congrArg (fun t => f'.1 (u • q.1.1, t)) (g₂.2 u (q.1.2, q.2))).trans
        (f'.2 u (q.1.1, g₂.1 (q.1.2, q.2)))⟩
  have ha : IsHomeomorph a.1 := (hf'.comp (IsHomeomorph.id.prodMap hg₂)).comp
    (Homeomorph.prodAssoc X₁' X₂ Y₂).isHomeomorph
  let i := hf.homeomorph f.1
  have hi : ∀ (u : G) x, i.symm (u • x) = u • i.symm x := fun u x => i.injective <| by
    rw [i.apply_symm_apply]
    exact (congrArg (u • ·) (i.apply_symm_apply x).symm).trans (f.2 u (i.symm x)).symm
  have hi' : ∀ q, i.symm (f.1 q) = q := i.symm_apply_apply
  let b : EquivariantMap G (X × Y₁) (X₁' × X₂) :=
    ⟨⟨fun q => (g₁.1 ((i.symm q.1).1, q.2), (i.symm q.1).2), by fun_prop⟩, fun u q => by
      change (g₁.1 ((i.symm (u • q.1)).1, u • q.2), (i.symm (u • q.1)).2) = _
      rw [hi]
      exact Prod.ext (g₁.2 u ((i.symm q.1).1, q.2)) rfl⟩
  have hb : IsHomeomorph b.1 := by
    have h := ((hg₁.prodMap (IsHomeomorph.id (X := X₂))).comp
      ((Homeomorph.prodAssoc X₁ Y₁ X₂).symm.isHomeomorph)).comp
      ((IsHomeomorph.id (X := X₁)).prodMap (Homeomorph.prodComm X₂ Y₁).isHomeomorph)
    exact (h.comp (Homeomorph.prodAssoc X₁ X₂ Y₁).isHomeomorph).comp
      (i.symm.isHomeomorph.prodMap IsHomeomorph.id)
  obtain ⟨ν₃, h₃⟩ := exists_isAssociated (ν₂.exchange (f' := flip g₂) fun _ _ => rfl)
    (μ'.exchange (f' := flip f') fun _ _ => rfl) (ρ.exchange (f' := flip e) fun _ _ => rfl)
    (g' := flip a) (isHomeomorph_flip he) fun _ _ _ => rfl
  obtain ⟨ν₄, h₄⟩ := exists_exchange ν₁ ρ μ (g' := b) hg₁ he hf hb fun x₁ x₂ y => by
    change (g₁.1 ((i.symm (f.1 (x₁, y))).1, x₂), (i.symm (f.1 (x₁, y))).2) = _
    rw [hi']
    rfl
  obtain ⟨ν, h₅⟩ := exists_isAssociated ν₄ (ν₃.exchange (f' := a) fun _ _ => rfl) κ (g' := g) hk
    fun x y₁ y₂ => by
      obtain ⟨q, rfl⟩ := hf.surjective x
      refine (h q.1 q.2 y₁ y₂).trans ?_
      change _ = f'.1 (g₁.1 ((i.symm (f.1 q)).1, y₁), g₂.1 ((i.symm (f.1 q)).2, y₂))
      rw [hi']
  refine ⟨ν, fun hz h₁ h₂ hc hz' => ?_⟩
  obtain ⟨w, hw⟩ :=
    (ρ.existsUnique_isProduct he h₁.augmentation_product hz.augmentation_right).exists
  have e₁ := IsProduct.assoc h₃ (isHomeomorph_flip ha) (h₂.comm (fun _ _ => rfl) rfl rfl)
    (hw.comm (fun _ _ => rfl) rfl rfl) (hz'.comm (fun _ _ => rfl) rfl rfl)
  exact IsProduct.assoc h₅ hg (h₄ h₁ hw hz) hc (e₁.comm (fun _ _ => rfl) rfl rfl)

end Pairing

end KTheory.CompactOperatorBundle
