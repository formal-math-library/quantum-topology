/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.ExchangedFactors
import Canon.Lemmas.KTheory.FHT.ProductComm

/-!
# Untwisted factors of exterior products

Untwisted classes commute with one another and leave an exterior product of twisted classes: the
product of `x s` and `y` and that of `x` and `y s` are the product of `x` and `y`, times `s`, up to
the order of the coordinates.

## Main results

* `KTheory.CompactOperatorBundle.isProduct_scalarPairing_pushOpen`: push-forwards.
* `KTheory.CompactOperatorBundle.isProduct_scalarPairing_swap`: untwisted factors commute.
* `KTheory.CompactOperatorBundle.Pairing.isProduct_pulled_right` and
  `KTheory.CompactOperatorBundle.Pairing.isProduct_pulled_left`: they leave a product.
-/

noncomputable section

open Topology

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section scalar

variable {G X Y Z V V' H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [T2Space Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] [T2Space Z]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V] [T2Space V]
  [TopologicalSpace V'] [MulAction G V'] [ContinuousSMul G V'] [T2Space V']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}
  {a : EquivariantMap G Y X} {b : EquivariantMap G Z X}

omit [T2Space Y] in
/-- Push-forwards take products with untwisted classes to such products. -/
theorem isProduct_scalarPairing_pushOpen (j : EquivariantMap G Y Z) (hab : ∀ y, b.1 (j.1 y) = a.1 y)
    (hj : IsOpenEmbedding j.1) {x : equivariantK0 (τ.pullback a).action}
    {t : equivariantK0 (trivialTwisting G V ℂ).action}
    {z : equivariantK0 (τ.pullback (compFst (V := V) a)).action}
    (h : (τ.scalarPairing a).IsProduct x t z) :
    (τ.scalarPairing b).IsProduct (τ.pushOpen a b j hab hj x) t
      (τ.pushOpen (compFst a) (compFst b) (j.prodMap ⟨.id V, fun _ _ => rfl⟩) (fun q => hab q.1)
        (hj.prodMap .id) z) := by
  have h₂ : IsBundleMap (trivialTwisting G V ℂ) (trivialTwisting G V ℂ) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have e := h.push (μ' := τ.scalarPairing b) (τ.isBundleMap_frameMap a b j hab) h₂
    (τ.isBundleMap_frameMap (compFst a) (compFst b) (j.prodMap ⟨.id V, fun _ _ => rfl⟩)
      fun q => hab q.1) hj .id (hj.prodMap .id) rfl rfl (fun _ _ => rfl) IsHomeomorph.id
    fun _ => rfl
  rwa [h₂.push_eq_self _ fun _ => rfl] at e

/-- **Untwisted factors commute.** -/
theorem isProduct_scalarPairing_swap {x : equivariantK0 (τ.pullback a).action}
    {t : equivariantK0 (trivialTwisting G V ℂ).action}
    {s : equivariantK0 (trivialTwisting G V' ℂ).action}
    {w : equivariantK0 (τ.pullback (compFst (V := V) a)).action}
    {w' : equivariantK0 (τ.pullback (compFst (V := V') a)).action}
    {z : equivariantK0 (τ.pullback (compFst (V := V') (compFst (V := V) a))).action}
    (hw : (τ.scalarPairing a).IsProduct x t w) (hw' : (τ.scalarPairing a).IsProduct x s w')
    (hz : (τ.scalarPairing (compFst (V := V) a)).IsProduct w s z) :
    (τ.scalarPairing (compFst (V := V') a)).IsProduct w' t
      (τ.pushOpen (compFst (V := V') (compFst (V := V) a)) (compFst (V := V) (compFst (V := V') a))
        (EquivariantMap.swapRight G Y V V') (fun _ => rfl)
        EquivariantMap.isHomeomorph_swapRight.isOpenEmbedding z) := by
  let c : EquivariantMap G (V × Y) (Y × V) := ⟨⟨Prod.swap, continuous_swap⟩, fun _ _ => rfl⟩
  let c' : EquivariantMap G (V × (Y × V')) ((Y × V') × V) :=
    ⟨⟨Prod.swap, continuous_swap⟩, fun _ _ => rfl⟩
  have h₁ : ((τ.scalarPairing (V := V) a).exchange (f' := c) fun _ _ => rfl).IsProduct t x w :=
    hw.comm (fun _ _ => rfl) rfl rfl
  have h₂ := hz.mapTarget (τ.isBundleMap_frameMap (compFst (V := V') (compFst (V := V) a))
    (compFst (V := V) (compFst (V := V') a)) (EquivariantMap.swapRight G Y V V') fun _ => rfl)
    (f' := EquivariantMap.swapRight G Y V V') (fun _ => rfl)
    EquivariantMap.isHomeomorph_swapRight.isOpenEmbedding EquivariantMap.isHomeomorph_swapRight
  have h₃ := Pairing.IsProduct.assoc
    (ν' := (τ.scalarPairing (V := V) (compFst (V := V') a)).exchange (f' := c') fun _ _ => rfl)
    ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    (Homeomorph.prodComm V (Y × V')).isHomeomorph h₁ hw' h₂
  exact h₃.comm (fun _ _ => rfl) rfl rfl

end scalar

namespace Pairing

variable {G X₁ X₂ X Y₁ Y₂ Y₂' Y Y' V H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y₁] [MulAction G Y₁] [ContinuousSMul G Y₁] [T2Space Y₁]
  [TopologicalSpace Y₂] [MulAction G Y₂] [ContinuousSMul G Y₂] [T2Space Y₂]
  [TopologicalSpace Y₂'] [MulAction G Y₂'] [ContinuousSMul G Y₂'] [T2Space Y₂']
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [T2Space Y]
  [TopologicalSpace Y'] [MulAction G Y'] [ContinuousSMul G Y'] [T2Space Y']
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V] [T2Space V]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X} {μ : Pairing τ₁ τ₂ τ f}
  {a₁ : EquivariantMap G Y₁ X₁} {a₂ : EquivariantMap G Y₂ X₂} {a₂' : EquivariantMap G Y₂' X₂}
  {a : EquivariantMap G Y X} {a' : EquivariantMap G Y' X} {g : EquivariantMap G (Y₁ × Y₂) Y}
  {g' : EquivariantMap G (Y₁ × Y₂') Y'}

omit [T2Space Y₁] in
/-- **An untwisted factor on the right leaves the product.** -/
theorem isProduct_pulled_right {h : ∀ q, a.1 (g.1 q) = f.1 (a₁.1 q.1, a₂.1 q.2)}
    {h' : ∀ q, a'.1 (g'.1 q) = f.1 (a₁.1 q.1, a₂'.1 q.2)}
    {x : equivariantK0 (τ₁.pullback a₁).action} {y : equivariantK0 (τ₂.pullback a₂).action}
    {z : equivariantK0 (τ.pullback a).action} {t : equivariantK0 (trivialTwisting G V ℂ).action}
    {y' : equivariantK0 (τ₂.pullback (compFst (V := V) a₂)).action}
    {z' : equivariantK0 (τ.pullback (compFst (V := V) a)).action}
    (hxy : (μ.pulled h).IsProduct x y z) (hy : (τ₂.scalarPairing a₂).IsProduct y t y')
    (hz : (τ.scalarPairing a).IsProduct z t z') (β : EquivariantMap G (Y₂ × V) Y₂')
    (hβ : IsHomeomorph β.1) (hβa : ∀ q, a₂'.1 (β.1 q) = a₂.1 q.1) (ρ : EquivariantMap G (Y × V) Y')
    (hρ : IsHomeomorph ρ.1) (hρa : ∀ q, a'.1 (ρ.1 q) = a.1 q.1) (hg' : IsHomeomorph g'.1)
    (hρβ : ∀ y₁ y₂ v, ρ.1 (g.1 (y₁, y₂), v) = g'.1 (y₁, β.1 (y₂, v))) :
    (μ.pulled h').IsProduct x (τ₂.pushOpen (compFst a₂) a₂' β hβa hβ.isOpenEmbedding y')
      (τ.pushOpen (compFst a) a' ρ hρa hρ.isOpenEmbedding z') := by
  have h₁ := hy.mapTarget (τ₂.isBundleMap_frameMap (compFst a₂) a₂' β hβa) (f' := β)
    (fun _ => rfl) hβ.isOpenEmbedding hβ
  have h₂ := hz.mapTarget (τ.isBundleMap_frameMap (compFst a) a' ρ hρa) (f' := ρ)
    (fun _ => rfl) hρ.isOpenEmbedding hρ
  exact IsProduct.assoc (ν' := μ.pulled h') ⟨fun p q r => Subtype.ext (Prod.ext (hρβ _ _ _) rfl),
    fun _ => rfl, fun _ => rfl, fun _ => (AlgHom.commutes μ.right _).symm⟩ hg' hxy h₁ h₂

omit [T2Space Y₂] in
/-- **An untwisted factor on the left leaves the product.** -/
theorem isProduct_pulled_left {Y₁' : Type*} [TopologicalSpace Y₁'] [MulAction G Y₁']
    [ContinuousSMul G Y₁'] [T2Space Y₁'] {a₁' : EquivariantMap G Y₁' X₁}
    {g' : EquivariantMap G (Y₁' × Y₂) Y'} {h : ∀ q, a.1 (g.1 q) = f.1 (a₁.1 q.1, a₂.1 q.2)}
    {h' : ∀ q, a'.1 (g'.1 q) = f.1 (a₁'.1 q.1, a₂.1 q.2)}
    {x : equivariantK0 (τ₁.pullback a₁).action} {y : equivariantK0 (τ₂.pullback a₂).action}
    {z : equivariantK0 (τ.pullback a).action} {t : equivariantK0 (trivialTwisting G V ℂ).action}
    {x' : equivariantK0 (τ₁.pullback (compFst (V := V) a₁)).action}
    {z' : equivariantK0 (τ.pullback (compFst (V := V) a)).action}
    (hxy : (μ.pulled h).IsProduct x y z) (hx : (τ₁.scalarPairing a₁).IsProduct x t x')
    (hz : (τ.scalarPairing a).IsProduct z t z') (α : EquivariantMap G (Y₁ × V) Y₁')
    (hα : IsHomeomorph α.1) (hαa : ∀ q, a₁'.1 (α.1 q) = a₁.1 q.1) (ρ : EquivariantMap G (Y × V) Y')
    (hρ : IsHomeomorph ρ.1) (hρa : ∀ q, a'.1 (ρ.1 q) = a.1 q.1) (hg' : IsHomeomorph g'.1)
    (hρα : ∀ y₁ y₂ v, ρ.1 (g.1 (y₁, y₂), v) = g'.1 (α.1 (y₁, v), y₂)) :
    (μ.pulled h').IsProduct (τ₁.pushOpen (compFst a₁) a₁' α hαa hα.isOpenEmbedding x') y
      (τ.pushOpen (compFst a) a' ρ hρa hρ.isOpenEmbedding z') := by
  let f₀ : EquivariantMap G (X₂ × X₁) X :=
    ⟨f.1.comp ⟨Prod.swap, continuous_swap⟩, fun k q => f.2 k (q.2, q.1)⟩
  let g₀ : EquivariantMap G (Y₂ × Y₁) Y :=
    ⟨g.1.comp ⟨Prod.swap, continuous_swap⟩, fun k q => g.2 k (q.2, q.1)⟩
  let g₀' : EquivariantMap G (Y₂ × Y₁') Y' :=
    ⟨g'.1.comp ⟨Prod.swap, continuous_swap⟩, fun k q => g'.2 k (q.2, q.1)⟩
  let μ₀ := μ.exchange (f' := f₀) fun _ _ => rfl
  have h₁ : (μ₀.pulled (g := g₀) fun q => h (q.2, q.1)).IsProduct y x z :=
    hxy.comm (fun _ _ => rfl) rfl rfl
  have h₂ := isProduct_pulled_right (h' := fun q => h' (q.2, q.1)) (g' := g₀') h₁ hx hz α hα hαa ρ
    hρ hρa (hg'.comp (Homeomorph.prodComm Y₂ Y₁').isHomeomorph) fun y₂ y₁ v => hρα y₁ y₂ v
  exact h₂.comm (fun _ _ => rfl) rfl rfl

end Pairing

end KTheory.CompactOperatorBundle
