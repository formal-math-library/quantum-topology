/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Pontryagin.UntwistedFactors

/-!
# Push-forwards of products are stable

Let `j` be an open embedding of `Y₁ × Y₂ × M`, along which the products of classes on `Y₁` and `Y₂`
with a class on `M` are pushed forward.  If the classes are multiplied by untwisted ones before, the
push-forward is multiplied by these.

## Main results

* `KTheory.CompactOperatorBundle.isProduct_pulled_both`: untwisted factors leave a product.
* `KTheory.CompactOperatorBundle.pushOpen_eq_pushOpen_of_isProduct`: push-forwards of products.
-/

noncomputable section

open Topology

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section stability

variable {G X₁ X₂ X Y₁ Y₂ Y₁' Y₂' Z Z' M E F H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y₁] [MulAction G Y₁] [ContinuousSMul G Y₁] [T2Space Y₁]
  [TopologicalSpace Y₂] [MulAction G Y₂] [ContinuousSMul G Y₂] [T2Space Y₂]
  [TopologicalSpace Y₁'] [MulAction G Y₁'] [ContinuousSMul G Y₁'] [T2Space Y₁']
  [TopologicalSpace Y₂'] [MulAction G Y₂'] [ContinuousSMul G Y₂'] [T2Space Y₂']
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] [T2Space Z]
  [TopologicalSpace Z'] [MulAction G Z'] [ContinuousSMul G Z'] [T2Space Z']
  [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M] [T2Space M]
  [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E] [T2Space E]
  [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] [T2Space F]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X} {μ : Pairing τ₁ τ₂ τ f}
  {a₁ : EquivariantMap G Y₁ X₁} {a₂ : EquivariantMap G Y₂ X₂} {a₁' : EquivariantMap G Y₁' X₁}
  {a₂' : EquivariantMap G Y₂' X₂} {b : EquivariantMap G (Y₁ × Y₂) X}
  {b' : EquivariantMap G (Y₁' × Y₂') X} {c : EquivariantMap G Z X} {c' : EquivariantMap G Z' X}

/-- **Untwisted factors leave the product:** the product of `x s` and `y t` is that of `x` and `y`,
times `t` and `s`, up to the order of the coordinates. -/
theorem isProduct_pulled_both {hb : ∀ q, b.1 q = f.1 (a₁.1 q.1, a₂.1 q.2)}
    {hb' : ∀ q, b'.1 q = f.1 (a₁'.1 q.1, a₂'.1 q.2)}
    {x : equivariantK0 (τ₁.pullback a₁).action} {y : equivariantK0 (τ₂.pullback a₂).action}
    {s : equivariantK0 (trivialTwisting G E ℂ).action}
    {t : equivariantK0 (trivialTwisting G F ℂ).action} {x₁ y₁ p p₁ p₂}
    (hp : (μ.pulled (g := ⟨.id (Y₁ × Y₂), fun _ _ => rfl⟩) hb).IsProduct x y p)
    (hx : (τ₁.scalarPairing a₁).IsProduct x s x₁) (hy : (τ₂.scalarPairing a₂).IsProduct y t y₁)
    (hp₁ : (τ.scalarPairing b).IsProduct p t p₁)
    (hp₂ : (τ.scalarPairing (compFst (V := F) b)).IsProduct p₁ s p₂)
    {α : EquivariantMap G (Y₁ × E) Y₁'} {hα : IsHomeomorph α.1}
    {hαa : ∀ q, a₁'.1 (α.1 q) = a₁.1 q.1} {β : EquivariantMap G (Y₂ × F) Y₂'}
    {hβ : IsHomeomorph β.1} {hβa : ∀ q, a₂'.1 (β.1 q) = a₂.1 q.1}
    {r : EquivariantMap G (((Y₁ × Y₂) × F) × E) (Y₁' × Y₂')} (hr : IsOpenEmbedding r.1)
    (h : ∀ q, r.1 q = (α.1 (q.1.1.1, q.2), β.1 (q.1.1.2, q.1.2)))
    (hrb : ∀ q, b'.1 (r.1 q) = b.1 q.1.1) :
    (μ.pulled (g := ⟨.id (Y₁' × Y₂'), fun _ _ => rfl⟩) hb').IsProduct
      (τ₁.pushOpen (compFst a₁) a₁' α hαa hα.isOpenEmbedding x₁)
      (τ₂.pushOpen (compFst a₂) a₂' β hβa hβ.isOpenEmbedding y₁)
      (τ.pushOpen (compFst (V := E) (compFst (V := F) b)) b' r hrb hr p₂) := by
  let iE : EquivariantMap G E E := ⟨.id E, fun _ _ => rfl⟩
  let b₁ : EquivariantMap G (Y₁ × Y₂') X :=
    ⟨⟨fun q => f.1 (a₁.1 q.1, a₂'.1 q.2), by fun_prop⟩, fun g q =>
      (congrArg f.1 (Prod.ext (a₁.2 g q.1) (a₂'.2 g q.2))).trans (f.2 g _)⟩
  let ρ : EquivariantMap G ((Y₁ × Y₂) × F) (Y₁ × Y₂') :=
    ⟨⟨fun q => (q.1.1, β.1 (q.1.2, q.2)), by fun_prop⟩, fun g q =>
      Prod.ext rfl (β.2 g (q.1.2, q.2))⟩
  let l : EquivariantMap G ((Y₁ × Y₂') × E) (Y₁' × Y₂') :=
    ⟨⟨fun q => (α.1 (q.1.1, q.2), q.1.2), by fun_prop⟩, fun g q =>
      Prod.ext (α.2 g (q.1.1, q.2)) rfl⟩
  have hρ : IsHomeomorph ρ.1 :=
    (IsHomeomorph.id.prodMap hβ).comp (Homeomorph.prodAssoc Y₁ Y₂ F).isHomeomorph
  have hl : IsHomeomorph l.1 :=
    (hα.prodMap IsHomeomorph.id).comp (EquivariantMap.isHomeomorph_swapRight (G := G))
  have hρb : ∀ q, b₁.1 (ρ.1 q) = b.1 q.1 := fun q =>
    (congrArg (fun z => f.1 (a₁.1 q.1.1, z)) (hβa (q.1.2, q.2))).trans (hb q.1).symm
  have hlb : ∀ q, b'.1 (l.1 q) = b₁.1 q.1 := fun q =>
    (hb' _).trans (congrArg (fun z => f.1 (z, a₂'.1 q.1.2)) (hαa (q.1.1, q.2)))
  have h₁ := Pairing.isProduct_pulled_right (h' := fun _ => rfl)
    (g' := (⟨.id (Y₁ × Y₂'), fun _ _ => rfl⟩ : EquivariantMap G (Y₁ × Y₂') (Y₁ × Y₂'))) (a' := b₁)
    hp hy hp₁ β hβ hβa ρ hρ hρb IsHomeomorph.id fun _ _ _ => rfl
  have h₂ := isProduct_scalarPairing_pushOpen ρ hρb hρ.isOpenEmbedding hp₂
  have h₃ := Pairing.isProduct_pulled_left (h' := hb')
    (g' := (⟨.id (Y₁' × Y₂'), fun _ _ => rfl⟩ : EquivariantMap G (Y₁' × Y₂') (Y₁' × Y₂')))
    h₁ hx h₂ α hα hαa l hl hlb IsHomeomorph.id fun _ _ _ => rfl
  rwa [τ.pushOpen_pushOpen (compFst (V := E) (compFst (V := F) b)) (compFst (V := E) b₁) b'
    (ρ.prodMap iE) l (fun q => hρb q.1) hlb (hρ.isOpenEmbedding.prodMap .id) hl.isOpenEmbedding r h
    hrb hr p₂] at h₃

omit [T2Space Y₁] [T2Space Y₂] in
/-- An untwisted factor may come last. -/
theorem isProduct_scalarPairing_last {u : equivariantK0 (trivialTwisting G M ℂ).action}
    {s : equivariantK0 (trivialTwisting G E ℂ).action}
    {t : equivariantK0 (trivialTwisting G F ℂ).action} {a : EquivariantMap G Z X} {p w w₁ w₂ p₁ p₂}
    (hw : (τ.scalarPairing a).IsProduct p u w)
    (hw₁ : (τ.scalarPairing (compFst (V := M) a)).IsProduct w t w₁)
    (hw₂ : (τ.scalarPairing (compFst (V := F) (compFst (V := M) a))).IsProduct w₁ s w₂)
    (hp₁ : (τ.scalarPairing a).IsProduct p t p₁)
    (hp₂ : (τ.scalarPairing (compFst (V := F) a)).IsProduct p₁ s p₂)
    {r : EquivariantMap G (((Z × M) × F) × E) (((Z × F) × E) × M)} (hr : IsOpenEmbedding r.1)
    (h : ∀ q, r.1 q = (((q.1.1.1, q.1.2), q.2), q.1.1.2)) :
    (τ.scalarPairing (compFst (V := E) (compFst (V := F) a))).IsProduct p₂ u
      (τ.pushOpen (compFst (V := E) (compFst (V := F) (compFst (V := M) a)))
        (compFst (V := M) (compFst (V := E) (compFst (V := F) a))) r
        (fun q => congrArg (fun z => a.1 z.1.1.1) (h q)) hr w₂) := by
  have h₁ := isProduct_scalarPairing_swap hw hp₁ hw₁
  have h₂ := isProduct_scalarPairing_pushOpen (EquivariantMap.swapRight G Z M F)
    (b := compFst (V := M) (compFst (V := F) a)) (fun _ => rfl)
    EquivariantMap.isHomeomorph_swapRight.isOpenEmbedding hw₂
  have h₃ := isProduct_scalarPairing_swap h₁ hp₂ h₂
  rwa [τ.pushOpen_pushOpen (compFst (V := E) (compFst (V := F) (compFst (V := M) a)))
    (compFst (V := E) (compFst (V := M) (compFst (V := F) a)))
    (compFst (V := M) (compFst (V := E) (compFst (V := F) a)))
    ((EquivariantMap.swapRight G Z M F).prodMap (⟨.id E, fun _ _ => rfl⟩ : EquivariantMap G E E))
    (EquivariantMap.swapRight G (Z × F) M E) (fun _ => rfl) (fun _ => rfl)
    ((EquivariantMap.isHomeomorph_swapRight (G := G)).isOpenEmbedding.prodMap .id)
    (EquivariantMap.isHomeomorph_swapRight (G := G)).isOpenEmbedding r h _ hr w₂] at h₃

/-- **Push-forwards of products are stable.**  Let `w` be the product of `x` and `y` with a class `u`,
and `w'` that of `x s` and `y t` with `u`.  The push-forward of `w'` along `j'` is that of `w` along
`j`, times `t` and `s`, if the map `k` moves the coordinates correspondingly. -/
theorem pushOpen_eq_pushOpen_of_isProduct
    {hb : ∀ q, b.1 q = f.1 (a₁.1 q.1, a₂.1 q.2)} {hb' : ∀ q, b'.1 q = f.1 (a₁'.1 q.1, a₂'.1 q.2)}
    {x : equivariantK0 (τ₁.pullback a₁).action} {y : equivariantK0 (τ₂.pullback a₂).action}
    {u : equivariantK0 (trivialTwisting G M ℂ).action}
    {s : equivariantK0 (trivialTwisting G E ℂ).action}
    {t : equivariantK0 (trivialTwisting G F ℂ).action} {p w x₁ y₁ z₁ z₂ p' w'}
    (hp : (μ.pulled (g := ⟨.id (Y₁ × Y₂), fun _ _ => rfl⟩) hb).IsProduct x y p)
    (hw : (τ.scalarPairing b).IsProduct p u w)
    {j : EquivariantMap G ((Y₁ × Y₂) × M) Z} {hjc : ∀ q, c.1 (j.1 q) = b.1 q.1}
    {hj : IsOpenEmbedding j.1}
    (hx : (τ₁.scalarPairing a₁).IsProduct x s x₁) (hy : (τ₂.scalarPairing a₂).IsProduct y t y₁)
    (hz₁ : (τ.scalarPairing c).IsProduct (τ.pushOpen (compFst b) c j hjc hj w) t z₁)
    (hz₂ : (τ.scalarPairing (compFst (V := F) c)).IsProduct z₁ s z₂)
    {α : EquivariantMap G (Y₁ × E) Y₁'} {hα : IsHomeomorph α.1}
    {hαa : ∀ q, a₁'.1 (α.1 q) = a₁.1 q.1} {β : EquivariantMap G (Y₂ × F) Y₂'}
    {hβ : IsHomeomorph β.1} {hβa : ∀ q, a₂'.1 (β.1 q) = a₂.1 q.1}
    (hp' : (μ.pulled (g := ⟨.id (Y₁' × Y₂'), fun _ _ => rfl⟩) hb').IsProduct
      (τ₁.pushOpen (compFst a₁) a₁' α hαa hα.isOpenEmbedding x₁)
      (τ₂.pushOpen (compFst a₂) a₂' β hβa hβ.isOpenEmbedding y₁) p')
    (hw' : (τ.scalarPairing b').IsProduct p' u w')
    {j' : EquivariantMap G ((Y₁' × Y₂') × M) Z'} {hjc' : ∀ q, c'.1 (j'.1 q) = b'.1 q.1}
    {hj' : IsOpenEmbedding j'.1} {k : EquivariantMap G ((Z × F) × E) Z'}
    {hkc : ∀ q, c'.1 (k.1 q) = c.1 q.1.1} {hk : IsOpenEmbedding k.1}
    (h : ∀ q₁ q₂ m e v, k.1 ((j.1 ((q₁, q₂), m), v), e) = j'.1 ((α.1 (q₁, e), β.1 (q₂, v)), m)) :
    τ.pushOpen (compFst b') c' j' hjc' hj' w' =
      τ.pushOpen (compFst (V := E) (compFst (V := F) c)) c' k hkc hk z₂ := by
  obtain ⟨p₁, hp₁⟩ := ((τ.scalarPairing (V := F) b).existsUnique_isProduct IsHomeomorph.id
    hp.augmentation_product hy.augmentation_right).exists
  obtain ⟨p₂, hp₂⟩ := ((τ.scalarPairing (V := E) (compFst (V := F) b)).existsUnique_isProduct
    IsHomeomorph.id hp₁.augmentation_product hx.augmentation_right).exists
  obtain ⟨w₁, hw₁⟩ := ((τ.scalarPairing (V := F) (compFst (V := M) b)).existsUnique_isProduct
    IsHomeomorph.id hw.augmentation_product hy.augmentation_right).exists
  obtain ⟨w₂, hw₂⟩ := ((τ.scalarPairing (V := E) (compFst (V := F)
    (compFst (V := M) b))).existsUnique_isProduct IsHomeomorph.id hw₁.augmentation_product
      hx.augmentation_right).exists
  let iE : EquivariantMap G E E := ⟨.id E, fun _ _ => rfl⟩
  let iF : EquivariantMap G F F := ⟨.id F, fun _ _ => rfl⟩
  let iM : EquivariantMap G M M := ⟨.id M, fun _ _ => rfl⟩
  let r : EquivariantMap G (((Y₁ × Y₂) × F) × E) (Y₁' × Y₂') :=
    ⟨⟨fun q => (α.1 (q.1.1.1, q.2), β.1 (q.1.1.2, q.1.2)), by fun_prop⟩, fun g q =>
      Prod.ext (α.2 g (q.1.1.1, q.2)) (β.2 g (q.1.1.2, q.1.2))⟩
  have hr : IsOpenEmbedding r.1 := ((hα.prodMap hβ).comp
    ((EquivariantMap.isHomeomorph_swapRight (G := G)).comp
      ((EquivariantMap.isHomeomorph_prodAssoc (G := G)).prodMap .id))).isOpenEmbedding
  have hrb : ∀ q, b'.1 (r.1 q) = b.1 q.1.1 := fun q => (hb' _).trans
    ((congrArg f.1 (Prod.ext (hαa (q.1.1.1, q.2)) (hβa (q.1.1.2, q.1.2)))).trans (hb q.1.1).symm)
  obtain rfl := hp'.unique (isProduct_pulled_both (hα := hα) (hβ := hβ) hp hx hy hp₁ hp₂ hr
    (fun _ => rfl) hrb)
  let l : EquivariantMap G ((((Y₁ × Y₂) × M) × F) × E) ((((Y₁ × Y₂) × F) × E) × M) :=
    ⟨⟨fun q => (((q.1.1.1, q.1.2), q.2), q.1.1.2), by fun_prop⟩, fun _ _ => rfl⟩
  have hl : IsOpenEmbedding l.1 := ((EquivariantMap.isHomeomorph_swapRight (G := G)).comp
    ((EquivariantMap.isHomeomorph_swapRight (G := G)).prodMap .id)).isOpenEmbedding
  have h₁ := isProduct_scalarPairing_pushOpen r (b := b') hrb hr
    (isProduct_scalarPairing_last hw hw₁ hw₂ hp₁ hp₂ hl fun _ => rfl)
  obtain rfl := hw'.unique h₁
  obtain rfl := hz₁.unique (isProduct_scalarPairing_pushOpen j hjc hj hw₁)
  obtain rfl := hz₂.unique (isProduct_scalarPairing_pushOpen (j.prodMap iF)
    (a := compFst (V := F) (compFst (V := M) b)) (b := compFst (V := F) c) (fun q => hjc q.1)
    (hj.prodMap .id) hw₂)
  let m := (r.prodMap iM).compMap l
  let n := k.compMap ((j.prodMap iF).prodMap iE)
  have hm : IsOpenEmbedding m.1 := (hr.prodMap .id).comp hl
  have hn : IsOpenEmbedding n.1 := hk.comp ((hj.prodMap .id).prodMap .id)
  have e₁ := τ.pushOpen_pushOpen (compFst (V := E) (compFst (V := F) (compFst (V := M) b)))
    (compFst (V := M) (compFst (V := E) (compFst (V := F) b))) (compFst (V := M) b') l
    (r.prodMap iM) (fun _ => rfl) (fun q => hrb q.1) hl (hr.prodMap .id) m (fun _ => rfl)
    (fun q => hrb _) hm w₂
  have e₂ := τ.pushOpen_pushOpen (compFst (V := E) (compFst (V := F) (compFst (V := M) b)))
    (compFst (V := M) b') c' m j' (fun q => hrb _) hjc' hm hj' n (fun q => h _ _ _ _ _)
    (fun q => (hkc _).trans (hjc _)) hn w₂
  have e₃ := τ.pushOpen_pushOpen (compFst (V := E) (compFst (V := F) (compFst (V := M) b)))
    (compFst (V := E) (compFst (V := F) c)) c' ((j.prodMap iF).prodMap iE) k
    (fun q => hjc _) hkc ((hj.prodMap .id).prodMap .id) hk n (fun _ => rfl)
    (fun q => (hkc _).trans (hjc _)) hn w₂
  exact (congrArg _ e₁).trans (e₂.trans e₃.symm)

end stability

end KTheory.CompactOperatorBundle
