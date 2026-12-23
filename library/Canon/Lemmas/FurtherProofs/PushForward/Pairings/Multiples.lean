/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PushforwardExists
import Canon.Lemmas.KTheory.Sections.Pieces
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.Exchange
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.Pullback

/-!
# Multiples of Thom images and of push-forwards by classes of a point

A twisting of a space may be multiplied by one of a point, and its classes by a class of the point.
This commutes with the product with a Thom class and with the push-forwards along tubes.

## Main results

* `KTheory.CompactOperatorBundle.IsThomImage.mul`: multiples of Thom images.
* `KTheory.CompactOperatorBundle.IsTubularPushforward.mul`: multiples of push-forwards.
-/

noncomputable section

open Topology

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G X Y Z Y₀ W H H₀ H' P P' Q Q₀ Q' : Type} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  [TopologicalSpace Y₀] [MulAction G Y₀] [ContinuousSMul G Y₀]
  [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀] [Nontrivial H₀]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H']
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']
  [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace Q₀] [MulAction G Q₀]
  [TopologicalSpace Q'] [MulAction G Q']
  {τ : CompactOperatorBundle G X H P} {σ₀ : CompactOperatorBundle G Y₀ H₀ Q₀}
  {τ' : CompactOperatorBundle G X H' P'} (α : Pairing τ σ₀ τ' EquivariantMap.fst)

/-- The product of a twisting with one of a point, times functions on a space. -/
def mulProdPairing (f : EquivariantMap G Y X) : Pairing (τ.pullback f) (σ₀.prodSpace W)
    (τ'.pullback (compFst (V := W) f))
    (⟨⟨fun q => (q.1, q.2.2), by fun_prop⟩, fun _ _ => rfl⟩ :
      EquivariantMap G (Y × (Y₀ × W)) (Y × W)) where
  tensor := α.tensor
  inner_tensor := α.inner_tensor
  dense_tensor := α.dense_tensor
  left := α.left
  left_tensor := α.left_tensor
  right := α.right
  right_tensor := α.right_tensor
  frame p r := ⟨((p.1.1, r.2), α.frame p.1.2 r.1), p.2.trans (α.proj_frame p.1.2 r.1).symm⟩
  continuous_frame := by
    refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) ?_) _
    exact α.continuous_frame.comp ((continuous_snd.comp (continuous_subtype_val.comp
      continuous_fst)).prodMk (continuous_fst.comp continuous_snd))
  proj_frame _ _ := rfl
  frame_smul g p r := Subtype.ext (Prod.ext rfl (α.frame_smul g p.1.2 r.1))
  frame_act_left p r u := by
    obtain ⟨w, hw, h⟩ := α.frame_act_left p.1.2 r.1 u
    exact ⟨w, hw, Subtype.ext (Prod.ext rfl h)⟩
  frame_act_right p r v := by
    obtain ⟨w, hw, h⟩ := α.frame_act_right p.1.2 r.1 v
    exact ⟨w, hw, Subtype.ext (Prod.ext rfl h)⟩

/-- Functions may be multiplied before the twisting of the point. -/
theorem isAssociated_scalarPairing (f : EquivariantMap G Y X)
    {h : ∀ (x : Y₀) (v : W), (⟨ContinuousMap.prodSwap, fun _ _ => rfl⟩ :
      EquivariantMap G (W × Y₀) (Y₀ × W)).1 (v, x) = (x, v)} :
    Pairing.IsAssociated (τ.scalarPairing f) (α.comap (compFst (V := W) f))
      ((σ₀.prodPairing W).exchange h) (mulProdPairing α f) where
  frame_eq _ _ _ := rfl
  left_eq _ := rfl
  middle_eq _ := (AlgHom.commutes α.left _).trans (AlgHom.commutes α.right _).symm
  right_eq _ := rfl

/-- Functions may be multiplied after the twisting of the point. -/
theorem isAssociated_comap (f : EquivariantMap G Y X) :
    Pairing.IsAssociated (α.comap f) (τ'.scalarPairing f) (σ₀.prodPairing W)
      (mulProdPairing α f) where
  frame_eq _ _ _ := rfl
  left_eq _ := rfl
  middle_eq _ := rfl
  right_eq _ := (AlgHom.commutes α.right _).symm

variable {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V]
  [ContinuousSMul G V] {q : V → ℝ} {S : SpinorModule G V q} [Unique Y₀]
  {c₀ : equivariantK0 σ₀.action}

/-- **Thom images are multiplied by classes of a point.** -/
theorem IsThomImage.mul {f : EquivariantMap G Y X} {x : equivariantK0 (τ.pullback f).action}
    {z : equivariantK0 (τ.pullback (compFst (V := V) f)).action} (h : τ.IsThomImage f S x z)
    {x' : equivariantK0 (τ'.pullback f).action} (hx' : (α.comap f).IsProduct x c₀ x')
    {z' : equivariantK0 (τ'.pullback (compFst (V := V) f)).action}
    (hz' : (α.comap (compFst (V := V) f)).IsProduct z c₀ z') : τ'.IsThomImage f S x' z' := by
  have hS := S.augmentation_thomClass_eq_zero
  have hg : IsHomeomorph fun q : Y × (Y₀ × V) => (q.1, q.2.2) :=
    IsHomeomorph.id.prodMap (Homeomorph.uniqueProd Y₀ V).isHomeomorph
  obtain ⟨e, he⟩ := ((σ₀.prodPairing V).existsUnique_isProduct IsHomeomorph.id
    hx'.augmentation_right hS).exists
  have h₁ := Pairing.IsProduct.assoc (isAssociated_scalarPairing α f (h := fun _ _ => rfl)) hg h
    (he.comm (fun _ _ => rfl) rfl rfl) hz'
  obtain ⟨t, ht⟩ := ((τ'.scalarPairing f).existsUnique_isProduct IsHomeomorph.id
    hx'.augmentation_product hS).exists
  rwa [h₁.unique (Pairing.IsProduct.assoc (isAssociated_comap α f) hg hx' he ht)]

/-- **Push-forwards along tubes are multiplied by classes of a point.** -/
theorem IsTubularPushforward.mul [IsTopologicalGroup G] [CompactSpace G] [T2Space Z] {E E' : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E'] [Nontrivial E']
    {σ : CompactOperatorBundle G Y E Q} {σ' : CompactOperatorBundle G Y E' Q'}
    (β : Pairing σ σ₀ σ' EquivariantMap.fst)
    {b : EquivariantMap G Z X} {j : EquivariantMap G (Y × V) Z} {hj : IsOpenEmbedding j.1}
    {c : equivariantK0 σ.action} {x : equivariantK0 (τ.pullback b).action}
    (h : ∃ κ, τ.IsTubularPushforward b j hj κ S c x)
    {c' : equivariantK0 σ'.action} (hc' : β.IsProduct c c₀ c')
    {x' : equivariantK0 (τ'.pullback b).action} (hx' : (α.comap b).IsProduct x c₀ x') :
    ∃ κ, τ'.IsTubularPushforward b j hj κ S c' x' := by
  have hfst : ∀ {T : Type} [TopologicalSpace T], IsHomeomorph (Prod.fst : T × Y₀ → T) :=
    (Homeomorph.prodUnique _ Y₀).isHomeomorph
  have hid : IsHomeomorph (ContinuousMap.id (Y × V)) := IsHomeomorph.id
  obtain ⟨μ, z, hz, rfl⟩ := h
  let a : EquivariantMap G (Y × V) X :=
    ⟨b.1.comp j.1, fun g y => (congrArg b.1 (j.2 g y)).trans (b.2 g (j.1 y))⟩
  obtain ⟨ν, hν⟩ := Pairing.exists_exchange μ (α.comap a) β
    (g' := ⟨ContinuousMap.id _, fun _ _ => rfl⟩) hid hfst hfst hid fun _ _ _ => rfl
  obtain ⟨z', hz'⟩ := ((α.comap a).existsUnique_isProduct hfst hz.augmentation_product
    hc'.augmentation_right).exists
  have hb := τ.isBundleMap_frameMap a b j fun _ => rfl
  have key := Pairing.IsProduct.push (μ' := α.comap b) hb σ₀.isBundleMap_id
    (τ'.isBundleMap_frameMap a b j fun _ => rfl) hj IsOpenEmbedding.id hj rfl rfl
    (fun _ _ => rfl) hfst (fun _ => rfl) hz'
  rw [push_id] at key
  exact ⟨ν, z', hν hz hz' hc', key.unique hx'⟩

end KTheory.CompactOperatorBundle
