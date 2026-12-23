/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.PointFramesMul

/-!
# Products of twistings times spaces

A product of two twistings gives one of the twistings on the products with two spaces, and the
product of two classes times functions is the product of the classes times that of the functions.

## Main definitions

* `KTheory.CompactOperatorBundle.Pairing.stages`: functions on a product, one factor at a time.
* `KTheory.CompactOperatorBundle.Pairing.spaces`: the product on the products with two spaces.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.IsProduct.spaces`: the product of classes.
-/

open Topology

noncomputable section

namespace KTheory.CompactOperatorBundle.Pairing

variable {G Y₁ Y₂ Y V W H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace Y₁] [MulAction G Y₁] [ContinuousSMul G Y₁]
  [TopologicalSpace Y₂] [MulAction G Y₂] [ContinuousSMul G Y₂]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {σ₁ : CompactOperatorBundle G Y₁ H₁ P₁} {σ₂ : CompactOperatorBundle G Y₂ H₂ P₂}
  {σ : CompactOperatorBundle G Y H P} {f : EquivariantMap G (Y₁ × Y₂) Y}

variable (V W σ) in
/-- The product with functions in two stages. -/
def stages : Pairing (σ.prodSpace V) (trivialTwisting G W ℂ) (σ.prodSpace (V × W))
    (EquivariantMap.prodAssoc G Y V W) where
  tensor := (σ.prodPairing V).tensor
  inner_tensor := (σ.prodPairing V).inner_tensor
  dense_tensor := (σ.prodPairing V).dense_tensor
  left := (σ.prodPairing V).left
  left_tensor := (σ.prodPairing V).left_tensor
  right := (σ.prodPairing V).right
  right_tensor := (σ.prodPairing V).right_tensor
  frame p q := (p.1, (p.2, q.1))
  continuous_frame := (continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  proj_frame _ _ := rfl
  frame_smul _ _ _ := rfl
  frame_act_left _ _ u := ⟨u, rfl, rfl⟩
  frame_act_right p q v := by
    obtain ⟨w, hw, h⟩ := (σ.prodPairing W).frame_act_right p.1 q v
    have h' : p.1 = σ.act p.1 w := congrArg Prod.fst h
    exact ⟨w, hw, Prod.ext h' rfl⟩

variable (V W) in
/-- A product of twistings on the products with two spaces. -/
def spaces (κ : Pairing σ₁ σ₂ σ f) : Pairing (σ₁.prodSpace V) (σ₂.prodSpace W)
    (σ.prodSpace (V × W)) (⟨⟨fun q => (f.1 (q.1.1, q.2.1), (q.1.2, q.2.2)), by fun_prop⟩,
      fun g q => Prod.ext (f.2 g (q.1.1, q.2.1)) rfl⟩ :
        EquivariantMap G ((Y₁ × V) × (Y₂ × W)) (Y × (V × W))) where
  tensor := κ.tensor
  inner_tensor := κ.inner_tensor
  dense_tensor := κ.dense_tensor
  left := κ.left
  left_tensor := κ.left_tensor
  right := κ.right
  right_tensor := κ.right_tensor
  frame p q := (κ.frame p.1 q.1, (p.2, q.2))
  continuous_frame := (κ.continuous_frame.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_fst.comp continuous_snd))).prodMk ((continuous_snd.comp continuous_fst).prodMk
      (continuous_snd.comp continuous_snd))
  proj_frame p q := Prod.ext (κ.proj_frame p.1 q.1) rfl
  frame_smul g p q := Prod.ext (κ.frame_smul g p.1 q.1) rfl
  frame_act_left p q u := by
    obtain ⟨w, hw, h⟩ := κ.frame_act_left p.1 q.1 u
    exact ⟨w, hw, Prod.ext h rfl⟩
  frame_act_right p q v := by
    obtain ⟨w, hw, h⟩ := κ.frame_act_right p.1 q.1 v
    exact ⟨w, hw, Prod.ext h rfl⟩

/-- **The product of classes times functions** is the product of the classes times that of the
functions. -/
theorem IsProduct.spaces {κ : Pairing σ₁ σ₂ σ f} {x : equivariantK0 σ₁.action}
    {y : equivariantK0 σ₂.action} {z : equivariantK0 σ.action}
    {t : equivariantK0 (trivialTwisting G V ℂ).action}
    {s : equivariantK0 (trivialTwisting G W ℂ).action} (h : κ.IsProduct x y z)
    {x' : equivariantK0 (σ₁.prodSpace V).action} (hx' : (σ₁.prodPairing V).IsProduct x t x')
    {y' : equivariantK0 (σ₂.prodSpace W).action} (hy' : (σ₂.prodPairing W).IsProduct y s y')
    {r : equivariantK0 (trivialTwisting G (V × W) ℂ).action}
    (hr : (trivialPairing G V W).IsProduct t s r) {z' : equivariantK0 (σ.prodSpace (V × W)).action}
    (hz' : (σ.prodPairing (V × W)).IsProduct z r z') : (κ.spaces V W).IsProduct x' y' z' := by
  have hf := h.isHomeomorph
  obtain ⟨b, hb⟩ := ((σ.prodPairing V).existsUnique_isProduct IsHomeomorph.id
    h.augmentation_product hx'.augmentation_right).exists
  obtain ⟨c, hc⟩ := ((stages V W σ).existsUnique_isProduct EquivariantMap.isHomeomorph_prodAssoc
    hb.augmentation_product hy'.augmentation_right).exists
  have h₁ : (σ.prodPairing (V × W)).IsProduct z r c :=
    hb.assoc (ν := stages V W σ) (μ' := trivialPairing G V W) (ν' := σ.prodPairing (V × W))
      ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun T => (congrArg (algebraMap ℂ (H →L[ℂ] H))
        (AlgHom.commutes scalarOf (scalarOf T))).symm⟩
      IsHomeomorph.id hr hc
  obtain rfl := h₁.unique hz'
  exact (h.prodLeft hx' hb).assoc (ν := stages V W σ) (μ' := σ₂.prodPairing W)
    (ν' := κ.spaces V W)
    ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => (AlgHom.commutes κ.right _).symm⟩
    ((hf.prodMap IsHomeomorph.id).comp (Homeomorph.prodProdProdComm Y₁ V Y₂ W).isHomeomorph) hy' hc

end KTheory.CompactOperatorBundle.Pairing
