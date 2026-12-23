/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.Spaces
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.Universal
import Canon.Lemmas.FurtherProofs.PushForward.PointFrames

/-!
# Exterior products of push-forwards along frames of a point

Frames of two twistings that come from twistings of a point give frames of their product, and the
exterior product of the push-forwards along them is the push-forward of the product.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.exists_isProduct_one`: products of trivial representations.
* `KTheory.CompactOperatorBundle.PointFrames.exists_prod`: the frames and the push-forward.
-/

open Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

section source

variable {G X₁ X₂ X X₁' X₂' H₁ H₂ H P₁ P₂ P P₁' P₂' : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X₁'] [MulAction G X₁'] [ContinuousSMul G X₁']
  [TopologicalSpace X₂'] [MulAction G X₂'] [ContinuousSMul G X₂']
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P₁'] [MulAction G P₁']
  [TopologicalSpace P₂'] [MulAction G P₂'] {τ₁ : CompactOperatorBundle G X₁ H₁ P₁}
  {τ₂ : CompactOperatorBundle G X₂ H₂ P₂} {τ : CompactOperatorBundle G X H P}
  {τ₁' : CompactOperatorBundle G X₁' H₁ P₁'} {τ₂' : CompactOperatorBundle G X₂' H₂ P₂'}
  {f : EquivariantMap G (X₁ × X₂) X} {f' : EquivariantMap G (X₁' × X₂') X} {j₁ : X₁' → X₁}
  {j₂ : X₂' → X₂} {F₁ : P₁' → P₁} {F₂ : P₂' → P₂}

/-- A pairing preceded by maps of twistings to its factors. -/
def Pairing.mapSource (μ : Pairing τ₁ τ₂ τ f) (h₁ : IsBundleMap τ₁' τ₁ j₁ F₁)
    (h₂ : IsBundleMap τ₂' τ₂ j₂ F₂) (hf : ∀ q, f'.1 q = f.1 (j₁ q.1, j₂ q.2)) :
    Pairing τ₁' τ₂' τ f' where
  tensor := μ.tensor
  inner_tensor := μ.inner_tensor
  dense_tensor := μ.dense_tensor
  left := μ.left
  left_tensor := μ.left_tensor
  right := μ.right
  right_tensor := μ.right_tensor
  frame p q := μ.frame (F₁ p) (F₂ q)
  continuous_frame := μ.continuous_frame.comp
    (h₁.continuous_map.prodMap h₂.continuous_map)
  proj_frame p q := by rw [μ.proj_frame, h₁.proj_map, h₂.proj_map, hf]
  frame_smul g p q := by rw [h₁.map_smul, h₂.map_smul, μ.frame_smul]
  frame_act_left p q u := by
    rw [h₁.map_act]
    exact μ.frame_act_left (F₁ p) (F₂ q) u
  frame_act_right p q v := by
    rw [h₂.map_act]
    exact μ.frame_act_right (F₁ p) (F₂ q) v

end source

/-- **The product of classes of the trivial representation** is a class of the trivial
representation. -/
theorem Pairing.exists_isProduct_one {G Y₁ Y₂ Y H₁ H₂ H P₁ P₂ P : Type*} [Group G]
    [TopologicalSpace G] [TopologicalSpace Y₁] [Unique Y₁] [MulAction G Y₁] [ContinuousSMul G Y₁]
    [TopologicalSpace Y₂] [Unique Y₂] [MulAction G Y₂] [ContinuousSMul G Y₂]
    [TopologicalSpace Y] [Unique Y] [MulAction G Y] [ContinuousSMul G Y]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
    [TopologicalSpace P] [MulAction G P] {σ₁ : CompactOperatorBundle G Y₁ H₁ P₁}
    {σ₂ : CompactOperatorBundle G Y₂ H₂ P₂} {σ : CompactOperatorBundle G Y H P}
    {f : EquivariantMap G (Y₁ × Y₂) Y} (κ : Pairing σ₁ σ₂ σ f) (hf : IsHomeomorph f.1)
    {c₁ : equivariantK0 σ₁.action} {c₂ : equivariantK0 σ₂.action}
    (h₁ : σ₁.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c₁)
    (h₂ : σ₂.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c₂) :
    ∃ c, κ.IsProduct c₁ c₂ c ∧ σ.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c :=
  κ.exists_isProduct_isSplitRepresentationClass hf
    (U := (1 : G →* Matrix (Fin (1 * 1)) (Fin (1 * 1)) ℂ))
    (fun g => by rw [MonoidHom.one_apply, Matrix.one_kronecker_one, Matrix.reindex_apply,
      Matrix.submatrix_one_equiv]) h₁ h₂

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

/-- **Exterior products of push-forwards.** -/
theorem PointFrames.exists_prod (hf : IsHomeomorph f.1) (μ : Pairing τ₁ τ₂ τ f)
    {J₁ : EquivariantMap G V₁ X₁} (hJ₁ : IsOpenEmbedding J₁.1) {J₂ : EquivariantMap G V₂ X₂}
    (hJ₂ : IsOpenEmbedding J₂.1) {J : EquivariantMap G (V₁ × V₂) X} (hJ : IsOpenEmbedding J.1)
    (h : ∀ v w, J.1 (v, w) = f.1 (J₁.1 v, J₂.1 w)) (D₁ : τ₁.PointFrames J₁)
    (D₂ : τ₂.PointFrames J₂) :
    ∃ D : τ.PointFrames J, ∀ {u₁ u₂ u z₁ z₂ z}, (trivialPairing G V₁ V₂).IsProduct u₁ u₂ u →
      D₁.IsPush hJ₁ u₁ z₁ → D₂.IsPush hJ₂ u₂ z₂ → μ.IsProduct z₁ z₂ z → D.IsPush hJ u z := by
  let T := WithTrivialAction G PUnit.{1}
  let e : EquivariantMap G (T × T) T := EquivariantMap.fst
  have he : IsHomeomorph e.1 := (Homeomorph.prodUnique T T).isHomeomorph
  obtain ⟨Q, _, _, σ, ⟨κ₀⟩⟩ := exists_pairing_of_tensor D₁.twisting D₂.twisting μ.inner_tensor
    μ.dense_tensor e he
  obtain ⟨κ, hκ⟩ := κ₀.exists_tensor_eq μ.inner_tensor μ.dense_tensor
  obtain ⟨c, hc, hc₁⟩ := κ.exists_isProduct_one he D₁.isSplitRepresentationClass
    D₂.isSplitRepresentationClass
  let g : EquivariantMap G ((T × V₁) × (T × V₂)) X :=
    ⟨⟨fun q => f.1 (J₁.1 q.1.2, J₂.1 q.2.2), by fun_prop⟩, fun k q =>
      (congrArg f.1 (Prod.ext (J₁.2 k q.1.2) (J₂.2 k q.2.2))).trans (f.2 k _)⟩
  let ν : Pairing (D₁.twisting.prodSpace V₁) (D₂.twisting.prodSpace V₂) τ g :=
    μ.mapSource D₁.isBundleMap D₂.isBundleMap fun _ => rfl
  have hs := (he.prodMap IsHomeomorph.id).comp (Homeomorph.prodProdProdComm T V₁ T V₂).isHomeomorph
  obtain ⟨F, hF, hFe⟩ := (κ.spaces V₁ V₂).exists_isBundleMap ν hs hκ.symm
    (h := fun q => J.1 q.2) fun q => (h q.1.2 q.2.2).symm
  refine ⟨⟨Q, σ, c, hc₁, F, hF⟩, ?_⟩
  rintro u₁ u₂ u _ _ z hu ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, rfl⟩ hz
  obtain ⟨w, hw⟩ := ((σ.prodPairing (V₁ × V₂)).existsUnique_isProduct IsHomeomorph.id
    hc.augmentation_product hu.augmentation_product).exists
  refine ⟨w, hw, ?_⟩
  have hp := (hc.spaces hw₁ hw₂ hu hw).push (μ' := μ) D₁.isBundleMap
    D₂.isBundleMap hF (hJ₁.comp (Homeomorph.uniqueProd _ V₁).isOpenEmbedding)
    (hJ₂.comp (Homeomorph.uniqueProd _ V₂).isOpenEmbedding)
    (hJ.comp (Homeomorph.uniqueProd _ (V₁ × V₂)).isOpenEmbedding)
    (Pairing.left_eq_of_tensor_eq (μ := κ.spaces V₁ V₂) (μ' := ν) hκ.symm)
    (Pairing.right_eq_of_tensor_eq (μ := κ.spaces V₁ V₂) (μ' := ν) hκ.symm)
    (fun p q => (hFe p q).symm) hf fun q => (h q.1.2 q.2.2).symm
  exact hp.unique hz

end KTheory.CompactOperatorBundle
