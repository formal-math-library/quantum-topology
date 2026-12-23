/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting

/-!
# Pull-back of the product with a twisting of a point

The product of a twisting of `X` with one of a point is a twisting of `X`, and is pulled back along a map
to `X` with its factor.

## Main definitions

* `KTheory.CompactOperatorBundle.Pairing.comap`: the pull-back.
-/

noncomputable section

namespace KTheory.CompactOperatorBundle.Pairing

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G X Y Z H₁ H₂ H P Q P' : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  [TopologicalSpace P'] [MulAction G P'] {τ : CompactOperatorBundle G X H₁ P}
  {σ : CompactOperatorBundle G Y H₂ Q} {τ' : CompactOperatorBundle G X H P'}

/-- The pull-back along `b` of the product of a twisting with one of a point. -/
def comap (ν : Pairing τ σ τ' EquivariantMap.fst) (b : EquivariantMap G Z X) :
    Pairing (τ.pullback b) σ (τ'.pullback b) EquivariantMap.fst where
  tensor := ν.tensor
  inner_tensor := ν.inner_tensor
  dense_tensor := ν.dense_tensor
  left := ν.left
  left_tensor := ν.left_tensor
  right := ν.right
  right_tensor := ν.right_tensor
  frame p q := ⟨(p.1.1, ν.frame p.1.2 q), p.2.trans (ν.proj_frame p.1.2 q).symm⟩
  continuous_frame := ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
    (ν.continuous_frame.comp ((continuous_snd.comp (continuous_subtype_val.comp
      continuous_fst)).prodMk continuous_snd))).subtype_mk _
  proj_frame _ _ := rfl
  frame_smul g p q := Subtype.ext (Prod.ext rfl (ν.frame_smul g p.1.2 q))
  frame_act_left p q u := by
    obtain ⟨w, hw, h⟩ := ν.frame_act_left p.1.2 q u
    exact ⟨w, hw, Subtype.ext (Prod.ext rfl h)⟩
  frame_act_right p q v := by
    obtain ⟨w, hw, h⟩ := ν.frame_act_right p.1.2 q v
    exact ⟨w, hw, Subtype.ext (Prod.ext rfl h)⟩

end KTheory.CompactOperatorBundle.Pairing
