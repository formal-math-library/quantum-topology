/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.GroupRestriction
import Canon.KTheory.TwistedPairing
import Canon.Lemmas.KTheory.ProjectiveSections

/-!
# The pairing into the untwisted twisting

Twistings with fibre `ℂ` pair into the untwisted twisting by the product of scalars, over any
equivariant map.

## Main definitions

* `KTheory.CompactOperatorBundle.scalarPairingTo`: the pairing into the untwisted twisting.
-/

noncomputable section

namespace KTheory

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

/-- A unitary of the scalars fixes every frame of the scalars. -/
theorem Frame.act_scalar_eq (ψ : Frame ℂ) (u : unitary (ℂ →L[ℂ] ℂ)) : Frame.act ψ u = ψ :=
  (Frame.act_eq_self_iff _ u).2 ⟨(u : ℂ →L[ℂ] ℂ) 1, ContinuousLinearMap.ext_ring (by simp)⟩

namespace CompactOperatorBundle

variable {G X₁ X₂ X P₁ P₂ : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  (τ₁ : CompactOperatorBundle G X₁ ℂ P₁) (τ₂ : CompactOperatorBundle G X₂ ℂ P₂)
  (f : EquivariantMap G (X₁ × X₂) X)

/-- The product of scalars pairs twistings with fibre `ℂ` into the untwisted twisting. -/
def scalarPairingTo : Pairing τ₁ τ₂ (trivialTwisting G X ℂ) f where
  tensor := LinearMap.mul ℂ ℂ
  inner_tensor v v' w w' := by
    simp [RCLike.inner_apply]
    ring
  dense_tensor := by
    refine top_unique fun v _ => Submodule.le_topologicalClosure _ ?_
    exact Submodule.subset_span ⟨(v, 1), by simp⟩
  left := AlgHom.id ℂ _
  left_tensor T v w := by
    rw [show (LinearMap.mul ℂ ℂ) v w = w • v by simp [mul_comm], AlgHom.id_apply, map_smul]
    simp [mul_comm]
  right := AlgHom.id ℂ _
  right_tensor T v w := by
    rw [show (LinearMap.mul ℂ ℂ) v w = v • w by simp, AlgHom.id_apply, map_smul]
    simp
  frame p q := (f.1 (τ₁.proj p, τ₂.proj q), Frame.one)
  continuous_frame := (f.1.continuous.comp ((τ₁.continuous_proj.comp continuous_fst).prodMk
    (τ₂.continuous_proj.comp continuous_snd))).prodMk continuous_const
  proj_frame _ _ := rfl
  frame_smul g p q := by
    refine Eq.trans ?_ (smul_trivialTwisting g
      ((f.1 (τ₁.proj p, τ₂.proj q), Frame.one) : (trivialProjectiveRep G ℂ).Frames X)).symm
    refine Prod.ext ?_ rfl
    change f.1 (τ₁.proj (g • p), τ₂.proj (g • q)) = g • f.1 (τ₁.proj p, τ₂.proj q)
    rw [τ₁.proj_smul, τ₂.proj_smul]
    exact f.2 g (τ₁.proj p, τ₂.proj q)
  frame_act_left p q u :=
    ⟨u, rfl, Prod.ext (congrArg (fun x => f.1 (x, τ₂.proj q)) (τ₁.proj_act p u))
      (Frame.act_scalar_eq _ u).symm⟩
  frame_act_right p q v :=
    ⟨v, rfl, Prod.ext (congrArg (fun x => f.1 (τ₁.proj p, x)) (τ₂.proj_act q v))
      (Frame.act_scalar_eq _ v).symm⟩

end CompactOperatorBundle

end KTheory

end
