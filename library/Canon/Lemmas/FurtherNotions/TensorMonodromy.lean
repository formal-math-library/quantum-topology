/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing
import Canon.Lemmas.KTheory.MonodromySplitting
import Canon.Lemmas.KTheory.TensorHilbert
import Canon.Lemmas.FurtherProofs.PushForward.BlockGroup.PullbackMonodromy

/-!
# The monodromy of a tensor product of twistings

Along a loop that a torus fixes the monodromies of twistings add under exterior products and under
tensor products.

## Main results

* `FurtherNotions.TensorMonodromy.hasLoopMonodromy_pairing`: the monodromy of an exterior product.
* `FurtherNotions.TensorMonodromy.hasLoopMonodromy_tensor`: the monodromy of a tensor product.
-/

noncomputable section

open Set KTheory KTheory.CompactOperatorBundle

namespace FurtherNotions.TensorMonodromy

section Monodromy

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P ι : Type} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] [Fintype ι] {a : (ι → ℝ) → G} {ℓ₁ ℓ₂ : ι → ℝ}

/-- **The monodromy of an exterior product** along two loops is the sum of the monodromies. -/
theorem hasLoopMonodromy_pairing {τ₁ : CompactOperatorBundle G X₁ H₁ P₁}
    {τ₂ : CompactOperatorBundle G X₂ H₂ P₂} {τ : CompactOperatorBundle G X H P}
    {f : EquivariantMap G (X₁ × X₂) X} (ν : Pairing τ₁ τ₂ τ f) {γ₁ : ℝ → X₁} {γ₂ : ℝ → X₂}
    (h₁ : τ₁.HasLoopMonodromy a γ₁ ℓ₁) (h₂ : τ₂.HasLoopMonodromy a γ₂ ℓ₂) :
    τ.HasLoopMonodromy a (fun s => f.1 (γ₁ s, γ₂ s)) (ℓ₁ + ℓ₂) := by
  obtain ⟨hγ₁, ⟨S₁⟩, hS₁⟩ := h₁
  obtain ⟨hγ₂, ⟨S₂⟩, hS₂⟩ := h₂
  obtain ⟨θ, hθ, hθp, hθs⟩ := exists_tensorUnitary ν.inner_tensor ν.dense_tensor
  have hact : ∀ p q u v, ν.frame (τ₁.act p u) (τ₂.act q v) = τ.act (ν.frame p q) (θ (u, v)) :=
    fun p q u v => by
      obtain ⟨w₁, hw₁, h₁⟩ := ν.frame_act_left p (τ₂.act q v) u
      obtain ⟨w₂, hw₂, h₂⟩ := ν.frame_act_right p q v
      rw [h₁, h₂, τ.act_mul]
      refine congrArg _ (Subtype.ext (ν.ext_of_tensor fun x y => ?_))
      rw [hθ, Submonoid.coe_mul, hw₁, hw₂, mul_apply_eq_comp, ν.left_tensor, ν.right_tensor]
  obtain ⟨w₁, hw₁⟩ := τ₁.exists_act_eq (S₁.frame 0) (S₁.frame 1)
    (by rw [S₁.proj_frame 0 (by simp), S₁.proj_frame 1 (by simp), hγ₁])
  obtain ⟨w₂, hw₂⟩ := τ₂.exists_act_eq (S₂.frame 0) (S₂.frame 1)
    (by rw [S₂.proj_frame 0 (by simp), S₂.proj_frame 1 (by simp), hγ₂])
  let S : LoopSplitting τ a fun s => f.1 (γ₁ s, γ₂ s) :=
    { frame := fun s => ν.frame (S₁.frame s) (S₂.frame s)
      continuous_frame := ν.continuous_frame.comp_continuousOn
        (S₁.continuous_frame.prodMk S₂.continuous_frame)
      proj_frame := fun s hs => by rw [ν.proj_frame, S₁.proj_frame s hs, S₂.proj_frame s hs]
      rep := fun s y => θ (S₁.rep s y, S₂.rep s y)
      continuous_rep := hθs _ _ _ S₁.continuous_rep S₂.continuous_rep
      rep_add := fun s hs y y' => by
        rw [S₁.rep_add s hs, S₂.rep_add s hs, ← Prod.mk_mul_mk, map_mul]
      rep_int := fun s hs m => by
        rw [S₁.rep_int s hs, S₂.rep_int s hs, Prod.mk_one_one, map_one]
      smul_frame := fun s hs y => by
        rw [← ν.frame_smul, S₁.smul_frame s hs, S₂.smul_frame s hs, hact] }
  refine hasLoopMonodromy_of_splitting _ (by rw [hγ₁, hγ₂]) S (θ (w₁, w₂)) ?_ fun y => ?_
  · change ν.frame (S₁.frame 1) (S₂.frame 1) = _
    rw [← hw₁, ← hw₂, hact]
  · have hu₁ : w₁ * S₁.rep 1 y = phase ((∑ x, ℓ₁ x * y x : ℝ) : UnitAddCircle) *
        (S₁.rep 0 y * w₁) := by
      refine Subtype.ext ?_
      rw [coe_phase_mul, Submonoid.coe_mul, Submonoid.coe_mul, AddCircle.toCircle_apply_mk,
        div_one]
      exact hS₁ S₁ w₁ hw₁.symm _
    have hu₂ : w₂ * S₂.rep 1 y = phase ((∑ x, ℓ₂ x * y x : ℝ) : UnitAddCircle) *
        (S₂.rep 0 y * w₂) := by
      refine Subtype.ext ?_
      rw [coe_phase_mul, Submonoid.coe_mul, Submonoid.coe_mul, AddCircle.toCircle_apply_mk,
        div_one]
      exact hS₂ S₂ w₂ hw₂.symm _
    have hs : ((∑ x, (ℓ₁ + ℓ₂) x * y x : ℝ) : UnitAddCircle) =
        ((∑ x, ℓ₁ x * y x : ℝ) : UnitAddCircle) + ((∑ x, ℓ₂ x * y x : ℝ) : UnitAddCircle) := by
      rw [← AddCircle.coe_add, ← Finset.sum_add_distrib]
      simp only [Pi.add_apply, add_mul]
    change θ _ * θ _ = phase _ * (θ _ * θ _)
    rw [← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, hu₁, hu₂, hθp, hs]

/-- **The monodromy of a tensor product** of two twistings of one space is the sum of the
monodromies. -/
theorem hasLoopMonodromy_tensor {τ₁ : CompactOperatorBundle G X H₁ P₁}
    {τ₂ : CompactOperatorBundle G X H₂ P₂} {τ : CompactOperatorBundle G (X × X) H P}
    (ν : Pairing τ₁ τ₂ τ ⟨.id _, fun _ _ => rfl⟩) {γ : ℝ → X} (hγ : Continuous γ)
    (hfix : ∀ y s, a y • γ s = γ s)
    (h₁ : τ₁.HasLoopMonodromy a γ ℓ₁) (h₂ : τ₂.HasLoopMonodromy a γ ℓ₂) :
    (τ.pullback (⟨(ContinuousMap.id X).prodMk (.id X), fun _ _ => rfl⟩ :
      EquivariantMap G X (X × X))).HasLoopMonodromy a γ (ℓ₁ + ℓ₂) :=
  HasLoopMonodromy.along_pullback (φ := ContinuousMonoidHom.id G) _ hγ h₁.1 hfix
    (hasLoopMonodromy_pairing ν h₁ h₂)

end Monodromy

end FurtherNotions.TensorMonodromy
