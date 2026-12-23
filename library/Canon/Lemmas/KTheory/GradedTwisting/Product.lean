/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.GradedTwisting.Basic
import Canon.Lemmas.KTheory.GradedTwisting.Inner
import Canon.Lemmas.KTheory.SectionProduct
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.Universal

/-!
# Exterior products of graded twistings

The exterior product of two bundles of graded algebras is their tensor product with the rule of
signs: moving an odd element past an odd one changes the sign.  If one of the two spaces is simply
connected, then this is the tensor product of the bundles of algebras without their gradings.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.exists_grading`: the grading of a tensor product.
* `KTheory.CompactOperatorBundle.Pairing.exists_gradedProduct`: the graded tensor product.
-/

noncomputable section

open Set Topology
open scoped TensorProduct

namespace KTheory.CompactOperatorBundle.Pairing

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}

/-- Gradings of two bundles of algebras give one of their exterior product, in which the degree of
`a ⊗ b` is the sum of the degrees of `a` and `b`. -/
theorem exists_grading (μ : Pairing τ₁ τ₂ τ f) (hf : IsHomeomorph f.1) (α₁ : τ₁.Grading)
    (α₂ : τ₂.Grading) :
    ∃ α : τ.Grading, ∀ p q, α.map (μ.frame p q) = μ.frame (α₁.map p) (α₂.map q) := by
  let μ' : Pairing τ₁ τ₂ τ f :=
    { μ with
      frame := fun p q => μ.frame (α₁.map p) (α₂.map q)
      continuous_frame := μ.continuous_frame.comp
        ((α₁.isBundleMap.continuous_map.comp continuous_fst).prodMk
          (α₂.isBundleMap.continuous_map.comp continuous_snd))
      proj_frame := fun p q => by
        rw [μ.proj_frame, α₁.isBundleMap.proj_map, α₂.isBundleMap.proj_map]
        rfl
      frame_smul := fun g p q => by
        rw [α₁.isBundleMap.map_smul, α₂.isBundleMap.map_smul, μ.frame_smul]
      frame_act_left := fun p q u => by
        rw [α₁.isBundleMap.map_act]
        exact μ.frame_act_left _ _ u
      frame_act_right := fun p q v => by
        rw [α₂.isBundleMap.map_act]
        exact μ.frame_act_right _ _ v }
  obtain ⟨F, hF, hFμ⟩ := μ.exists_isBundleMap μ' hf rfl (h := id) fun _ => rfl
  refine ⟨⟨F, hF, fun r => ?_⟩, hFμ⟩
  obtain ⟨p, q, u, rfl⟩ := μ.exists_act_frame_eq hf.surjective r
  rw [hF.map_act, hF.map_act, hFμ]
  change τ.act (F (μ.frame _ _)) u = _
  rw [hFμ]
  change τ.act (μ.frame _ _) u = _
  rw [α₁.map_map, α₂.map_map]

/-- **Exterior products of graded twistings.**  Let `τ` be the exterior product of `τ₁` and `τ₂`, by
a pairing `μ`, and let `X₁` be simply connected and `G` connected.  Then `τ` is also their exterior
product as bundles of graded algebras, for all gradings `α₁` of `τ₁` and `α₂` of `τ₂`: it has a
grading `α`, and there are products `m a b` of sections that act on `v ⊗ w` by the rule of signs,
as `± a v ⊗ b w`, where the sign is `-` if `b` and `v` are odd.  The vector `v` is even if
`e v = v` and odd if `e v = -v`, for the involutions `e` that define the grading `α₁`. -/
theorem exists_gradedProduct [SimplyConnectedSpace X₁] [LocallyPathConnectedSpace X₁]
    [PreconnectedSpace G] (μ : Pairing τ₁ τ₂ τ f) (hf : IsHomeomorph f.1) (α₁ : τ₁.Grading)
    (α₂ : τ₂.Grading) :
    ∃ (α : τ.Grading) (e : P₁ → unitary (H₁ →L[ℂ] H₁))
      (m : τ₁.sectionAlgebra →ₗ[ℂ] τ₂.sectionAlgebra →ₗ[ℂ] τ.sectionAlgebra),
      (∀ p q, α.map (μ.frame p q) = μ.frame (α₁.map p) (α₂.map q)) ∧
      (∀ p, e p * e p = 1 ∧ α₁.map p = τ₁.act p (e p) ∧ ∀ g : G, e (g • p) = e p) ∧
      ∀ a b p q v w,
        (α₂.onSections b = b →
          (m a b).1 (μ.frame p q) (μ.tensor v w) = μ.tensor (a.1 p v) (b.1 q w)) ∧
        (α₂.onSections b = -b →
          (m a b).1 (μ.frame p q) (μ.tensor v w) =
            μ.tensor (a.1 p ((e p : H₁ →L[ℂ] H₁) v)) (b.1 q w)) := by
  obtain ⟨α, hα⟩ := μ.exists_grading hf α₁ α₂
  obtain ⟨e, he, h₁, h₂, h₃, h₄⟩ := α₁.isBundleMap.exists_involution α₁.map_map
  obtain ⟨t, ht⟩ := μ.exists_sectionProduct hf
  obtain ⟨γ, hγ⟩ := exists_mul_sections he h₃
  let A₁ : τ₁.sectionAlgebra →ₗ[ℂ] τ₁.sectionAlgebra :=
    { toFun := α₁.onSections, map_add' := map_add _, map_smul' := map_smul _ }
  let A₂ : τ₂.sectionAlgebra →ₗ[ℂ] τ₂.sectionAlgebra :=
    { toFun := α₂.onSections, map_add' := map_add _, map_smul' := map_smul _ }
  let T : τ₁.sectionAlgebra →ₗ[ℂ] τ₂.sectionAlgebra →ₗ[ℂ] τ.sectionAlgebra :=
    (TensorProduct.mk ℂ _ _).compr₂
      { toFun := t, map_add' := map_add _, map_smul' := map_smul _ }
  have hT : ∀ a b p q v w, (T a b).1 (μ.frame p q) (μ.tensor v w) =
      μ.tensor (a.1 p v) (b.1 q w) := fun a b p q v w => by
    change (t (a ⊗ₜ b)).1 _ _ = _
    rw [ht, mul_apply_eq_comp, μ.right_tensor, μ.left_tensor]
  have hγe : ∀ a p, (γ (A₁ a)).1 p = a.1 p * (e p : H₁ →L[ℂ] H₁) := fun a p => by
    rw [hγ]
    change (e p : H₁ →L[ℂ] H₁) * a.1 (α₁.map p) = _
    rw [← h₁, a.2.2.2.1, mul_assoc, ← mul_assoc, Unitary.mul_star_self_of_mem (e p).2, one_mul]
  let E₀ : τ₂.sectionAlgebra →ₗ[ℂ] τ₂.sectionAlgebra := (2⁻¹ : ℂ) • (LinearMap.id + A₂)
  let E₁ : τ₂.sectionAlgebra →ₗ[ℂ] τ₂.sectionAlgebra := (2⁻¹ : ℂ) • (LinearMap.id - A₂)
  have hE₀ : ∀ b, E₀ b = (2⁻¹ : ℂ) • (b + α₂.onSections b) := fun _ => rfl
  have hE₁ : ∀ b, E₁ b = (2⁻¹ : ℂ) • (b - α₂.onSections b) := fun _ => rfl
  have h2 : ∀ b : τ₂.sectionAlgebra, (2⁻¹ : ℂ) • (b + b) = b := fun b => by
    rw [← two_smul ℂ b, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  refine ⟨α, e, T.compl₂ E₀ + (T.comp (γ.comp A₁)).compl₂ E₁, hα,
    fun p => ⟨h₂ p, (h₁ p).symm, fun g => h₄ g p⟩, fun a b p q v w => ?_⟩
  have key : ((T.compl₂ E₀ + (T.comp (γ.comp A₁)).compl₂ E₁) a b).1 (μ.frame p q) (μ.tensor v w) =
      μ.tensor (a.1 p v) ((E₀ b).1 q w) +
        μ.tensor (a.1 p ((e p : H₁ →L[ℂ] H₁) v)) ((E₁ b).1 q w) := by
    change (T a (E₀ b)).1 _ _ + (T (γ (A₁ a)) (E₁ b)).1 _ _ = _
    rw [hT, hT, hγe, mul_apply_eq_comp]
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · rw [key, hE₀, hE₁, hb, h2, sub_self, smul_zero]
    exact (congrArg _ (map_zero _)).trans (add_zero _)
  · rw [key, hE₀, hE₁, hb, sub_neg_eq_add, h2, add_neg_cancel, smul_zero]
    exact (congrArg (· + _) (map_zero _)).trans (zero_add _)

end KTheory.CompactOperatorBundle.Pairing

end
