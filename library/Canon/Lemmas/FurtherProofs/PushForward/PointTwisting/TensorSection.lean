/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting.SliceHom

/-!
# Tensor products of sections of two twistings

## Main results

* `KTheory.CompactOperatorBundle.Pairing.left_mul_right_eq`: the tensor product of two sections is
  their product in the algebra of products.
-/

noncomputable section

namespace KTheory.CompactOperatorBundle.Pairing

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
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
  (μ : Pairing τ₁ τ₂ τ f)

/-- When the second factor is a point, each point of the base lies under the product of a frame of
the first factor with a given frame of the second. -/
theorem exists_proj_frame_eq [Subsingleton X₂] (hf : Function.Surjective f.1) (q : P₂) (r : P) :
    ∃ p, τ.proj (μ.frame p q) = τ.proj r := by
  obtain ⟨⟨x₁, x₂⟩, hx⟩ := hf (τ.proj r)
  obtain ⟨p, rfl⟩ := τ₁.surjective_proj x₁
  exact ⟨p, by rw [μ.proj_frame, ← hx, Subsingleton.elim x₂]⟩

/-- When the second factor is a point, a section is determined by its values at the products with
one frame. -/
theorem eq_of_frame_eq [Subsingleton X₂] (hf : Function.Surjective f.1) (q : P₂)
    {c c' : τ.Sections} (h : ∀ p, c (μ.frame p q) = c' (μ.frame p q)) : c = c' :=
  Sections.ext fun r => by
    obtain ⟨p, hp⟩ := μ.exists_proj_frame_eq hf q r
    obtain ⟨u, rfl⟩ := τ.exists_act_eq _ r hp
    rw [c.isSection.2.2.1, c'.isSection.2.2.1, h]

/-- The tensor product of two sections. -/
def tensorSection (hf : IsHomeomorph f.1) (a : τ₁.Sections) (b : τ₂.Sections) : τ.Sections :=
  (μ.exists_section_left_mul_right hf a b).choose

/-- The values of the tensor product of two sections. -/
theorem tensorSection_frame (hf : IsHomeomorph f.1) (a : τ₁.Sections) (b : τ₂.Sections) (p : P₁)
    (q : P₂) : μ.tensorSection hf a b (μ.frame p q) = μ.left (a p) * μ.right (b q) :=
  (μ.exists_section_left_mul_right hf a b).choose_spec p q

/-- The tensor product of two sections is their product in the algebra of products. -/
theorem left_mul_right_eq (hf : IsHomeomorph f.1) (a : τ₁.sectionAlgebra) (b : τ₂.sectionAlgebra) :
    μ.commutingMaps.left a * μ.commutingMaps.right b =
      μ.targetMap (Unitization.inr (μ.tensorSection hf a b)) := by
  have hl : (μ.commutingMaps.left (a : Unitization ℂ τ₁.sectionAlgebra)).1 = μ.ofLeft a := by
    simp [commutingMaps, Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply]
  have hr : (μ.commutingMaps.right (b : Unitization ℂ τ₂.sectionAlgebra)).1 = μ.ofRight b := by
    simp [commutingMaps, Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply]
  have ht : ∀ c : τ.sectionAlgebra, (μ.targetMap (c : Unitization ℂ τ.sectionAlgebra)).1 =
      μ.ofTarget c := fun c => by
    simp [targetMap, Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply]
  refine Subtype.ext ?_
  rw [Subalgebra.coe_mul, hl, hr]
  refine Eq.trans ?_ (ht _).symm
  exact Prod.ext (mul_zero _) (Prod.ext (zero_mul _) (funext fun p => funext fun q =>
    (μ.tensorSection_frame hf a b p q).symm))

end KTheory.CompactOperatorBundle.Pairing
