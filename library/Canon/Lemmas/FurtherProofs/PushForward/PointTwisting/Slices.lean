/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.ProductAlgebra
import Canon.Lemmas.KTheory.TensorHilbert

/-!
# Slices of sections of an exterior product of twistings

The fibre of an exterior product is a tensor product of Hilbert spaces.  Two vectors of the second
factor cut a slice, an operator of the first, out of each operator of the product.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.right_rankOne_mul_mul`: the slices from operators of rank
  one of the second factor.
* `KTheory.CompactOperatorBundle.Pairing.isSection_slice`: the slices of a section are a section.
-/

open InnerProductSpace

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

/-- The map `v ↦ v ⊗ b`. -/
def insertion (b : H₂) : H₁ →L[ℂ] H :=
  (μ.tensor.flip b).mkContinuous ‖b‖ fun v => by
    rw [LinearMap.flip_apply, norm_tensor_eq μ.inner_tensor, mul_comm]

/-- The values of the map. -/
@[simp]
theorem insertion_apply (b : H₂) (v : H₁) : μ.insertion b v = μ.tensor v b := rfl

/-- The matrix element of an operator between two vectors of the second factor. -/
def slice (a b : H₂) (T : H →L[ℂ] H) : H₁ →L[ℂ] H₁ :=
  (ContinuousLinearMap.adjoint (μ.insertion a)).comp (T.comp (μ.insertion b))

/-- The matrix elements of a slice. -/
theorem inner_slice (a b : H₂) (T : H →L[ℂ] H) (v w : H₁) :
    inner ℂ v (μ.slice a b T w) = inner ℂ (μ.tensor v a) (T (μ.tensor w b)) := by
  simp [slice, ContinuousLinearMap.adjoint_inner_right]

/-- The slices of a tensor product of operators. -/
theorem slice_left_mul_right (a b : H₂) (S : H₁ →L[ℂ] H₁) (T : H₂ →L[ℂ] H₂) :
    μ.slice a b (μ.left S * μ.right T) = inner ℂ a (T b) • S :=
  ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun v => by
    rw [μ.inner_slice, mul_apply_eq_comp, μ.right_tensor, μ.left_tensor, μ.inner_tensor, smul_apply,
      inner_smul_right, mul_comm]

/-- A slice of a product is a slice of the product with operators of the first factor. -/
theorem slice_left (a b : H₂) (S S' : H₁ →L[ℂ] H₁) (T : H →L[ℂ] H) :
    μ.slice a b (μ.left (star S) * T * μ.left S') = star S * μ.slice a b T * S' :=
  ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun v => by
    rw [μ.inner_slice, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
      μ.left_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      μ.left_tensor, μ.left_tensor, μ.inner_slice]

/-- An operator of rank one of the second factor is an insertion after an evaluation. -/
theorem right_rankOne (x a : H₂) : μ.right (rankOne ℂ x a) =
    (μ.insertion x).comp (ContinuousLinearMap.adjoint (μ.insertion a)) :=
  μ.ext_of_tensor fun v w => by
    have h : ContinuousLinearMap.adjoint (μ.insertion a) (μ.tensor v w) = inner ℂ a w • v :=
      ext_inner_left ℂ fun u => by
        rw [ContinuousLinearMap.adjoint_inner_right, insertion_apply, μ.inner_tensor,
          inner_smul_right, mul_comm]
    rw [μ.right_tensor, ContinuousLinearMap.comp_apply, h, rankOne_apply, map_smul, map_smul,
      insertion_apply]

/-- An operator between two operators of rank one of the second factor is a slice. -/
theorem right_rankOne_mul_mul (x a b y : H₂) (T : H →L[ℂ] H) :
    μ.right (rankOne ℂ x a) * T * μ.right (rankOne ℂ b y) =
      μ.left (μ.slice a b T) * μ.right (rankOne ℂ x y) :=
  μ.ext_of_tensor fun v w => by
    simp only [mul_apply_eq_comp, μ.right_tensor, μ.left_tensor, rankOne_apply, map_smul]
    rw [μ.right_rankOne, ContinuousLinearMap.comp_apply, insertion_apply]
    rfl

/-- Slices are additive in the second vector. -/
theorem slice_sum_right {ι : Type*} (s : Finset ι) (z : ι → ℂ) (a : H₂) (b : ι → H₂)
    (T : H →L[ℂ] H) :
    μ.slice a (∑ i ∈ s, z i • b i) T = ∑ i ∈ s, z i • μ.slice a (b i) T :=
  ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun v => by
    simp only [μ.inner_slice, sum_apply, smul_apply, inner_sum, inner_smul_right,
      map_sum, map_smul]

/-- Slices are conjugate linear in the first vector. -/
theorem slice_sum_left {ι : Type*} (s : Finset ι) (z : ι → ℂ) (a : ι → H₂) (b : H₂)
    (T : H →L[ℂ] H) :
    μ.slice (∑ i ∈ s, z i • a i) b T = ∑ i ∈ s, (starRingEnd ℂ) (z i) • μ.slice (a i) b T :=
  ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun v => by
    simp only [μ.inner_slice, sum_apply, smul_apply, inner_sum, inner_smul_right,
      map_sum, map_smul, sum_inner, inner_smul_left]

/-- Operators of the second factor move the vectors of a slice. -/
theorem slice_right (a b : H₂) (S S' : H₂ →L[ℂ] H₂) (T : H →L[ℂ] H) :
    μ.slice a b (μ.right S * T * μ.right S') = μ.slice (star S a) (S' b) T :=
  ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun v => by
    rw [μ.inner_slice, μ.inner_slice, mul_apply_eq_comp, mul_apply_eq_comp, μ.right_tensor S',
      ← μ.right_tensor (star S) v a, μ.right_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]

/-- Slices at a frame of the second factor are sections of the first twisting. -/
theorem isSection_slice (hf : IsHomeomorph f.1) (q : P₂) (a b : H₂) (c : τ.Sections) :
    τ₁.IsSection fun p => μ.slice a b (c (μ.frame p q)) := by
  refine ⟨continuous_const.clm_comp ((c.isSection.1.comp
    (μ.continuous_frame.comp (Continuous.prodMk_left q))).clm_comp continuous_const),
    fun p => ((c.isSection.2.1 (μ.frame p q)).comp_clm (μ.insertion b)).clm_comp
      (ContinuousLinearMap.adjoint (μ.insertion a)), fun p u => ?_, fun ε hε => ?_⟩
  · obtain ⟨w, hw, h⟩ := μ.frame_act_left p q u
    beta_reduce
    rw [h, c.isSection.2.2.1, hw, ← μ.left_star, μ.slice_left]
  · obtain ⟨K, hK, hout⟩ := c.isSection.2.2.2 (ε / (‖a‖ * ‖b‖ + 1)) (by positivity)
    let e := hf.homeomorph f.1
    refine ⟨(fun x => (e.symm x).1) '' K, hK.image (continuous_fst.comp e.symm.continuous),
      fun p hp => ?_⟩
    have h := hout (μ.frame p q) fun hK' => hp ⟨_, hK', by
      rw [μ.proj_frame]
      exact congrArg Prod.fst (e.symm_apply_apply (τ₁.proj p, τ₂.proj q))⟩
    have hn : ∀ b, ‖μ.insertion b‖ ≤ ‖b‖ := fun b =>
      LinearMap.mkContinuous_norm_le _ (norm_nonneg b) _
    calc ‖μ.slice a b (c (μ.frame p q))‖ ≤ ‖a‖ * (‖c (μ.frame p q)‖ * ‖b‖) := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ?_
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (hn b) (norm_nonneg _))) (norm_nonneg _) (norm_nonneg _))
          rw [LinearIsometryEquiv.norm_map]
          exact hn a
      _ ≤ (‖a‖ * ‖b‖ + 1) * ‖c (μ.frame p q)‖ := by nlinarith [norm_nonneg (c (μ.frame p q))]
      _ < ε := by
          rw [mul_comm]
          exact (lt_div_iff₀ (by positivity)).1 h

/-- The section of the slices of a section at a frame of the second factor. -/
def sliceSection (hf : IsHomeomorph f.1) (q : P₂) (a b : H₂) (c : τ.Sections) : τ₁.Sections :=
  Sections.mk _ (μ.isSection_slice hf q a b c)

/-- The values of the section of slices. -/
@[simp]
theorem sliceSection_apply (hf : IsHomeomorph f.1) (q : P₂) (a b : H₂) (c : τ.Sections) (p : P₁) :
    μ.sliceSection hf q a b c p = μ.slice a b (c (μ.frame p q)) := rfl

end KTheory.CompactOperatorBundle.Pairing
