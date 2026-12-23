/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.CrossedProduct.CornerAlgebra
import Canon.Lemmas.FurtherNotions.CrossedProduct.Density
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The crossed product of a compact group with a `C^*`-algebra

Let a compact group `G` act on a `C^*`-algebra `A`.  The crossed product is the `C^*`-algebra in
which the continuous functions from `G` to `A`, with the convolution product, are dense.  It
contains the algebras of fixed matrices, and they determine its norm; so every homomorphism from the
algebra of functions to a `C^*`-algebra extends to it.

## Main definitions

* `FurtherNotions.CrossedProduct.IsConvolutionHom`: the homomorphisms from the algebra of functions.
* `FurtherNotions.CrossedProduct.IsCrossedProduct`: the crossed product.

## Main results

* `FurtherNotions.CrossedProduct.IsCrossedProduct.existsUnique_hom`: the universal property.
-/

open KTheory KTheory.AlgAction

noncomputable section

namespace FurtherNotions.CrossedProduct

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {A : Type*} [NonUnitalCStarAlgebra A] {α : AlgAction G A}
  {B : Type*} [NonUnitalCStarAlgebra B] {j : C(G, A) →L[ℂ] B}
  {D : Type*} [NonUnitalCStarAlgebra D] {k : C(G, A) →L[ℂ] D}

/-- A continuous linear map from the continuous functions on a compact group `G` with values in a
`C^*`-algebra on which `G` acts to a `C^*`-algebra takes the convolution to the product and the
involution to the involution. -/
structure IsConvolutionHom (α : AlgAction G A) (k : C(G, A) →L[ℂ] D) : Prop where
  /-- The map takes the convolution to the product. -/
  map_convolve : ∀ f h, k (convolve α f h) = k f * k h
  /-- The map takes the involution to the involution. -/
  map_involution : ∀ f, k (involution α f) = star (k f)

/-- A `C^*`-algebra `B` is the **crossed product** of a compact group `G` with a `C^*`-algebra `A`
on which it acts, through a map `j` from the continuous functions on `G` with values in `A`: the map
is injective with dense range and a homomorphism for the convolution and the involution. -/
structure IsCrossedProduct (α : AlgAction G A) (j : C(G, A) →L[ℂ] B) : Prop
    extends IsConvolutionHom α j where
  /-- The map is injective. -/
  injective : Function.Injective j
  /-- The map has dense range. -/
  denseRange : DenseRange j

variable (hα : ∀ g a, α.toFun g (star a) = star (α.toFun g a))

section Corner

variable (hk : IsConvolutionHom α k)

/-- The fixed matrices for an invariant space map to the target of a homomorphism. -/
def IsConvolutionHom.cornerHom (V : InvariantSpace G) : FixedMatrix hα V →⋆ₙₐ[ℂ] D where
  toFun T := k (corner V (fixedVal hα V T))
  map_smul' c T := by rw [map_smul, map_smul, map_smul]; rfl
  map_zero' := by rw [map_zero, map_zero, map_zero]
  map_add' T S := by rw [map_add, map_add, map_add]
  map_mul' T S := by rw [map_mul, ← convolve_corner V _ (fixedVal_mem S), hk.map_convolve]
  map_star' T := by rw [← hk.map_involution, involution_corner V hα (fixedVal_mem T), fixedVal_star]

/-- The value of the map of the fixed matrices. -/
theorem IsConvolutionHom.cornerHom_apply (V : InvariantSpace G) (T : FixedMatrix hα V) :
    hk.cornerHom hα V T = k (corner V (fixedVal hα V T)) := rfl

variable {V V' : InvariantSpace G} (h : V ≤ V')

/-- The maps of the fixed matrices are compatible. -/
theorem IsConvolutionHom.cornerHom_raise (T : FixedMatrix hα V) :
    hk.cornerHom hα V' (raise hα h T) = hk.cornerHom hα V T := by
  rw [cornerHom_apply, fixedVal_raise, corner_sandwich_inclusion V h, cornerHom_apply]

end Corner

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
include hα in
/-- An action that respects the involution does not increase the norm. -/
theorem norm_toFun_le (g : G) (a : A) : ‖α.toFun g a‖ ≤ ‖a‖ :=
  NonUnitalStarAlgHom.norm_apply_le
    ({ α.toFun g with map_star' := hα g } : A →⋆ₙₐ[ℂ] A) a

namespace IsCrossedProduct

variable (hj : IsCrossedProduct α j)

/-- The map of the fixed matrices to the crossed product is injective. -/
theorem cornerHom_injective (V : InvariantSpace G) : Function.Injective (hj.cornerHom hα V) :=
  fun T S h => (isFixedModel_fixedVal hα V).injective
    (corner_injOn V (fixedVal_mem T) (fixedVal_mem S) (hj.injective h))

/-- The map of the fixed matrices to the crossed product keeps the norm. -/
theorem norm_cornerHom (V : InvariantSpace G) (T : FixedMatrix hα V) :
    ‖hj.cornerHom hα V T‖ = ‖T‖ :=
  NonUnitalStarAlgHom.norm_map _ (hj.cornerHom_injective hα V) T

include hα hj in
/-- The norm of the crossed product is the largest one. -/
theorem norm_apply_le (hk : IsConvolutionHom α k) (f : C(G, A)) : ‖k f‖ ≤ ‖j f‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hC : 0 < ‖k‖ + ‖j‖ + 1 := by positivity
  obtain ⟨V, T, hT, hV⟩ := exists_corner_near (norm_toFun_le hα) f (div_pos hε hC)
  obtain ⟨T, rfl⟩ := ((isFixedModel_fixedVal hα V).mem_iff T).1 hT
  have h₁ : ‖k f‖ ≤ ‖T‖ + ‖k‖ * (ε / (‖k‖ + ‖j‖ + 1)) := by
    have h := norm_sub_le (k (corner V (fixedVal hα V T))) (k (corner V (fixedVal hα V T) - f))
    rw [← map_sub, sub_sub_cancel] at h
    exact h.trans (add_le_add (NonUnitalStarAlgHom.norm_apply_le (hk.cornerHom hα V) T)
      ((k.le_opNorm _).trans (mul_le_mul_of_nonneg_left hV (norm_nonneg k))))
  have h₂ : ‖T‖ ≤ ‖j f‖ + ‖j‖ * (ε / (‖k‖ + ‖j‖ + 1)) := by
    have h := norm_add_le (j f) (j (corner V (fixedVal hα V T) - f))
    rw [← map_add, add_sub_cancel, ← hj.cornerHom_apply hα, hj.norm_cornerHom] at h
    exact h.trans (add_le_add_right
      ((j.le_opNorm _).trans (mul_le_mul_of_nonneg_left hV (norm_nonneg j))) _)
  have h₃ : (‖k‖ + ‖j‖) * (ε / (‖k‖ + ‖j‖ + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hC, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le
  linarith

include hα hj in
/-- **The universal property of the crossed product**: every homomorphism from the algebra of
functions to a `C^*`-algebra extends to it. -/
theorem existsUnique_hom (hk : IsConvolutionHom α k) :
    ∃! φ : B →⋆ₙₐ[ℂ] D, ∀ f, φ (j f) = k f := by
  let φ : B →L[ℂ] D := (k : C(G, A) →ₗ[ℂ] D).extendOfNorm (j : C(G, A) →ₗ[ℂ] B)
  have hφ : ∀ f, φ (j f) = k f := LinearMap.extendOfNorm_eq hj.denseRange
    ⟨1, fun f => (hj.norm_apply_le hα hk f).trans_eq (one_mul _).symm⟩
  refine ⟨{ φ with
    map_zero' := map_zero φ
    map_mul' := fun b c => ?_
    map_star' := fun b => ?_ }, hφ, fun ψ hψ => NonUnitalStarAlgHom.ext fun b => ?_⟩
  · refine hj.denseRange.induction_on₂ (p := fun b c => φ (b * c) = φ b * φ c)
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun f h => ?_) b c
    rw [← hj.map_convolve, hφ, hφ, hφ, hk.map_convolve]
  · refine hj.denseRange.induction_on (p := fun b => φ (star b) = star (φ b)) b
      (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
    rw [← hj.map_involution, hφ, hφ, hk.map_involution]
  · refine hj.denseRange.induction_on (p := fun b => ψ b = φ b) b
      (isClosed_eq (AddMonoidHomClass.continuous_of_bound ψ 1 fun b => by
        rw [one_mul]
        exact NonUnitalStarAlgHom.norm_apply_le ψ b) φ.continuous) fun f => ?_
    rw [hψ, hφ]

end IsCrossedProduct

end FurtherNotions.CrossedProduct
