/-
The tensor product of two graded algebras as a graded algebra.
-/
import Canon.Lemmas.LinearAlgebra.TensorGrading
import Mathlib.Algebra.Algebra.Operations
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The grading of a tensor product of graded algebras

For algebras `A` and `B` over a commutative ring `k`, graded by an additive commutative group,
the tensor product `A ⊗ B` is graded by the total degree (`Submodule.tensorGrading`): its part
of degree `x` is spanned by the tensors `a ⊗ b` of homogeneous elements whose degrees add up
to `x`. This file shows that the total degree makes `A ⊗ B` a graded algebra.

## Main definitions

* `Submodule.tensorGrading.instGradedMonoid`: the total degree is compatible with the
  multiplication of `A ⊗ B`.
* `Submodule.tensorGrading.instGradedAlgebra`: the total degree makes `A ⊗ B` a graded
  algebra.
-/

open TensorProduct

namespace Submodule

variable {k : Type*} [CommRing k] {Λ : Type*} [AddCommGroup Λ] [DecidableEq Λ]
  {A B : Type*} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  (𝒜 : Λ → Submodule k A) (ℬ : Λ → Submodule k B)

/-- The total degree is compatible with the multiplication of `A ⊗ B`: the unit has degree
`0` and a product of elements of degrees `x` and `y` has degree `x + y`. -/
instance tensorGrading.instGradedMonoid [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ] :
    SetLike.GradedMonoid (tensorGrading 𝒜 ℬ) where
  one_mem := by
    have h := tmul_mem_tensorGrading (k := k) (SetLike.GradedOne.one_mem (A := 𝒜))
      (SetLike.GradedOne.one_mem (A := ℬ))
    rwa [add_zero] at h
  mul_mem x y s t hs ht := by
    have h := Submodule.mul_mem_mul hs ht
    rw [tensorGrading, tensorGrading, Submodule.span_mul_span] at h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨_, ⟨a, b, rfl, v, hv, w, hw, rfl⟩, _, ⟨a', b', rfl, v', hv', w', hw', rfl⟩, rfl⟩
    have h1 := tmul_mem_tensorGrading (k := k) (SetLike.mul_mem_graded hv hv')
      (SetLike.mul_mem_graded hw hw')
    have h2 : a + a' + (b + b') = a + b + (a' + b') := by abel
    rw [h2, ← Algebra.TensorProduct.tmul_mul_tmul] at h1
    exact h1

/-- The tensor product of two graded algebras is a graded algebra for the total degree: it is
the internal direct sum of its parts, which determines the decomposition. -/
noncomputable instance tensorGrading.instGradedAlgebra [GradedAlgebra 𝒜] [GradedAlgebra ℬ] :
    GradedAlgebra (tensorGrading 𝒜 ℬ) where
  toGradedMonoid := tensorGrading.instGradedMonoid 𝒜 ℬ
  toDecomposition :=
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (iSupIndep_tensorGrading (DirectSum.Decomposition.isInternal 𝒜)
        (DirectSum.Decomposition.isInternal ℬ))
      (iSup_tensorGrading (DirectSum.Decomposition.isInternal 𝒜).submodule_iSup_eq_top
        (DirectSum.Decomposition.isInternal ℬ).submodule_iSup_eq_top)).chooseDecomposition

end Submodule
