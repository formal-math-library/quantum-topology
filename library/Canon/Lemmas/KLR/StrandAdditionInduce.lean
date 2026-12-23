import Canon.GradedModule.Restriction
import Canon.KLR.TensorProductGrading
import Canon.Lemmas.GradedModule.Examples
import Canon.Lemmas.KLR.OneStrandDegrees
import Canon.Lemmas.KLR.StrandAddition
import Canon.Lemmas.KTheory.Induction

/-!
# Induced modules and the addition of a black strand

Facts on the induction of graded modules along a homomorphism `φ : A → B` of graded rings, and
along the homomorphism `ν_i : T^λ_0 → T^λ_i` of Webster's tensor product algebras, for one red
strand, that adds a black strand with label `i` to the block without black strands.

* `GradedModuleCatB.induceMk_regular_one_one_ne_zero`: in the module induced from the regular
  module, the class of `1 ⊗ 1` is not zero when `φ 1 ≠ 0`.
* `KLR.TensorProductAlgebra.induceMk_addStrand_one_one_ne_zero`: for one red strand with
  weight `λ` and `λ^i ≠ 0`, the class of `1 ⊗ 1` in the module induced from `T^λ_0` along
  `ν_i` is not zero.
-/

universe u v w w'

open TensorProduct

namespace GradedModuleCatB

variable {A B : Type u} [Ring A] [Ring B] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {τ : Type w'} [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℤ → σ} [GradedRing 𝒜]
  {ℬ : ℤ → τ} [GradedRing ℬ] (φ : A →ₙ+* B)

/-- The `B`-linear map `b ⊗ a ↦ b φ(a)` from the module induced from the regular module of
`A` to `B`. -/
noncomputable def induceRegularMul :
    (B ⊗[ℤ] regular 𝒜) ⧸ induceRel φ (regular 𝒜) →ₗ[B] B :=
  induceLift φ (M := regular 𝒜) (X := B) (φ : A →+ B) fun a m => map_mul φ a m

/-- In the module induced from the regular module of `A`, the class of `1 ⊗ 1` is not zero
when `φ 1` is not zero. -/
theorem induceMk_regular_one_one_ne_zero (h : φ 1 ≠ 0) :
    induceMk φ (regular 𝒜) (1 : B) (1 : A) ≠ 0 := by
  intro h0
  have h1 : induceRegularMul φ (induceMk φ (regular 𝒜) (1 : B) (1 : A)) = 1 * φ 1 := rfl
  rw [h0, map_zero, one_mul] at h1
  exact h h1.symm

end GradedModuleCatB

namespace KLR

namespace TensorProductAlgebra

open GradedModuleCatB

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  (lam : Fin 1 → I → ℕ) (i : I)

/-- With one red strand, the block of `0 + {i}` is zero when `λ^i = 0`. -/
theorem subsingleton_zero_add (h : lam 0 i = 0) :
    Subsingleton (TensorProductAlgebra Q lam ((0 : Multiset I) + {i})) := by
  rw [zero_add]
  exact subsingleton_oneStrand Q lam i h

/-- With one red strand, the block of `0 + {i}` is not zero when `λ^i ≠ 0`. -/
theorem nontrivial_zero_add [Nontrivial k] (h : lam 0 i ≠ 0) :
    Nontrivial (TensorProductAlgebra Q lam ((0 : Multiset I) + {i})) := by
  rw [zero_add]
  refine ⟨⟨1, 0, fun h1 => ?_⟩⟩
  exact oneDot_pow_ne_zero Q lam i (Nat.pos_of_ne_zero h) (by rw [pow_zero]; exact h1)

variable (c : I → I → ℤ) (d : I → ℤ) [Fact (KLRAlgebra.IsHomogeneous c Q)]
  [Fact (∀ i, c i i = 2 * d i)]

/-- In the module induced from the regular module of `T^λ_0 = k` along the addition of a black
strand with label `i`, the class of `1 ⊗ 1` is not zero when `λ^i ≠ 0`. -/
theorem induceMk_addStrand_one_one_ne_zero [Nontrivial k] (h : lam 0 i ≠ 0)
    (hφ : ∀ n, ∀ x ∈ grading c d Q lam (0 : Multiset I) n,
      (addStrand Q lam (0 : Multiset I) i :
        TensorProductAlgebra Q lam (0 : Multiset I) →ₙ+*
          TensorProductAlgebra Q lam ((0 : Multiset I) + {i}))
        x ∈ grading c d Q lam ((0 : Multiset I) + {i}) n) :
    induceMk (addStrand Q lam (0 : Multiset I) i :
        TensorProductAlgebra Q lam (0 : Multiset I) →ₙ+*
          TensorProductAlgebra Q lam ((0 : Multiset I) + {i}))
      (regular (grading c d Q lam (0 : Multiset I))) 1
      (1 : TensorProductAlgebra Q lam (0 : Multiset I)) ≠
        (0 : (induce (addStrand Q lam (0 : Multiset I) i :
          TensorProductAlgebra Q lam (0 : Multiset I) →ₙ+*
            TensorProductAlgebra Q lam ((0 : Multiset I) + {i})) hφ).obj
          (regular (grading c d Q lam (0 : Multiset I)))) := by
  have := nontrivial_zero_add Q lam i h
  refine induceMk_regular_one_one_ne_zero _ ?_
  show addStrand Q lam (0 : Multiset I) i 1 ≠ 0
  rw [addStrand_zero_one]
  exact one_ne_zero

end TensorProductAlgebra

end KLR
