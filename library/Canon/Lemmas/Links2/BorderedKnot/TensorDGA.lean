import Canon.BorderedFloer.GroundedAlgebra
import Canon.BorderedKnot.SliceAlgebra
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The tensor product of the algebras of two slices

The tensor product is a differential algebra over the ring spanned by the products of an idempotent
of either factor.
-/

namespace Published2.BorderedKnot.Terms

open _root_.BorderedKnot SliceAlgebra
open scoped TensorProduct

variable {m k m₂ k₂ m₁ k₁ : ℕ} {S S₂ S₁ : Finset ℕ}

/-- The algebra of a slice as an algebra over the field with two elements. -/
noncomputable abbrev fieldAlgebra : Algebra SliceField (SliceAlgebra m k S) :=
  Algebra.ofModule (fun r a b => by simp only [mul_def, map_smul, LinearMap.smul_apply])
    fun r a b => by simp only [mul_def, map_smul]

attribute [local instance] fieldAlgebra

theorem idempotent_mul_idempotent (x y : IdemState m k) :
    (idempotent x * idempotent y : SliceAlgebra m k S) = if x = y then idempotent x else 0 := by
  rw [idempotent, idempotent, mul_def, mulHom_basisElem, mul_idem]
  by_cases h : x = y
  · rw [if_pos (show (PureElement.idem x).right = y from h), if_pos h]
    rfl
  · rw [if_neg (show (PureElement.idem x).right ≠ y from h), if_neg h]
    rfl

theorem idempotent_ne_zero (x : IdemState m k) : (idempotent x : SliceAlgebra m k S) ≠ 0 :=
  Finsupp.single_ne_zero.2 one_ne_zero

theorem differential_idempotent (x : IdemState m k) :
    differential (idempotent x : SliceAlgebra m k S) = 0 := by
  rw [idempotent, differential_basisElem]
  exact Finset.sum_empty

/-- The tensor product of the algebras of two slices. -/
noncomputable def tensorDGA (m₂ k₂ : ℕ) (S₂ : Finset ℕ) (m₁ k₁ : ℕ) (S₁ : Finset ℕ) :
    BorderedFloer.GroundedDGA (SliceAlgebra m₂ k₂ S₂ ⊗[SliceField] SliceAlgebra m₁ k₁ S₁)
      (IdemState m₂ k₂ × IdemState m₁ k₁) where
  d := differential.rTensor _ + differential.lTensor _
  d_d a := by
    have char : ∀ a : SliceAlgebra m₂ k₂ S₂ ⊗[SliceField] SliceAlgebra m₁ k₁ S₁, a + a = 0 :=
      ZModModule.add_self
    induction a with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | tmul a b => simp [differential_differential, char]
  d_mul a b := by
    induction a with
    | zero => simp
    | add a a' ha ha' => simp only [add_mul, map_add, ha, ha']; abel
    | tmul a a' =>
      induction b with
      | zero => simp
      | add b b' hb hb' => simp only [mul_add, map_add, hb, hb']; abel
      | tmul b b' =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.add_apply,
          LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, differential_mul, TensorProduct.add_tmul,
          TensorProduct.tmul_add, add_mul, mul_add]
        abel
  ι p := idempotent p.1 ⊗ₜ idempotent p.2
  ι_mul_ι p q := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, idempotent_mul_idempotent, idempotent_mul_idempotent]
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2, Prod.ext_iff]
  sum_ι := by
    rw [Fintype.sum_prod_type]
    simp only [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul]
    rfl
  d_ι p := by simp [differential_idempotent]
  ι_ne_zero p h := by
    let sum {m k : ℕ} {S : Finset ℕ} : SliceAlgebra m k S →ₗ[SliceField] SliceField :=
      extend fun _ => 1
    have key := congrArg (fun a => TensorProduct.lid _ _ (TensorProduct.map sum sum a)) h
    simp [sum, idempotent] at key

end Published2.BorderedKnot.Terms
