/-
Products of elements of the two factors in a graded tensor product of superalgebras.
-/
import Mathlib.LinearAlgebra.TensorProduct.Graded.Internal
import Mathlib.Data.ZMod.Basic

/-!
# Signs in graded tensor products of `ZMod 2`-graded algebras

Mathlib writes the sign of the graded tensor product as a power of `-1` in the units of `ℤ` with
an exponent in `ZMod 2`.  The Lie superalgebra files write it as `(-1 : R) ^ (i.val * j.val)`.
This file translates between the two and records the products of elements of the two factors.

* `LieSuper.uzpow_smul_eq`: the translation of signs.
* `LieSuper.includeLeft_mul_includeRight`, `LieSuper.includeRight_mul_includeLeft`: the products
  `(a ⊗ 1) (1 ⊗ b) = a ⊗ b` and `(1 ⊗ b) (a ⊗ 1) = (-1)^(|a| |b|) a ⊗ b`.
* `LieSuper.tmul_even_mul_tmul`: `(a ⊗ b) (a' ⊗ b') = a a' ⊗ b b'` when `b` is even.
* `LieSuper.tmul_mul_tmul_of_mem`: `(a ⊗ b) (a' ⊗ b') = (-1)^(|b| |a'|) a a' ⊗ b b'` for
  homogeneous `b` and `a'`.
-/

namespace LieSuper

open scoped TensorProduct

/-- The Koszul sign of Mathlib, an integer unit with exponent in `ZMod 2`, is the integer
`(-1) ^ (i.val * j.val)`. -/
theorem uzpow_val (i j : ZMod 2) :
    (((-1 : ℤˣ) ^ (i * j) : ℤˣ) : ℤ) = (-1 : ℤ) ^ (i.val * j.val) := by
  revert i j
  decide

/-- The Koszul sign of Mathlib acts on a module as the scalar `(-1) ^ (i.val * j.val)`. -/
theorem uzpow_smul_eq {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (i j : ZMod 2) (m : M) :
    ((-1 : ℤˣ) ^ (i * j)) • m = (-1 : R) ^ (i.val * j.val) • m := by
  rw [Units.smul_def, uzpow_val, ← Int.cast_smul_eq_zsmul R]
  simp

/-- The sign `(-1) ^ i` of a degree `i` is multiplicative: degrees add in `ZMod 2`. -/
theorem neg_one_pow_val_add {R : Type*} [CommRing R] (i j : ZMod 2) :
    (-1 : R) ^ (i + j).val = (-1 : R) ^ i.val * (-1 : R) ^ j.val := by
  have key : ∀ k : ZMod 2, k = 0 ∨ k = 1 := by decide
  rcases key i with rfl | rfl <;> rcases key j with rfl | rfl
  · simp
  · simp
  · simp
  · rw [show (1 + 1 : ZMod 2) = 0 from rfl]
    simp [ZMod.val_one]

/-- The Koszul sign squares to one. -/
theorem neg_one_pow_mul_self {R : Type*} [CommRing R] (i j : ZMod 2) :
    (-1 : R) ^ (i.val * j.val) * (-1 : R) ^ (i.val * j.val) = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  simp

section Graded

variable {R : Type*} [CommRing R] {A : Type*} {B : Type*} [Ring A] [Ring B] [Algebra R A]
  [Algebra R B] (𝒜 : ZMod 2 → Submodule R A) (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra 𝒜]
  [GradedAlgebra ℬ]

/-- In a graded tensor product, an element of the left factor times an element of the right
factor is their tensor product. -/
theorem includeLeft_mul_includeRight (a : A) (b : B) :
    GradedTensorProduct.includeLeft 𝒜 ℬ a * GradedTensorProduct.includeRight 𝒜 ℬ b =
      a ᵍ⊗ₜ[R] b := by
  simp only [GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply]
  exact GradedTensorProduct.tmul_one_mul_one_tmul 𝒜 ℬ a b

/-- In a graded tensor product, a homogeneous element of the right factor times a homogeneous
element of the left factor is their tensor product up to the Koszul sign. -/
theorem includeRight_mul_includeLeft {i j : ZMod 2} {a : A} {b : B} (ha : a ∈ 𝒜 i)
    (hb : b ∈ ℬ j) :
    GradedTensorProduct.includeRight 𝒜 ℬ b * GradedTensorProduct.includeLeft 𝒜 ℬ a =
      (-1 : R) ^ (j.val * i.val) • (a ᵍ⊗ₜ[R] b : 𝒜 ᵍ⊗[R] ℬ) := by
  simp only [GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply]
  have h := GradedTensorProduct.tmul_coe_mul_coe_tmul (R := R) 𝒜 ℬ (1 : A) ⟨b, hb⟩ ⟨a, ha⟩
    (1 : B)
  simp only [one_mul, mul_one] at h
  rw [h, uzpow_smul_eq (R := R)]

/-- In a graded tensor product, a product whose first factor has an even element on the right
is computed factor by factor, without a sign. -/
theorem tmul_even_mul_tmul (a : A) {b : B} (hb : b ∈ ℬ 0) (a' : A) (b' : B) :
    (a ᵍ⊗ₜ[R] b : 𝒜 ᵍ⊗[R] ℬ) * (a' ᵍ⊗ₜ[R] b') = (a * a') ᵍ⊗ₜ[R] (b * b') := by
  induction a' using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero =>
    simp only [GradedTensorProduct.tmul, mul_zero, TensorProduct.zero_tmul, map_zero]
  | homogeneous c =>
    exact GradedTensorProduct.tmul_zero_coe_mul_coe_tmul 𝒜 ℬ a ⟨b, hb⟩ c b'
  | add c d hc hd =>
    simp only [GradedTensorProduct.tmul, mul_add, TensorProduct.add_tmul, map_add] at hc hd ⊢
    rw [hc, hd]

/-- In a graded tensor product, a product whose inner factors are homogeneous is computed factor
by factor, up to the Koszul sign of the inner factors. -/
theorem tmul_mul_tmul_of_mem (a : A) {i j : ZMod 2} {b : B} (hb : b ∈ ℬ j) {a' : A}
    (ha' : a' ∈ 𝒜 i) (b' : B) :
    (a ᵍ⊗ₜ[R] b : 𝒜 ᵍ⊗[R] ℬ) * (a' ᵍ⊗ₜ[R] b') =
      (-1 : R) ^ (j.val * i.val) • ((a * a') ᵍ⊗ₜ[R] (b * b') : 𝒜 ᵍ⊗[R] ℬ) := by
  have h := GradedTensorProduct.tmul_coe_mul_coe_tmul (R := R) 𝒜 ℬ a ⟨b, hb⟩ ⟨a', ha'⟩ b'
  rw [h, uzpow_smul_eq (R := R)]

end Graded

end LieSuper
