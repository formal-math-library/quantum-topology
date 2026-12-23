/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# The action of the four-group on the `2 × 2` matrices by the Pauli matrices

The group `{±1} × {±1}` acts on the algebra of the complex `2 × 2` matrices: the element
`(ε₁, ε₂)` acts by conjugation with `X^a Z^b`, where `ε₁ = (-1)^a`, `ε₂ = (-1)^b` and `X`, `Z`
are the Pauli matrices.  As `Z X = - X Z`, the matrices `X^a Z^b` form a projective
representation of the group that is not a representation up to scalars, but conjugation by them
is an action.
-/

open Matrix

namespace KTheory

/-- The Pauli matrix `X`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli matrix `Z`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The square of the Pauli matrix `X` is the identity. -/
theorem pauliX_mul_pauliX : pauliX * pauliX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

/-- The square of the Pauli matrix `Z` is the identity. -/
theorem pauliZ_mul_pauliZ : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- The Pauli matrices `X` and `Z` anticommute. -/
theorem pauliZ_mul_pauliX : pauliZ * pauliX = -(pauliX * pauliZ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrix `A^a` for the sign `ε = (-1)^a`: the identity for `ε = 1` and `A` for
`ε = -1`. -/
def signPower (A : Matrix (Fin 2) (Fin 2) ℂ) (ε : ℤˣ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if ε = 1 then 1 else A

/-- For the sign `1` the matrix `A^a` is the identity. -/
theorem signPower_one (A : Matrix (Fin 2) (Fin 2) ℂ) : signPower A 1 = 1 :=
  if_pos rfl

/-- For the sign `-1` the matrix `A^a` is `A`. -/
theorem signPower_neg_one (A : Matrix (Fin 2) (Fin 2) ℂ) : signPower A (-1) = A :=
  if_neg (by decide)

/-- For a matrix `A` with `A² = 1`, the matrix of a product of two signs is the product of the
matrices of the signs. -/
theorem signPower_mul {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A * A = 1) (ε ε' : ℤˣ) :
    signPower A (ε * ε') = signPower A ε * signPower A ε' := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl <;>
    simp [signPower_one, signPower_neg_one, hA]

/-- For a matrix `A` with `A² = 1`, the square of the matrix of a sign is the identity. -/
theorem signPower_mul_self {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A * A = 1) (ε : ℤˣ) :
    signPower A ε * signPower A ε = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [signPower_one, signPower_neg_one, hA]

/-- The matrices `Z^b` and `X^a` commute up to a sign. -/
theorem signPower_pauliZ_mul_signPower_pauliX (ε ε' : ℤˣ) :
    ∃ c : ℂ, c * c = 1 ∧
      signPower pauliZ ε * signPower pauliX ε' =
        c • (signPower pauliX ε' * signPower pauliZ ε) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl
  · exact ⟨1, by simp, by simp [signPower_one]⟩
  · exact ⟨1, by simp, by simp [signPower_one]⟩
  · exact ⟨1, by simp, by simp [signPower_one]⟩
  · exact ⟨-1, by simp, by simp [signPower_neg_one, pauliZ_mul_pauliX]⟩

/-- Conjugation by `X^a Z^b` as a map of the algebra of `2 × 2` matrices. -/
def pauliConj (g : ℤˣ × ℤˣ) : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun m := signPower pauliX g.1 * signPower pauliZ g.2 * m *
    (signPower pauliZ g.2 * signPower pauliX g.1)
  map_one' := by
    rw [Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc (signPower pauliZ g.2),
      signPower_mul_self pauliZ_mul_pauliZ, Matrix.one_mul, signPower_mul_self pauliX_mul_pauliX]
  map_mul' a b := by
    have h : signPower pauliZ g.2 * signPower pauliX g.1 *
        (signPower pauliX g.1 * signPower pauliZ g.2) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (signPower pauliX g.1),
        signPower_mul_self pauliX_mul_pauliX, Matrix.one_mul,
        signPower_mul_self pauliZ_mul_pauliZ]
    calc signPower pauliX g.1 * signPower pauliZ g.2 * (a * b) *
          (signPower pauliZ g.2 * signPower pauliX g.1)
        = signPower pauliX g.1 * signPower pauliZ g.2 * a * 1 * b *
          (signPower pauliZ g.2 * signPower pauliX g.1) := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by
          rw [← h]
          simp only [Matrix.mul_assoc]
  map_zero' := by simp only [Matrix.mul_zero, Matrix.zero_mul]
  map_add' a b := by simp only [Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_assoc, ← Matrix.mul_assoc (signPower pauliZ g.2),
      signPower_mul_self pauliZ_mul_pauliZ, Matrix.one_mul, signPower_mul_self pauliX_mul_pauliX]

/-- Conjugations by elements that commute up to a scalar of square one compose. -/
theorem conj_mul_conj_of_commute {A : Type*} [Ring A] [Algebra ℂ A] (x x' z z' m : A) (c : ℂ)
    (hc : c * c = 1) (h₁ : z * x' = c • (x' * z)) (h₂ : z * z' = z' * z)
    (h₃ : x * x' = x' * x) :
    x * x' * (z * z') * m * (z * z' * (x * x')) =
      x * z * (x' * z' * m * (z' * x')) * (z * x) := by
  have h₁' : x' * z = c • (z * x') := by rw [h₁, smul_smul, hc, one_smul]
  have hr : z * z' * (x * x') = z' * (z * x') * x := by
    rw [h₂, h₃]
    simp only [mul_assoc]
  have hl : x * x' * (z * z') = x * (x' * z) * z' := by simp only [mul_assoc]
  have key : x * (x' * z) * z' * m * (z' * (z * x') * x) =
      x * (z * x') * z' * m * (z' * (x' * z) * x) := by
    rw [h₁']
    simp only [mul_smul_comm, smul_mul_assoc]
  rw [hr, hl, key]
  simp only [mul_assoc]

/-- The action of the four-group `{±1} × {±1}` on the algebra of the complex `2 × 2` matrices
in which `(ε₁, ε₂)` acts by conjugation with `X^a Z^b`, for `ε₁ = (-1)^a` and `ε₂ = (-1)^b`. -/
def pauliAction : ℤˣ × ℤˣ →* (Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) where
  toFun := pauliConj
  map_one' := by
    ext m : 1
    simp only [pauliConj, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Prod.fst_one, Prod.snd_one, signPower_one, Matrix.one_mul, Matrix.mul_one, AlgHom.one_apply]
  map_mul' g h := by
    ext m : 1
    obtain ⟨c, hc, hcomm⟩ := signPower_pauliZ_mul_signPower_pauliX g.2 h.1
    simp only [pauliConj, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Prod.fst_mul, Prod.snd_mul, signPower_mul pauliX_mul_pauliX, signPower_mul pauliZ_mul_pauliZ,
      AlgHom.mul_apply]
    refine conj_mul_conj_of_commute _ _ _ _ m c hc hcomm ?_ ?_
    · rw [← signPower_mul pauliZ_mul_pauliZ, ← signPower_mul pauliZ_mul_pauliZ, mul_comm]
    · rw [← signPower_mul pauliX_mul_pauliX, ← signPower_mul pauliX_mul_pauliX, mul_comm]

/-- A character `χ` of a group as a representation by `1 × 1` matrices. -/
def characterRep {G : Type*} [Group G] (χ : G →* ℂ) : G →* Matrix (Fin 1) (Fin 1) ℂ :=
  (Matrix.scalar (Fin 1)).toMonoidHom.comp χ

/-- The representation of a character `χ` takes `g` to the `1 × 1` matrix with entry `χ g`. -/
theorem characterRep_apply {G : Type*} [Group G] (χ : G →* ℂ) (g : G) :
    characterRep χ g = Matrix.scalar (Fin 1) (χ g) :=
  rfl

/-- The representation of a continuous character is continuous. -/
theorem continuous_characterRep {G : Type*} [Group G] [TopologicalSpace G] {χ : G →* ℂ}
    (hχ : Continuous χ) : Continuous (characterRep χ) := by
  refine continuous_matrix fun i j => ?_
  simp only [characterRep_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs
  · exact hχ
  · exact continuous_const

/-- The character `(ε₁, ε₂) ↦ ε₁` of the four-group. -/
def fstCharacter : ℤˣ × ℤˣ →* ℂ :=
  ((Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ)).comp (MonoidHom.fst ℤˣ ℤˣ)

/-- The character `(ε₁, ε₂) ↦ ε₂` of the four-group. -/
def sndCharacter : ℤˣ × ℤˣ →* ℂ :=
  ((Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ)).comp (MonoidHom.snd ℤˣ ℤˣ)

/-- The value of the first character at `(ε₁, ε₂)` is `ε₁`. -/
theorem fstCharacter_apply (g : ℤˣ × ℤˣ) : fstCharacter g = ((g.1 : ℤ) : ℂ) :=
  rfl

/-- The value of the second character at `(ε₁, ε₂)` is `ε₂`. -/
theorem sndCharacter_apply (g : ℤˣ × ℤˣ) : sndCharacter g = ((g.2 : ℤ) : ℂ) :=
  rfl

/-- Conjugation by `X^a Z^b` multiplies the Pauli matrix `X` by the sign `ε₂ = (-1)^b`. -/
theorem pauliAction_pauliX (g : ℤˣ × ℤˣ) : pauliAction g pauliX = sndCharacter g • pauliX := by
  obtain ⟨ε₁, ε₂⟩ := g
  change signPower pauliX ε₁ * signPower pauliZ ε₂ * pauliX *
    (signPower pauliZ ε₂ * signPower pauliX ε₁) = ((ε₂ : ℤ) : ℂ) • pauliX
  rcases Int.units_eq_one_or ε₁ with rfl | rfl <;> rcases Int.units_eq_one_or ε₂ with rfl | rfl <;>
    simp only [signPower_one, signPower_neg_one] <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Conjugation by `X^a Z^b` multiplies the Pauli matrix `Z` by the sign `ε₁ = (-1)^a`. -/
theorem pauliAction_pauliZ (g : ℤˣ × ℤˣ) : pauliAction g pauliZ = fstCharacter g • pauliZ := by
  obtain ⟨ε₁, ε₂⟩ := g
  change signPower pauliX ε₁ * signPower pauliZ ε₂ * pauliZ *
    (signPower pauliZ ε₂ * signPower pauliX ε₁) = ((ε₁ : ℤ) : ℂ) • pauliZ
  rcases Int.units_eq_one_or ε₁ with rfl | rfl <;> rcases Int.units_eq_one_or ε₂ with rfl | rfl <;>
    simp only [signPower_one, signPower_neg_one] <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

end KTheory
