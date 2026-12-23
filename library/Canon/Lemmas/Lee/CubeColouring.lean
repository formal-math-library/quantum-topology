import Canon.Lemmas.Khovanov.CubeBasisChange
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.LinearCombination

/-!
# Diagonal structure constants on the cube of resolutions

Diagonal structure constants on the cube of resolutions, and the change of basis on chains.

In the basis of idempotents of `ℚ[x]/(x² - 1)` the multiplication and the comultiplication are
diagonal: a merge keeps two circles of one colour and kills the others, a split keeps the colour
on both new circles.  This file defines such structure constants, and turns the change of basis
of `Canon.Lemmas.Khovanov.CubeBasisChange` into a linear equivalence of the rational chain module
that conjugates the incidence matrices of two systems of structure constants.
-/

namespace KhovanovB

namespace CubeCommutes

open Finset

section Delta

/-- Diagonal structure constants of a multiplication on the basis `false`, `true`: the product of
a basis vector with itself is `μ` times that vector, and the product of the two basis vectors is
zero. -/
def deltaMul (μ : Bool → ℤ) (a b r : Bool) : ℤ := if a = b ∧ b = r then μ a else 0

/-- Diagonal structure constants of a comultiplication on the basis `false`, `true`: a basis
vector goes to `ν` times its tensor square. -/
def deltaComul (ν : Bool → ℤ) (a r₁ r₂ : Bool) : ℤ := if a = r₁ ∧ a = r₂ then ν a else 0

end Delta

section Homology

variable {n : ℕ} {X : Type*} [Fintype X]
  {Circ : (Fin n → Bool) → Type*} [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)]

/-- The incidence matrix of an abstract cube of resolutions, with rational entries. -/
def cubeMatrix (circleOf : ∀ s, X → Circ s) (p q : Fin n → X) (m Δ : Bool → Bool → Bool → ℤ) :
    Matrix (Σ s : Fin n → Bool, Circ s → Bool) (Σ s : Fin n → Bool, Circ s → Bool) ℚ :=
  Matrix.of fun x y => ((cubeIncidence circleOf p q m Δ x y : ℤ) : ℚ)

variable (Circ) in
/-- The matrix of the change of basis `hadamard` on enhanced states, with rational entries. -/
def transferMatrix :
    Matrix (Σ s : Fin n → Bool, Circ s → Bool) (Σ s : Fin n → Bool, Circ s → Bool) ℚ :=
  Matrix.of fun x y => ((transfer hadamard x y : ℤ) : ℚ)

/-- The change of basis `hadamard` conjugates the incidence matrix of structure constants
`(m, Δ)` into that of `(m', Δ')` when it intertwines the structure constants. -/
theorem cubeMatrix_mul_transferMatrix (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    {m m' Δ Δ' : Bool → Bool → Bool → ℤ}
    (Hm : ∀ a b γ, ∑ r, m a b r * hadamard r γ =
      ∑ r₁, ∑ r₂, m' r₁ r₂ γ * (hadamard a r₁ * hadamard b r₂))
    (HΔ : ∀ a γ₁ γ₂, ∑ r₁, ∑ r₂, Δ a r₁ r₂ * (hadamard r₁ γ₁ * hadamard r₂ γ₂) =
      ∑ r, Δ' r γ₁ γ₂ * hadamard a r) :
    cubeMatrix circleOf p q m Δ * transferMatrix Circ =
      transferMatrix Circ * cubeMatrix circleOf p q m' Δ' := by
  ext x z
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have h := cubeIncidence_mul_transfer circleOf p q hsurj hMS Hm HΔ x z
  have h' := congrArg (Int.cast : ℤ → ℚ) h
  rw [Int.cast_sum, Int.cast_sum] at h'
  simp only [Int.cast_mul] at h'
  exact h'

/-- The square of the matrix of the change of basis `hadamard` is diagonal, with the entry `2 ^ k`
at an enhanced state whose smoothing has `k` circles. -/
theorem transferMatrix_mul_self :
    transferMatrix Circ * transferMatrix Circ =
      Matrix.diagonal fun x : Σ s : Fin n → Bool, Circ s → Bool =>
        (2 : ℚ) ^ Fintype.card (Circ x.1) := by
  ext x z
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  have h := sum_transfer_hadamard_mul x z
  have h' := congrArg (Int.cast : ℤ → ℚ) h
  rw [Int.cast_sum] at h'
  simp only [Int.cast_mul] at h'
  rw [show (∑ y, transferMatrix Circ x y * transferMatrix Circ y z) =
    ∑ y, ((transfer hadamard x y : ℤ) : ℚ) * ((transfer hadamard y z : ℤ) : ℚ) from rfl, h']
  split_ifs <;> simp

variable (Circ) in
/-- The change of basis `hadamard` on enhanced states, as a linear equivalence of the rational
chain module. -/
noncomputable def transferEquiv :
    ((Σ s : Fin n → Bool, Circ s → Bool) → ℚ) ≃ₗ[ℚ] ((Σ s : Fin n → Bool, Circ s → Bool) → ℚ) :=
  have h1 : (Matrix.diagonal fun x : Σ s : Fin n → Bool, Circ s → Bool =>
      ((2 : ℚ) ^ Fintype.card (Circ x.1))⁻¹) * transferMatrix Circ * transferMatrix Circ = 1 := by
    rw [Matrix.mul_assoc, transferMatrix_mul_self, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext x
    exact inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)
  have h2 : transferMatrix Circ * ((Matrix.diagonal fun x : Σ s : Fin n → Bool, Circ s → Bool =>
      ((2 : ℚ) ^ Fintype.card (Circ x.1))⁻¹) * transferMatrix Circ) = 1 :=
    mul_eq_one_comm.1 h1
  LinearEquiv.ofLinearMap (Matrix.vecMulLinear (transferMatrix Circ))
    (Matrix.vecMulLinear ((Matrix.diagonal fun x : Σ s : Fin n → Bool, Circ s → Bool =>
      ((2 : ℚ) ^ Fintype.card (Circ x.1))⁻¹) * transferMatrix Circ))
    (LinearMap.ext fun v => by
      change Matrix.vecMul (Matrix.vecMul v _) _ = v
      rw [Matrix.vecMul_vecMul, h1, Matrix.vecMul_one])
    (LinearMap.ext fun v => by
      change Matrix.vecMul (Matrix.vecMul v _) _ = v
      rw [Matrix.vecMul_vecMul, h2, Matrix.vecMul_one])

/-- The linear equivalence `transferEquiv` is multiplication by the matrix of `hadamard`. -/
theorem transferEquiv_apply (v : (Σ s : Fin n → Bool, Circ s → Bool) → ℚ) :
    transferEquiv Circ v = Matrix.vecMul v (transferMatrix Circ) :=
  rfl


end Homology

end CubeCommutes

end KhovanovB