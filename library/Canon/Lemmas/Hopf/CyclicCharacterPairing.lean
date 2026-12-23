/-
The Hopf links of the groups of order two and three: their characters paired on the monodromy
of an R-matrix.
-/
import Canon.Lemmas.Hopf.CharacterPairing
import Canon.Lemmas.Hopf.CyclicThree
import Canon.Lemmas.Hopf.LeftDualCoeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The characters of the group of order three on the monodromy of its R-matrix

Let `ζ` be a root of `X² + X + 1` in a field `K` in which `3` is invertible, and let
`R = ⅓ ∑ ζ^(-a b) g^a ⊗ g^b` be the R-matrix of the group algebra of `ℤ/3` with generator `g`.
The group has the three characters `χ_a : g ↦ ζ^a`.

* `Hopf.CyclicThree.powerCharacter`: the character `χ_a`, as a homomorphism of algebras.
* `Hopf.CyclicThree.poly_pow_pow`: `∑ ζ^(-i j) ζ^(a i) ζ^(b j) = 3 ζ^(a b)`.
* `Hopf.CyclicThree.lift_rMatrix_powerCharacter`: `(χ_a ⊗ χ_b)(R) = ζ^(a b)`.
* `Hopf.CyclicThree.mul'_map_quantumCharacter_monodromy`: the tensor product of the characters
  `χ_a` and `χ_b`, as quantum characters at `1` of one-dimensional representations, takes the
  value `ζ^(2 a b)` on the monodromy `R₂₁ R`.
* `Hopf.CyclicThree.isUnit_of_pow_two_mul`: the matrix `(ζ^(2 a b))` with `a`, `b` in
  `{0, 1, 2}` is invertible.
* `Hopf.CyclicThree.inverse_comm_rMatrix_mul_rMatrix`: the inverse of the monodromy is `R`.

For the group of order two, with generator `g`:

* `Hopf.CyclicTwo.signCharacter`, `Hopf.CyclicTwo.character`: the sign character `g ↦ -1`, and
  the two characters of the group as a family.
-/

open TensorProduct HopfAlgebra

namespace Hopf

namespace CyclicThree

section Polynomial

variable {K : Type*} [CommRing K]

/-- The sum `∑ ζ^(-i j) ζ^(a i) ζ^(b j)` over `i`, `j` in `{0, 1, 2}` is `3 ζ^(a b)`, for a root
`ζ` of `X² + X + 1` and `a`, `b` in `{0, 1, 2}`. -/
theorem poly_pow_pow {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) {a b : ℕ} (ha : a < 3) (hb : b < 3) :
    poly K ζ (ζ ^ a) (ζ ^ b) = 3 * ζ ^ (a * b) := by
  simp only [poly, smul_eq_mul]
  interval_cases a <;> interval_cases b
  · linear_combination 2 * hζ
  · linear_combination (ζ + ζ ^ 2) * hζ
  · linear_combination (ζ ^ 2 + ζ ^ 4) * hζ
  · linear_combination (ζ + ζ ^ 2) * hζ
  · linear_combination (1 - 2 * ζ + 3 * ζ ^ 2 - ζ ^ 3 + ζ ^ 4) * hζ
  · linear_combination (1 - 2 * ζ ^ 2 + 2 * ζ ^ 3 + ζ ^ 4 - ζ ^ 5 + ζ ^ 6) * hζ
  · linear_combination (ζ ^ 2 + ζ ^ 4) * hζ
  · linear_combination (1 - 2 * ζ ^ 2 + 2 * ζ ^ 3 + ζ ^ 4 - ζ ^ 5 + ζ ^ 6) * hζ
  · linear_combination
      (1 - ζ + 2 * ζ ^ 2 - ζ ^ 3 - 2 * ζ ^ 4 + 3 * ζ ^ 5 - ζ ^ 7 + ζ ^ 8) * hζ

/-- The matrix `(ζ^(2 a b))`, with `a` and `b` in `{0, 1, 2}`, is invertible when `ζ` is a root
of `X² + X + 1` and `3` is invertible: its inverse is `⅓ (ζ^(a b))`. -/
theorem isUnit_of_pow_two_mul [Invertible (3 : K)] {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    IsUnit (Matrix.of fun a b : Fin 3 => ζ ^ (2 * ((a : ℕ) * (b : ℕ)))) := by
  refine IsUnit.of_mul_eq_one_right
    ((⅟3 : K) • Matrix.of fun a b : Fin 3 => ζ ^ ((a : ℕ) * (b : ℕ))) ?_
  have h : (Matrix.of fun a b : Fin 3 => ζ ^ ((a : ℕ) * (b : ℕ))) *
      (Matrix.of fun a b : Fin 3 => ζ ^ (2 * ((a : ℕ) * (b : ℕ)))) = (3 : K) • 1 := by
    ext a c
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases a <;> fin_cases c <;>
      simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, smul_eq_mul,
        mul_zero, mul_one, zero_mul, one_mul, pow_zero, Nat.reduceMul, Fin.reduceEq, if_true,
        if_false]
    · ring
    · linear_combination (1 - ζ + ζ ^ 2) * hζ
    · linear_combination (1 - ζ + ζ ^ 3 - ζ ^ 5 + ζ ^ 6) * hζ
    · linear_combination hζ
    · linear_combination (-2 + 2 * ζ - ζ ^ 3 + ζ ^ 4) * hζ
    · linear_combination (1 - ζ + ζ ^ 3 - ζ ^ 4 + ζ ^ 5 - ζ ^ 7 + ζ ^ 8) * hζ
    · linear_combination (1 - ζ + ζ ^ 2) * hζ
    · linear_combination (1 - ζ + ζ ^ 3 - ζ ^ 5 + ζ ^ 6) * hζ
    · linear_combination
        (-2 + 2 * ζ - 2 * ζ ^ 3 + 2 * ζ ^ 4 - ζ ^ 6 + ζ ^ 7 - ζ ^ 9 + ζ ^ 10) * hζ
  rw [Matrix.smul_mul, h, smul_smul, invOf_mul_self, one_smul]

end Polynomial

section Tensor

variable {K A : Type*} [CommRing K] [CommRing A] [HopfAlgebra K A] [Invertible (3 : K)]

/-- The tensor product of two characters `χ`, `χ'` takes the value `⅓ ∑ ζ^(-a b) χ(g)^a χ'(g)^b`
on the tensor `⅓ ∑ ζ^(-a b) g^a ⊗ g^b`. -/
theorem lift_rMatrix (χ χ' : A →ₐ[K] K) (ζ : K) (g : A) :
    Algebra.TensorProduct.lift χ χ' (fun _ _ => Commute.all _ _) (rMatrix K ζ g) =
      ⅟3 * poly K ζ (χ g) (χ' g) := by
  rw [rMatrix, map_smul, tensor, map_poly, Algebra.TensorProduct.lift_tmul,
    Algebra.TensorProduct.lift_tmul, map_one, map_one, mul_one, one_mul, smul_eq_mul]

/-- The inverse of the monodromy `R₂₁ R` of `R = ⅓ ∑ ζ^(-a b) g^a ⊗ g^b` is `R` itself. -/
theorem inverse_comm_rMatrix_mul_rMatrix {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) {g : A}
    (hg3 : g ^ 3 = 1) :
    Ring.inverse (TensorProduct.comm K A A (rMatrix K ζ g) * rMatrix K ζ g) = rMatrix K ζ g := by
  have h1 : rMatrix K ζ g * (TensorProduct.comm K A A (rMatrix K ζ g) * rMatrix K ζ g) = 1 := by
    rw [comm_rMatrix_mul_rMatrix hζ hg3, rMatrix_mul_rMatrix_sq hζ hg3]
  have hu : IsUnit (TensorProduct.comm K A A (rMatrix K ζ g) * rMatrix K ζ g) :=
    IsUnit.of_mul_eq_one_right _ h1
  calc Ring.inverse (TensorProduct.comm K A A (rMatrix K ζ g) * rMatrix K ζ g)
      = rMatrix K ζ g * (TensorProduct.comm K A A (rMatrix K ζ g) * rMatrix K ζ g) *
          Ring.inverse (TensorProduct.comm K A A (rMatrix K ζ g) * rMatrix K ζ g) := by
        rw [h1, one_mul]
    _ = rMatrix K ζ g := by rw [mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]

end Tensor

section GroupAlgebra

universe u

variable (K : Type u) [Field K] {ζ : K}

/-- The character `g ↦ ζ^a` of the group algebra of the group of order three, for a cube root
of unity `ζ`. -/
noncomputable def powerCharacter (hζ3 : ζ ^ 3 = 1) (a : ℕ) :
    MonoidAlgebra K (Multiplicative (ZMod 3)) →ₐ[K] K :=
  MonoidAlgebra.lift K K (Multiplicative (ZMod 3))
    (character K (ζ := ζ ^ a) (by rw [← pow_mul, mul_comm, pow_mul, hζ3, one_pow]))

/-- The character `g ↦ ζ^a` sends the generator to `ζ^a`. -/
theorem powerCharacter_gen (hζ3 : ζ ^ 3 = 1) (a : ℕ) : powerCharacter K hζ3 a (gen K) = ζ ^ a := by
  rw [powerCharacter, gen, MonoidAlgebra.lift_of]
  change (ζ ^ a) ^ (1 : ZMod 3).val = _
  rw [show (1 : ZMod 3).val = 1 from rfl, pow_one]

variable [Invertible (3 : K)]

/-- The tensor product of the characters `g ↦ ζ^a` and `g ↦ ζ^b` takes the value `ζ^(a b)` on
the R-matrix `⅓ ∑ ζ^(-i j) g^i ⊗ g^j`, for `a`, `b` in `{0, 1, 2}`. -/
theorem lift_rMatrix_powerCharacter (hζ : ζ ^ 2 + ζ + 1 = 0) (hζ3 : ζ ^ 3 = 1) {a b : ℕ}
    (ha : a < 3) (hb : b < 3) :
    Algebra.TensorProduct.lift (powerCharacter K hζ3 a) (powerCharacter K hζ3 b)
        (fun _ _ => Commute.all _ _) (rMatrix K ζ (gen K)) = ζ ^ (a * b) := by
  rw [lift_rMatrix, powerCharacter_gen, powerCharacter_gen, poly_pow_pow hζ ha hb,
    invOf_mul_cancel_left]

/-- The Hopf link of the group of order three: the tensor product of the characters `g ↦ ζ^a`
and `g ↦ ζ^b`, as quantum characters at `1` of the one-dimensional representations, takes the
value `ζ^(2 a b)` on the monodromy `R₂₁ R` of the R-matrix `R = ⅓ ∑ ζ^(-i j) g^i ⊗ g^j`. -/
theorem mul'_map_quantumCharacter_monodromy (hζ : ζ ^ 2 + ζ + 1 = 0) (hζ3 : ζ ^ 3 = 1)
    {a b : ℕ} (ha : a < 3) (hb : b < 3) :
    LinearMap.mul' K K
        (TensorProduct.map (quantumCharacter (scalarRep 1 (powerCharacter K hζ3 a)) 1)
          (quantumCharacter (scalarRep 1 (powerCharacter K hζ3 b)) 1)
          (TensorProduct.comm K _ _ (rMatrix K ζ (gen K)) * rMatrix K ζ (gen K))) =
      ζ ^ (2 * (a * b)) := by
  rw [mul'_map_quantumCharacter_scalarRep, map_one, map_one, one_mul, one_mul, comm_rMatrix,
    map_mul, lift_rMatrix_powerCharacter K hζ hζ3 ha hb, ← pow_two, ← pow_mul, mul_comm]

/-- The tensor product of the characters `g ↦ ζ^a` and `g ↦ ζ^b`, as quantum characters at `1`
of the one-dimensional representations, takes the value `ζ^(a b)` on the R-matrix itself. -/
theorem mul'_map_quantumCharacter_rMatrix (hζ : ζ ^ 2 + ζ + 1 = 0) (hζ3 : ζ ^ 3 = 1)
    {a b : ℕ} (ha : a < 3) (hb : b < 3) :
    LinearMap.mul' K K
        (TensorProduct.map (quantumCharacter (scalarRep 1 (powerCharacter K hζ3 a)) 1)
          (quantumCharacter (scalarRep 1 (powerCharacter K hζ3 b)) 1)
          (rMatrix K ζ (gen K))) = ζ ^ (a * b) := by
  rw [mul'_map_quantumCharacter_scalarRep, map_one, map_one, one_mul, one_mul,
    lift_rMatrix_powerCharacter K hζ hζ3 ha hb]

end GroupAlgebra

end CyclicThree

namespace CyclicTwo

universe u

variable (K : Type u) [Field K]

/-- The sign character `g ↦ -1` of the group algebra of the group of order two. -/
noncomputable def signCharacter : MonoidAlgebra K (Multiplicative (ZMod 2)) →ₐ[K] K :=
  MonoidAlgebra.lift K K (Multiplicative (ZMod 2)) (sign K)

/-- The two characters of the group of order two: the counit and the sign character. -/
noncomputable def character (a : Fin 2) : MonoidAlgebra K (Multiplicative (ZMod 2)) →ₐ[K] K :=
  ![Bialgebra.counitAlgHom K _, signCharacter K] a

/-- The sign character sends the generator to `-1`. -/
theorem signCharacter_gen : signCharacter K (gen K) = -1 := by
  rw [signCharacter, gen, MonoidAlgebra.lift_of]
  change (-1 : K) ^ (1 : ZMod 2).val = _
  rw [show (1 : ZMod 2).val = 1 from rfl, pow_one]

end CyclicTwo

end Hopf
