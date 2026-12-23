/-
The determinant `det (s S - s⁻¹ Sᵀ)` attached to a square matrix `S`.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The determinant `det (s S - s⁻¹ Sᵀ)`

For a square matrix `S` over a commutative ring `R` the determinant of `s S - s⁻¹ Sᵀ` is a Laurent
polynomial in `s`.  For a Seifert matrix `S` of a knot it is the Alexander polynomial of the knot
in the variable `t = s ^ 2`, in its symmetric normalisation.  This file holds the algebra of this
determinant, for arbitrary square matrices:

* it does not change when `S` is transposed, it is multiplied by `(-1) ^ n` when `S` is replaced
  by `-S` or `s` by `s⁻¹`, and by `(det U) ^ 2` under a congruence `S ↦ U S Uᵀ`;
* multiplied by `s ^ n` it is `det (t S - Sᵀ)` with all exponents doubled;
* when `n = 2 g` is even and `det (S - Sᵀ) = 1`, the Laurent polynomial
  `Δ = t ^ (-g) * det (t S - Sᵀ)` is unchanged by `t ↦ t⁻¹`, has the value `1` at `t = 1`, and
  `Δ` with all exponents doubled is `det (s S - s⁻¹ Sᵀ)`.

The substitution `t = s ^ 2` is written `AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k)`: it
doubles all exponents.
-/

open LaurentPolynomial Matrix

namespace LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- Doubling the exponents, as a ring homomorphism, is `AddMonoidAlgebra.mapDomain`. -/
theorem mapDomainRingHom_mulLeft_two_apply (p : R[T;T⁻¹]) :
    AddMonoidAlgebra.mapDomainRingHom R (AddMonoidHom.mulLeft (2 : ℤ)) p =
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) p := rfl

/-- Doubling the exponents sends `T ^ k` to `T ^ (2 * k)`. -/
theorem mapDomain_two_mul_T (k : ℤ) :
    AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (T k : R[T;T⁻¹]) = T (2 * k) :=
  AddMonoidAlgebra.mapDomain_single

/-- Doubling the exponents fixes the constants. -/
theorem mapDomain_two_mul_C (a : R) :
    AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (C a : R[T;T⁻¹]) = C a := by
  rw [← single_eq_C, AddMonoidAlgebra.mapDomain_single, mul_zero]

/-- Doubling the exponents is injective. -/
theorem mapDomain_two_mul_injective :
    Function.Injective
      (AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) : R[T;T⁻¹] → R[T;T⁻¹]) :=
  AddMonoidAlgebra.mapDomain_injective fun a b h => by simpa using h

/-- Doubling the exponents commutes with the substitution `T ↦ T⁻¹`. -/
theorem invert_mapDomain_two_mul (p : R[T;T⁻¹]) :
    invert (AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) p) =
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (invert p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [AddMonoidAlgebra.mapDomain_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [← mapDomainRingHom_mulLeft_two_apply, ← mapDomainRingHom_mulLeft_two_apply]
    simp only [map_mul, invert_C, invert_T, mapDomainRingHom_mulLeft_two_apply,
      mapDomain_two_mul_C, mapDomain_two_mul_T, mul_neg]

end LaurentPolynomial

namespace Matrix

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- Transposing `S` does not change `det (s S - s⁻¹ Sᵀ)`. -/
theorem det_seifert_transpose (S : Matrix n n R) :
    ((T 1 : R[T;T⁻¹]) • Sᵀ.map C - (T (-1) : R[T;T⁻¹]) • Sᵀᵀ.map C).det =
      ((T 1 : R[T;T⁻¹]) • S.map C - (T (-1) : R[T;T⁻¹]) • Sᵀ.map C).det := by
  rw [← det_transpose ((T 1 : R[T;T⁻¹]) • S.map C - (T (-1) : R[T;T⁻¹]) • Sᵀ.map C)]
  congr 1

/-- Replacing `S` by `-S` multiplies `det (s S - s⁻¹ Sᵀ)` by `(-1) ^ n`. -/
theorem det_seifert_neg (S : Matrix n n R) :
    ((T 1 : R[T;T⁻¹]) • (-S).map C - (T (-1) : R[T;T⁻¹]) • (-S)ᵀ.map C).det =
      (-1) ^ Fintype.card n *
        ((T 1 : R[T;T⁻¹]) • S.map C - (T (-1) : R[T;T⁻¹]) • Sᵀ.map C).det := by
  rw [← det_neg]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [sub_apply, smul_apply, map_apply, neg_apply, transpose_apply, smul_eq_mul]
  rw [RingHom.map_neg, RingHom.map_neg]
  ring

/-- The substitution `s ↦ s⁻¹` multiplies `det (s S - s⁻¹ Sᵀ)` by `(-1) ^ n`. -/
theorem invert_det_seifert (S : Matrix n n R) :
    invert ((T 1 : R[T;T⁻¹]) • S.map C - (T (-1) : R[T;T⁻¹]) • Sᵀ.map C).det =
      (-1) ^ Fintype.card n *
        ((T 1 : R[T;T⁻¹]) • S.map C - (T (-1) : R[T;T⁻¹]) • Sᵀ.map C).det := by
  rw [← det_neg, ← det_transpose (-_), ← AlgEquiv.coe_ringEquiv, ← RingEquiv.coe_toRingHom,
    RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp

/-- A congruence `S ↦ U S Uᵀ` multiplies `det (s S - s⁻¹ Sᵀ)` by `(det U) ^ 2`. -/
theorem det_seifert_congr (U S : Matrix n n R) :
    ((T 1 : R[T;T⁻¹]) • (U * S * Uᵀ).map C - (T (-1) : R[T;T⁻¹]) • (U * S * Uᵀ)ᵀ.map C).det =
      C (U.det ^ 2) *
        ((T 1 : R[T;T⁻¹]) • S.map C - (T (-1) : R[T;T⁻¹]) • Sᵀ.map C).det := by
  have h : ((T 1 : R[T;T⁻¹]) • (U * S * Uᵀ).map C -
        (T (-1) : R[T;T⁻¹]) • (U * S * Uᵀ)ᵀ.map C) =
      U.map C * ((T 1 : R[T;T⁻¹]) • S.map C - (T (-1) : R[T;T⁻¹]) • Sᵀ.map C) *
          (U.map C)ᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.map_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, transpose_map, Matrix.mul_assoc]
  rw [h, det_mul, det_mul, det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det, map_pow]
  ring

/-- The determinant `det (s S - s⁻¹ Sᵀ)`, multiplied by `s ^ n`, is `det (t S - Sᵀ)` with all
exponents doubled: the substitution `t = s ^ 2`. -/
theorem T_mul_det_seifert (S : Matrix n n R) :
    T (Fintype.card n) * ((T 1 : R[T;T⁻¹]) • S.map C - (T (-1) : R[T;T⁻¹]) • Sᵀ.map C).det =
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k)
        ((T 1 : R[T;T⁻¹]) • S.map C - Sᵀ.map C).det := by
  have h : (AddMonoidAlgebra.mapDomainRingHom R (AddMonoidHom.mulLeft (2 : ℤ))).mapMatrix
        ((T 1 : R[T;T⁻¹]) • S.map C - Sᵀ.map C) =
      (T 1 : R[T;T⁻¹]) • ((T 1 : R[T;T⁻¹]) • S.map C - (T (-1) : R[T;T⁻¹]) • Sᵀ.map C) := by
    refine Matrix.ext fun i j => ?_
    simp only [RingHom.mapMatrix_apply, map_apply, sub_apply, smul_apply, smul_eq_mul,
      RingHom.map_sub, RingHom.map_mul, mapDomainRingHom_mulLeft_two_apply, mapDomain_two_mul_T,
      mapDomain_two_mul_C, transpose_apply]
    rw [mul_sub, ← mul_assoc, ← mul_assoc, ← T_add, ← T_add]
    norm_num
  rw [← mapDomainRingHom_mulLeft_two_apply, RingHom.map_det, h, det_smul, T_pow, mul_one]

/-- The value at `t = 1` of `det (t S - Sᵀ)` is `det (S - Sᵀ)`. -/
theorem eval₂_one_det_sub_transpose (S : Matrix n n R) :
    eval₂ (RingHom.id R) 1 ((T 1 : R[T;T⁻¹]) • S.map C - Sᵀ.map C).det = (S - Sᵀ).det := by
  rw [RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp

/-- Let `S` be a square matrix of even size `2 g` with `det (S - Sᵀ) = 1`.  Then the Laurent
polynomial `Δ = t ^ (-g) * det (t S - Sᵀ)` is unchanged by `t ↦ t⁻¹`, takes the value `1` at
`t = 1`, and `Δ` with all exponents doubled is `det (s S - s⁻¹ Sᵀ)`. -/
theorem seifert_normalized (S : Matrix n n R) (g : ℕ) (hn : Fintype.card n = 2 * g)
    (hS : (S - Sᵀ).det = 1) :
    invert (T (-g) * ((T 1 : R[T;T⁻¹]) • S.map C - Sᵀ.map C).det) =
        T (-g) * ((T 1 : R[T;T⁻¹]) • S.map C - Sᵀ.map C).det ∧
      eval₂ (RingHom.id R) 1 (T (-g) * ((T 1 : R[T;T⁻¹]) • S.map C - Sᵀ.map C).det) = 1 ∧
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k)
          (T (-g) * ((T 1 : R[T;T⁻¹]) • S.map C - Sᵀ.map C).det) =
        ((T 1 : R[T;T⁻¹]) • S.map C - (T (-1) : R[T;T⁻¹]) • Sᵀ.map C).det := by
  have h3 : AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k)
        (T (-g) * ((T 1 : R[T;T⁻¹]) • S.map C - Sᵀ.map C).det) =
      ((T 1 : R[T;T⁻¹]) • S.map C - (T (-1) : R[T;T⁻¹]) • Sᵀ.map C).det := by
    rw [← mapDomainRingHom_mulLeft_two_apply, RingHom.map_mul,
      mapDomainRingHom_mulLeft_two_apply, mapDomainRingHom_mulLeft_two_apply, mapDomain_two_mul_T,
      ← T_mul_det_seifert, hn, ← mul_assoc, ← T_add]
    have : (2 * (-(g : ℤ)) + ((2 * g : ℕ) : ℤ)) = 0 := by push_cast; ring
    rw [this, T_zero, one_mul]
  refine ⟨?_, ?_, h3⟩
  · apply mapDomain_two_mul_injective
    rw [← invert_mapDomain_two_mul, h3, invert_det_seifert, hn, pow_mul]
    norm_num
  · rw [RingHom.map_mul, eval₂_one_det_sub_transpose, hS, eval₂_T, one_zpow, Units.val_one,
      mul_one]

/-- For the empty matrix, `det (s S - s⁻¹ Sᵀ) = 1`. -/
theorem det_seifert_of_isEmpty [IsEmpty n] (S : Matrix n n R) :
    ((T 1 : R[T;T⁻¹]) • S.map C - (T (-1) : R[T;T⁻¹]) • Sᵀ.map C).det = 1 :=
  det_isEmpty

end Matrix
