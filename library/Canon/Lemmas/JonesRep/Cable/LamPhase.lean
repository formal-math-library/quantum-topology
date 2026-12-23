import Canon.Lemmas.JonesRep.PathModel
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The eigenvalues of the cabled generators as powers of one root of unity

The number `A = kauffmanA r` of the path model is a power of `ζ = exp (2πi / 4r)`, and so are
the eigenvalues `(-1)ʲ A^(2j(2m+1-j)) A^(-m²)` of a generator of the braid group in the model of
`m` cabled strands.

* `JonesRep.kauffmanA_eq_exp_pow`: `A = ζ^(r-1)`.
* `JonesRep.neg_one_pow_mul_kauffmanA_pow_mul_inv_pow`, `JonesRep.cableEigenvalue_eq_exp_pow`:
  the exponent of a product `(-1)ʲ Aᵃ A⁻ᵇ`, and of the eigenvalues, reduced modulo `4r`.
* `JonesRep.cableEigenvalue_seven_two`, `JonesRep.cableEigenvalue_nine_two`,
  `JonesRep.cableEigenvalue_nine_three`: the tables of exponents for two cabled strands at
  `r = 7` and for two and three cabled strands at `r = 9`.
* `JonesRep.mod_eq_of_exp_pow_eq`: two powers of `exp (2πi / M)` are equal only if the exponents
  are congruent modulo `M`.
-/

namespace JonesRep

open Complex

/-- The root of unity `exp (2πi / 4r)` has the powers `ζ^(4r) = 1`, `ζ^(2r) = -1` and
`ζ^r = i`. -/
theorem exp_two_pi_div_four_mul_pow {r : ℕ} (hr : 0 < r) :
    exp (2 * Real.pi * I / ((4 * r : ℕ) : ℂ)) ^ (4 * r) = 1 ∧
      exp (2 * Real.pi * I / ((4 * r : ℕ) : ℂ)) ^ (2 * r) = -1 ∧
      exp (2 * Real.pi * I / ((4 * r : ℕ) : ℂ)) ^ r = I := by
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  refine ⟨?_, ?_, ?_⟩
  · have e : ((4 * r : ℕ) : ℂ) * (2 * Real.pi * I / ((4 * r : ℕ) : ℂ)) = 2 * Real.pi * I := by
      push_cast
      field_simp
    rw [← exp_nat_mul, e, exp_two_pi_mul_I]
  · have e : ((2 * r : ℕ) : ℂ) * (2 * Real.pi * I / ((4 * r : ℕ) : ℂ)) = Real.pi * I := by
      push_cast
      field_simp
      ring
    rw [← exp_nat_mul, e, exp_pi_mul_I]
  · have e : (r : ℂ) * (2 * Real.pi * I / ((4 * r : ℕ) : ℂ)) = Real.pi / 2 * I := by
      push_cast
      field_simp
      ring
    rw [← exp_nat_mul, e, exp_pi_div_two_mul_I]

/-- **The number `A` of the path model as a root of unity**: `A = i e^{-πi/(2r)}` is the power
`r - 1` of `exp (2πi / 4r)`. -/
theorem kauffmanA_eq_exp_pow {r : ℕ} (hr : 0 < r) :
    kauffmanA r = exp (2 * Real.pi * I / ((4 * r : ℕ) : ℂ)) ^ (r - 1) := by
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have e : ((r - 1 : ℕ) : ℂ) * (2 * Real.pi * I / ((4 * r : ℕ) : ℂ)) =
      Real.pi / 2 * I + -(Real.pi / (2 * r) : ℝ) * I := by
    rw [Nat.cast_sub hr]
    push_cast
    field_simp
    ring
  rw [kauffmanA, ← exp_nat_mul, e, exp_add, exp_pi_div_two_mul_I]

/-- The inverse of the number `A` of the path model is the power `3r + 1` of
`exp (2πi / 4r)`. -/
theorem kauffmanA_inv_eq_exp_pow {r : ℕ} (hr : 0 < r) :
    (kauffmanA r)⁻¹ = exp (2 * Real.pi * I / ((4 * r : ℕ) : ℂ)) ^ (3 * r + 1) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [kauffmanA_eq_exp_pow hr, ← pow_add, show r - 1 + (3 * r + 1) = 4 * r by omega]
  exact (exp_two_pi_div_four_mul_pow hr).1

/-- A product `(-1)ʲ Aᵃ A⁻ᵇ` of powers of the number `A` of the path model is the power
`2rj + (r-1)a + (3r+1)b` of `exp (2πi / 4r)`. -/
theorem neg_one_pow_mul_kauffmanA_pow_mul_inv_pow {r : ℕ} (hr : 0 < r) (j a b : ℕ) :
    (-1 : ℂ) ^ j * kauffmanA r ^ a * (kauffmanA r)⁻¹ ^ b =
      exp (2 * Real.pi * I / ((4 * r : ℕ) : ℂ)) ^ (2 * r * j + (r - 1) * a + (3 * r + 1) * b) := by
  rw [kauffmanA_inv_eq_exp_pow hr, kauffmanA_eq_exp_pow hr,
    ← (exp_two_pi_div_four_mul_pow hr).2.1, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add,
    ← pow_add]

/-- **The phases of the eigenvalues of a cabled generator.**  For `m` cabled strands of the
path model at `r`, the eigenvalue `(-1)ʲ A^(2j(2m+1-j)) A^(-m²)` is the power of
`exp (2πi / 4r)` with the exponent `2rj + (r-1) 2j(2m+1-j) + (3r+1) m²` reduced modulo `4r`. -/
theorem cableEigenvalue_eq_exp_pow {r : ℕ} (hr : 0 < r) (m j : ℕ) :
    (-1 : ℂ) ^ j * kauffmanA r ^ (2 * j * (2 * m + 1 - j)) * (kauffmanA r)⁻¹ ^ (m * m) =
      exp (2 * Real.pi * I / ((4 * r : ℕ) : ℂ)) ^
        ((2 * r * j + (r - 1) * (2 * j * (2 * m + 1 - j)) + (3 * r + 1) * (m * m)) % (4 * r)) := by
  rw [neg_one_pow_mul_kauffmanA_pow_mul_inv_pow hr,
    pow_eq_pow_mod _ (exp_two_pi_div_four_mul_pow hr).1]

/-- The eigenvalues of a generator for two cabled strands at `r = 7` are the powers `4`, `10`,
`20` of `exp (2πi / 28)`. -/
theorem cableEigenvalue_seven_two (j : Fin 3) :
    (-1 : ℂ) ^ (j : ℕ) * kauffmanA 7 ^ (2 * (j : ℕ) * (2 * 2 + 1 - (j : ℕ))) *
        (kauffmanA 7)⁻¹ ^ (2 * 2) =
      exp (2 * Real.pi * I / (28 : ℕ)) ^ (![4, 10, 20] : Fin 3 → ℕ) j := by
  have h := cableEigenvalue_eq_exp_pow (r := 7) (by norm_num) 2 (j : ℕ)
  rw [h]
  fin_cases j <;> rfl

/-- The eigenvalues of a generator for two cabled strands at `r = 9` are the powers `4`, `14`,
`28` of `exp (2πi / 36)`. -/
theorem cableEigenvalue_nine_two (j : Fin 3) :
    (-1 : ℂ) ^ (j : ℕ) * kauffmanA 9 ^ (2 * (j : ℕ) * (2 * 2 + 1 - (j : ℕ))) *
        (kauffmanA 9)⁻¹ ^ (2 * 2) =
      exp (2 * Real.pi * I / (36 : ℕ)) ^ (![4, 14, 28] : Fin 3 → ℕ) j := by
  have h := cableEigenvalue_eq_exp_pow (r := 9) (by norm_num) 2 (j : ℕ)
  rw [h]
  fin_cases j <;> rfl

/-- The eigenvalues of a generator for three cabled strands at `r = 9` are the powers `0`, `6`,
`16`, `30` of `exp (2πi / 36)`. -/
theorem cableEigenvalue_nine_three (j : Fin 4) :
    (-1 : ℂ) ^ (j : ℕ) * kauffmanA 9 ^ (2 * (j : ℕ) * (2 * 3 + 1 - (j : ℕ))) *
        (kauffmanA 9)⁻¹ ^ (3 * 3) =
      exp (2 * Real.pi * I / (36 : ℕ)) ^ (![0, 6, 16, 30] : Fin 4 → ℕ) j := by
  have h := cableEigenvalue_eq_exp_pow (r := 9) (by norm_num) 3 (j : ℕ)
  rw [h]
  fin_cases j <;> rfl

/-- Two powers of `exp (2πi / M)` that agree have exponents congruent modulo `M`. -/
theorem mod_eq_of_exp_pow_eq {M : ℕ} (hM : 0 < M) {x y : ℕ}
    (h : exp (2 * Real.pi * I / (M : ℂ)) ^ x = exp (2 * Real.pi * I / (M : ℂ)) ^ y) :
    x % M = y % M := by
  have hζ := isPrimitiveRoot_exp M hM.ne'
  rw [pow_eq_pow_mod x hζ.pow_eq_one, pow_eq_pow_mod y hζ.pow_eq_one] at h
  exact hζ.pow_inj (Nat.mod_lt x hM) (Nat.mod_lt y hM) h

end JonesRep
