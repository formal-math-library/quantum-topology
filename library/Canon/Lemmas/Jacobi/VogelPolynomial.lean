import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Vogel's polynomial in `t`, `x₃`, `x₅`

Vogel's element of `Λ` whose character vanishes on the simple Lie superalgebras of the families
`sl`, `osp`, on the exceptional Lie algebras and on `G(3)` and `F(4)`, but not on `D(2,1;α)`, is
a polynomial with integer coefficients in the triangle `t` and the ladders `x₃`, `x₅`. This file
defines the polynomial in any commutative ring and evaluates it.

For a Lie superalgebra with Vogel parameters `a`, `b`, `c` the characters of `t`, `x₃`, `x₅` are
`t = a + b + c`, `4 t³ - 3 ω / 2` and `12 t⁵ - 17 t² ω / 2 + 3 σ ω / 2`, where
`ω = (t + a) (t + b) (t + c)` and `σ = a b + b c + c a + 2 t²`. There the auxiliary polynomials
`vogelW`, `vogelS` take the values `3 ω` and `9 σ ω`, and the factors of `vogelPoly` are multiples
of `ω`, `10 t³ - 9 ω`, `ω (a + b) (b + c) (c + a)`, `ω³ ∏ (aᵢ + 2 aⱼ)` and
`ω (3 a - 2 t) (3 b - 2 t) (3 c - 2 t)`.

## Main definitions and results

* `Jacobi.vogelPoly`: the polynomial.
* `Jacobi.map_vogelPoly`: it commutes with ring homomorphisms.
* `Jacobi.vogelPoly_eq_mul`: it is `3¹¹` times the product of five polynomials in `t`,
  `W = vogelW / 3` and `S = vogelS / 9`.
* `Jacobi.vogelPoly_eq`: its five factors at `x₃ = 4 t³ - 3 ω / 2` and
  `x₅ = 12 t⁵ - 17 t² ω / 2 + 3 σ ω / 2`.
* `Jacobi.vogelPoly_eq_zero_of_add_eq_zero`, `Jacobi.vogelPoly_eq_zero_of_two_mul_add_eq_zero`,
  `Jacobi.vogelPoly_eq_zero_of_eq_two_mul_add`: it vanishes for the parameters of the families
  `sl`, `osp` and of the exceptional Lie algebras.
* `Jacobi.vogelPoly_eq_zero_of_eq_four_mul`, `Jacobi.vogelPoly_eq_zero_of_three_mul_eq`: it
  vanishes at the characters of `G(3)` and of `F(4)`.
* `Jacobi.vogelPoly_zero_ne_zero`: it does not vanish at the characters of `D(2,1;2)`.
-/

namespace Jacobi

section Ring

variable {A : Type*} [CommRing A]

/-- The polynomial `2 (4 t³ - x₃)`: three times `ω = (t + a) (t + b) (t + c)` at the characters
of a Lie superalgebra with Vogel parameters `a`, `b`, `c`. -/
def vogelW (T X₃ : A) : A :=
  2 * (4 * T ^ 3 - X₃)

/-- The polynomial `6 (x₅ - 12 t⁵) + 17 t² W`: nine times `σ ω` at the characters of a Lie
superalgebra with Vogel parameters, where `σ = a b + b c + c a + 2 t²`. -/
def vogelS (T X₃ X₅ : A) : A :=
  6 * (X₅ - 12 * T ^ 5) + 17 * T ^ 2 * vogelW T X₃

/-- **Vogel's polynomial** in `t`, `x₃`, `x₅`: the product `W (10 t³ - 3 W) P₁ P₂ P₃` with
`P₁ = 2 t S - 6 t³ W - W²`, which vanishes on the family `sl`,
`P₂ = 81 W⁵ + 4 S³ - 216 t S W³ + 87 t² S² W + 360 t³ W⁴ - 216 t⁴ S W²`, which vanishes on the
family `osp`, and `P₃ = 27 W² - 45 t S + 120 t³ W`, which vanishes on the exceptional Lie
algebras; the factor `W` vanishes on `G(3)` and the factor `10 t³ - 3 W` on `F(4)`. -/
def vogelPoly (T X₃ X₅ : A) : A :=
  vogelW T X₃ * (10 * T ^ 3 - 3 * vogelW T X₃) *
    (2 * T * vogelS T X₃ X₅ - 6 * T ^ 3 * vogelW T X₃ - vogelW T X₃ ^ 2) *
    (81 * vogelW T X₃ ^ 5 + 4 * vogelS T X₃ X₅ ^ 3 -
      216 * T * vogelS T X₃ X₅ * vogelW T X₃ ^ 3 +
      87 * T ^ 2 * vogelS T X₃ X₅ ^ 2 * vogelW T X₃ + 360 * T ^ 3 * vogelW T X₃ ^ 4 -
      216 * T ^ 4 * vogelS T X₃ X₅ * vogelW T X₃ ^ 2) *
    (27 * vogelW T X₃ ^ 2 - 45 * T * vogelS T X₃ X₅ + 120 * T ^ 3 * vogelW T X₃)

/-- Vogel's polynomial commutes with ring homomorphisms. -/
theorem map_vogelPoly {A' : Type*} [CommRing A'] (φ : A →+* A') (T X₃ X₅ : A) :
    φ (vogelPoly T X₃ X₅) = vogelPoly (φ T) (φ X₃) (φ X₅) := by
  simp only [vogelPoly, vogelS, vogelW, map_mul, map_sub, map_add, map_pow, map_ofNat]

/-- Vogel's polynomial through thirds of `vogelW` and ninths of `vogelS`: if `3 W = vogelW` and
`9 S = vogelS`, it is `3¹¹` times the product of `W`, `10 t³ - 9 W`, `2 t S - 2 t³ W - W²`,
`27 W⁵ + 4 S³ - 72 t S W³ + 29 t² S² W + 40 t³ W⁴ - 24 t⁴ S W²` and
`27 W² - 45 t S + 40 t³ W`. -/
theorem vogelPoly_eq_mul {T X₃ X₅ W S : A} (hW : 3 * W = vogelW T X₃)
    (hS : 9 * S = vogelS T X₃ X₅) :
    vogelPoly T X₃ X₅ =
      3 ^ 11 * (W * (10 * T ^ 3 - 9 * W) * (2 * T * S - 2 * T ^ 3 * W - W ^ 2) *
        (27 * W ^ 5 + 4 * S ^ 3 - 72 * T * S * W ^ 3 + 29 * T ^ 2 * S ^ 2 * W +
          40 * T ^ 3 * W ^ 4 - 24 * T ^ 4 * S * W ^ 2) *
        (27 * W ^ 2 - 45 * T * S + 40 * T ^ 3 * W)) := by
  rw [vogelPoly, ← hS, ← hW]
  ring

/-- Vogel's polynomial vanishes where `x₃ = 4 t³`: at the characters of `G(3)`. -/
theorem vogelPoly_eq_zero_of_eq_four_mul {T X₃ : A} (h : X₃ = 4 * T ^ 3) (X₅ : A) :
    vogelPoly T X₃ X₅ = 0 := by
  have hW : vogelW T X₃ = 0 := by rw [vogelW, h, sub_self, mul_zero]
  rw [vogelPoly, hW, zero_mul, zero_mul, zero_mul, zero_mul]

/-- Vogel's polynomial vanishes where `3 x₃ = 7 t³`: at the characters of `F(4)`. -/
theorem vogelPoly_eq_zero_of_three_mul_eq {T X₃ : A} (h : 3 * X₃ = 7 * T ^ 3) (X₅ : A) :
    vogelPoly T X₃ X₅ = 0 := by
  have hW : 10 * T ^ 3 - 3 * vogelW T X₃ = 0 := by
    rw [vogelW]
    linear_combination 2 * h
  rw [vogelPoly, hW, mul_zero, zero_mul, zero_mul, zero_mul]

/-- The value of Vogel's polynomial at `t = 0`, `x₃ = -9 s³`, `x₅ = -63 s⁵`: at the characters
of `D(2,1;2)`. -/
theorem vogelPoly_zero (s : A) :
    vogelPoly 0 (-9 * s ^ 3) (-63 * s ^ 5) = -173524707213926400 * s ^ 33 := by
  simp only [vogelPoly, vogelS, vogelW]
  ring

end Ring

section Field

variable {K : Type*} [Field K]

/-- Vogel's polynomial does not vanish at `t = 0`, `x₃ = -9 s³`, `x₅ = -63 s⁵` with `s ≠ 0`, in
characteristic zero: at the characters of `D(2,1;2)`. -/
theorem vogelPoly_zero_ne_zero [CharZero K] {s : K} (hs : s ≠ 0) :
    vogelPoly 0 (-9 * s ^ 3) (-63 * s ^ 5) ≠ 0 := by
  rw [vogelPoly_zero]
  refine mul_ne_zero (neg_ne_zero.mpr ?_) (pow_ne_zero _ hs)
  exact_mod_cast (by norm_num : (173524707213926400 : ℕ) ≠ 0)

/-- The polynomial `vogelW` at `x₃ = 4 t³ - 3 ω / 2` is `3 ω`. -/
theorem vogelW_eq (t ω : K) (h2 : (2 : K) ≠ 0) :
    vogelW t (4 * t ^ 3 - 3 / 2 * ω) = 3 * ω := by
  rw [vogelW]
  field_simp
  ring

/-- The polynomial `vogelS` at `x₃ = 4 t³ - 3 ω / 2` and
`x₅ = 12 t⁵ - 17 t² ω / 2 + 3 σ ω / 2` is `9 σ ω`. -/
theorem vogelS_eq (t ω σ : K) (h2 : (2 : K) ≠ 0) :
    vogelS t (4 * t ^ 3 - 3 / 2 * ω)
        (12 * t ^ 5 - 17 / 2 * t ^ 2 * ω + 3 / 2 * σ * ω) = 9 * (σ * ω) := by
  rw [vogelS, vogelW_eq t ω h2]
  field_simp
  ring

/-- The five factors of Vogel's polynomial at `x₃ = 4 t³ - 3 ω / 2` and
`x₅ = 12 t⁵ - 17 t² ω / 2 + 3 σ ω / 2`. -/
theorem vogelPoly_eq (t ω σ : K) (h2 : (2 : K) ≠ 0) :
    vogelPoly t (4 * t ^ 3 - 3 / 2 * ω)
        (12 * t ^ 5 - 17 / 2 * t ^ 2 * ω + 3 / 2 * σ * ω) =
      3 * ω * (10 * t ^ 3 - 9 * ω) * (9 * ω * (2 * t * σ - 2 * t ^ 3 - ω)) *
        (729 * ω ^ 3 * (27 * ω ^ 2 + 4 * σ ^ 3 - 72 * t * σ * ω + 29 * t ^ 2 * σ ^ 2 +
          40 * t ^ 3 * ω - 24 * t ^ 4 * σ)) *
        (9 * ω * (27 * ω - 45 * t * σ + 40 * t ^ 3)) := by
  rw [vogelPoly, vogelS_eq t ω σ h2, vogelW_eq t ω h2]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_)
    ?_) ?_) ?_ <;> ring

variable (a b c : K)

/-- The factor of Vogel's polynomial that vanishes on the family `sl`, in the Vogel parameters:
with `t = a + b + c`, `ω = (t + a) (t + b) (t + c)` and `σ = a b + b c + c a + 2 t²`,
`2 t σ - 2 t³ - ω = (a + b) (b + c) (c + a)`. -/
theorem vogelPoly_slFactor_eq :
    2 * (a + b + c) * (a * b + b * c + c * a + 2 * (a + b + c) ^ 2) - 2 * (a + b + c) ^ 3 -
        (a + b + c + a) * (a + b + c + b) * (a + b + c + c) =
      (a + b) * (b + c) * (c + a) := by
  ring

/-- The factor of Vogel's polynomial that vanishes on the family `osp`, in the Vogel
parameters: `27 ω² + 4 σ³ - 72 t σ ω + 29 t² σ² + 40 t³ ω - 24 t⁴ σ` is the product of the six
`aᵢ + 2 aⱼ`. -/
theorem vogelPoly_ospFactor_eq :
    27 * ((a + b + c + a) * (a + b + c + b) * (a + b + c + c)) ^ 2 +
        4 * (a * b + b * c + c * a + 2 * (a + b + c) ^ 2) ^ 3 -
        72 * (a + b + c) * (a * b + b * c + c * a + 2 * (a + b + c) ^ 2) *
          ((a + b + c + a) * (a + b + c + b) * (a + b + c + c)) +
        29 * (a + b + c) ^ 2 * (a * b + b * c + c * a + 2 * (a + b + c) ^ 2) ^ 2 +
        40 * (a + b + c) ^ 3 * ((a + b + c + a) * (a + b + c + b) * (a + b + c + c)) -
        24 * (a + b + c) ^ 4 * (a * b + b * c + c * a + 2 * (a + b + c) ^ 2) =
      (a + 2 * b) * (a + 2 * c) * (b + 2 * a) * (b + 2 * c) * (c + 2 * a) * (c + 2 * b) := by
  ring

/-- The factor of Vogel's polynomial that vanishes on the exceptional Lie algebras, in the
Vogel parameters: `27 ω - 45 t σ + 40 t³ = (3 a - 2 t) (3 b - 2 t) (3 c - 2 t)`. -/
theorem vogelPoly_exceptionalFactor_eq :
    27 * ((a + b + c + a) * (a + b + c + b) * (a + b + c + c)) -
        45 * (a + b + c) * (a * b + b * c + c * a + 2 * (a + b + c) ^ 2) +
        40 * (a + b + c) ^ 3 =
      (3 * a - 2 * (a + b + c)) * (3 * b - 2 * (a + b + c)) * (3 * c - 2 * (a + b + c)) := by
  ring

/-- Vogel's polynomial vanishes at the characters of a Lie superalgebra with Vogel parameters
`a`, `b`, `c` with `a + b = 0`: the parameters `-2 s`, `2 s`, `(m - n) s` of `sl(m|n)` and of
`psl(n|n)`. -/
theorem vogelPoly_eq_zero_of_add_eq_zero (h2 : (2 : K) ≠ 0) (hab : a + b = 0) :
    vogelPoly (a + b + c)
        (4 * (a + b + c) ^ 3 -
          3 / 2 * ((a + b + c + a) * (a + b + c + b) * (a + b + c + c)))
        (12 * (a + b + c) ^ 5 -
          17 / 2 * (a + b + c) ^ 2 * ((a + b + c + a) * (a + b + c + b) * (a + b + c + c)) +
          3 / 2 * (a * b + b * c + c * a + 2 * (a + b + c) ^ 2) *
            ((a + b + c + a) * (a + b + c + b) * (a + b + c + c))) = 0 := by
  rw [vogelPoly_eq _ _ _ h2, vogelPoly_slFactor_eq, hab, zero_mul, zero_mul, mul_zero, mul_zero,
    zero_mul, zero_mul]

/-- Vogel's polynomial vanishes at the characters of a Lie superalgebra with Vogel parameters
`a`, `b`, `c` with `b + 2 a = 0`: the parameters `-2 s`, `4 s`, `(m - 2 n - 4) s` of
`osp(m|2n)`. -/
theorem vogelPoly_eq_zero_of_two_mul_add_eq_zero (h2 : (2 : K) ≠ 0) (hab : b + 2 * a = 0) :
    vogelPoly (a + b + c)
        (4 * (a + b + c) ^ 3 -
          3 / 2 * ((a + b + c + a) * (a + b + c + b) * (a + b + c + c)))
        (12 * (a + b + c) ^ 5 -
          17 / 2 * (a + b + c) ^ 2 * ((a + b + c + a) * (a + b + c + b) * (a + b + c + c)) +
          3 / 2 * (a * b + b * c + c * a + 2 * (a + b + c) ^ 2) *
            ((a + b + c + a) * (a + b + c + b) * (a + b + c + c))) = 0 := by
  rw [vogelPoly_eq _ _ _ h2, vogelPoly_ospFactor_eq, hab, mul_zero, zero_mul, zero_mul,
    zero_mul, mul_zero, mul_zero, zero_mul]

/-- Vogel's polynomial vanishes at the characters of a Lie superalgebra with Vogel parameters
`a`, `b`, `c` with `c = 2 (a + b)`: the parameters of the exceptional Lie algebras. -/
theorem vogelPoly_eq_zero_of_eq_two_mul_add (h2 : (2 : K) ≠ 0) (hc : c = 2 * (a + b)) :
    vogelPoly (a + b + c)
        (4 * (a + b + c) ^ 3 -
          3 / 2 * ((a + b + c + a) * (a + b + c + b) * (a + b + c + c)))
        (12 * (a + b + c) ^ 5 -
          17 / 2 * (a + b + c) ^ 2 * ((a + b + c + a) * (a + b + c + b) * (a + b + c + c)) +
          3 / 2 * (a * b + b * c + c * a + 2 * (a + b + c) ^ 2) *
            ((a + b + c + a) * (a + b + c + b) * (a + b + c + c))) = 0 := by
  have h0 : 3 * c - 2 * (a + b + c) = 0 := by rw [hc]; ring
  rw [vogelPoly_eq _ _ _ h2, vogelPoly_exceptionalFactor_eq, h0, mul_zero, mul_zero, mul_zero]

end Field

end Jacobi
