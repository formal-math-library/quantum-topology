/-
Coefficients of the genus two Pieri rules and their compatibility.
-/
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Coefficients of the genus two Pieri rules

Admissible triples `(j₁, j₂, j₃)` are indexed here by the excesses `(a, b, c)`, with
`j₁ = b + c`, `j₂ = a + c` and `j₃ = a + b`, so that admissibility says that `a`, `b`, `c` are
natural numbers. The eigenbasis is rescaled by a product of one factor for each `jᵢ`, which makes
every coefficient of the three rules a product of two brackets over two brackets.

The main result is `GenusTwoDAHA.pieriThree_pieriTwo_comm`: two of the rules commute on every
family of vectors.
-/

namespace GenusTwoDAHA

variable {K : Type*} [Field K] (s u : K)

/-- The bracket `sⁿ uᵐ - s⁻ⁿ u⁻ᵐ`. -/
def qtBracket (n m : ℤ) : K := s ^ n * u ^ m - (s ^ n * u ^ m)⁻¹

/-- The parameters are generic: the brackets of non-negative arguments, not both zero, do not
vanish. -/
structure IsGeneric : Prop where
  /-- The first parameter is not zero. -/
  left_ne_zero : s ≠ 0
  /-- The second parameter is not zero. -/
  right_ne_zero : u ≠ 0
  /-- A bracket of non-negative arguments vanishes only at the origin. -/
  bracket_ne_zero : ∀ n m : ℤ, 0 ≤ n → 0 ≤ m → 0 < n + m → qtBracket s u n m ≠ 0

/-- The common denominator of the coefficients at `(a, b, c)`. -/
def pieriDen (a b c : ℤ) : K := qtBracket s u (a + c) 1 * qtBracket s u (b + c) 1

/-- The coefficient of the step raising `c`. -/
def raiseCoeff (a b c : ℤ) : K :=
  qtBracket s u (a + b + c) 2 * qtBracket s u c 1 / pieriDen s u a b c

/-- The coefficient of the step moving one unit from `b` to `a`. -/
def shiftCoeff (a b c : ℤ) : K :=
  qtBracket s u a 1 * qtBracket s u b 0 / pieriDen s u a b c

/-- The coefficient of the step lowering `c`. -/
def lowerCoeff (a b c : ℤ) : K :=
  qtBracket s u c 0 * qtBracket s u (a + b + c) 1 / pieriDen s u a b c

variable {M : Type*} [AddCommGroup M] [Module K M]

/-- The right-hand side of one Pieri rule, in the frame whose distinguished excess is last. -/
def pieriSum (G : ℤ → ℤ → ℤ → M) (a b c : ℤ) : M :=
  raiseCoeff s u a b c • G a b (c + 1) + shiftCoeff s u a b c • G (a + 1) (b - 1) c +
    shiftCoeff s u b a c • G (a - 1) (b + 1) c + lowerCoeff s u a b c • G a b (c - 1)

/-- The rule that distinguishes the third excess. -/
def pieriThree (G : ℤ → ℤ → ℤ → M) (x y z : ℤ) : M := pieriSum s u G x y z

/-- The rule that distinguishes the second excess. -/
def pieriTwo (G : ℤ → ℤ → ℤ → M) (x y z : ℤ) : M :=
  pieriSum s u (fun a b c => G a c b) x z y

/-- The rule that distinguishes the first excess. -/
def pieriOne (G : ℤ → ℤ → ℤ → M) (x y z : ℤ) : M :=
  pieriSum s u (fun a b c => G c a b) y z x

/-- A bracket with both arguments zero vanishes. -/
@[simp] theorem qtBracket_zero_zero : qtBracket s u 0 0 = 0 := by simp [qtBracket]

/-- The coefficient moving a unit from `b` vanishes at `b = 0`. -/
@[simp] theorem shiftCoeff_zero (a c : ℤ) : shiftCoeff s u a 0 c = 0 := by simp [shiftCoeff]

/-- The lowering coefficient vanishes at `c = 0`. -/
@[simp] theorem lowerCoeff_zero (a b : ℤ) : lowerCoeff s u a b 0 = 0 := by simp [lowerCoeff]

variable {s u}

/-- A bracket with second argument one is not zero at a non-negative first argument. -/
theorem IsGeneric.bracket_one_ne_zero (h : IsGeneric s u) {n : ℤ} (hn : 0 ≤ n) :
    qtBracket s u n 1 ≠ 0 :=
  h.bracket_ne_zero n 1 hn zero_le_one (by omega)

/-- The common denominator does not vanish at a point with non-negative coordinates. -/
theorem IsGeneric.pieriDen_ne_zero (h : IsGeneric s u) {a b c : ℤ} (ha : 0 ≤ a + c)
    (hb : 0 ≤ b + c) : pieriDen s u a b c ≠ 0 :=
  mul_ne_zero (h.bracket_one_ne_zero ha) (h.bracket_one_ne_zero hb)

/-- The bracket identity behind the two paths that return to the degree of their origin. -/
theorem bracket_square_identity (hs : s ≠ 0) (hu : u ≠ 0) (y z : ℤ) :
    (qtBracket s u z 1 * qtBracket s u (z + 1) 0 - qtBracket s u y 1 * qtBracket s u (y + 1) 0) *
        qtBracket s u (y + z - 1) 1 =
      (qtBracket s u z 0 * qtBracket s u (z - 1) 1 - qtBracket s u y 0 * qtBracket s u (y - 1) 1) *
        qtBracket s u (y + z + 1) 1 := by
  simp only [qtBracket, zpow_add₀ hs, zpow_sub₀ hs, zpow_one, zpow_zero]
  field_simp
  ring

/-- The bracket identity behind the two paths that change the degree of their origin. -/
theorem bracket_degree_identity (hs : s ≠ 0) (hu : u ≠ 0) (x j : ℤ) :
    (qtBracket s u (x + j) 2 * qtBracket s u (x + j + 1) 1 -
          qtBracket s u x 0 * qtBracket s u (x - 1) 1) * qtBracket s u (j - 1) 1 =
      (qtBracket s u (x + j) 1 * qtBracket s u (x + j - 1) 2 -
          qtBracket s u x 1 * qtBracket s u (x + 1) 0) * qtBracket s u (j + 1) 1 := by
  simp only [qtBracket, zpow_add₀ hs, zpow_sub₀ hs, zpow_one, zpow_zero, zpow_two]
  field_simp
  ring

/-- Two paths out and two paths back, cleared of their common denominators. -/
theorem div_add_div_eq_of_cross {A B C E P Q R : K} (hQ : Q ≠ 0) (hR : R ≠ 0)
    (h : (A - C) * R = (E - B) * Q) : A / (P * Q) + B / (P * R) = C / (P * Q) + E / (P * R) := by
  rcases eq_or_ne P 0 with hP | hP
  · simp [hP]
  · field_simp
    linear_combination h

/-- The paths from `(x, y, z)` to `(x + 1, y, z)` agree. -/
theorem paths_raise_first (h : IsGeneric s u) {x y z : ℤ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    raiseCoeff s u x y z * shiftCoeff s u x (z + 1) y +
        shiftCoeff s u x y z * raiseCoeff s u (x + 1) z (y - 1) =
      raiseCoeff s u x z y * shiftCoeff s u x (y + 1) z +
        shiftCoeff s u x z y * raiseCoeff s u (x + 1) y (z - 1) := by
  rcases (show (y = 0 ∧ z = 0) ∨ 1 ≤ y + z by omega) with ⟨rfl, rfl⟩ | hj
  · simp
  have hP := h.bracket_one_ne_zero (n := y + z + 1) (by omega)
  have hM := h.bracket_one_ne_zero (n := y + z - 1) (by omega)
  have key := bracket_square_identity h.left_ne_zero h.right_ne_zero (s := s) (u := u) y z
  simp only [raiseCoeff, shiftCoeff, pieriDen, div_mul_div_comm]
  rw [show z + 1 + y = y + z + 1 by ring, show x + 1 + z + (y - 1) = x + y + z by ring,
    show x + 1 + (y - 1) = x + y by ring, show z + (y - 1) = y + z - 1 by ring,
    show y + 1 + z = y + z + 1 by ring, show x + 1 + y + (z - 1) = x + y + z by ring,
    show x + 1 + (z - 1) = x + z by ring, show y + (z - 1) = y + z - 1 by ring,
    show x + z + y = x + y + z by ring, show z + y = y + z by ring]
  convert div_add_div_eq_of_cross
    (A := qtBracket s u (x + y + z) 2 * qtBracket s u z 1 *
      (qtBracket s u x 1 * qtBracket s u (z + 1) 0))
    (B := qtBracket s u x 1 * qtBracket s u y 0 *
      (qtBracket s u (x + y + z) 2 * qtBracket s u (y - 1) 1))
    (C := qtBracket s u (x + y + z) 2 * qtBracket s u y 1 *
      (qtBracket s u x 1 * qtBracket s u (y + 1) 0))
    (E := qtBracket s u x 1 * qtBracket s u z 0 *
      (qtBracket s u (x + y + z) 2 * qtBracket s u (z - 1) 1))
    (P := qtBracket s u (x + z) 1 * qtBracket s u (y + z) 1 * qtBracket s u (x + y) 1)
    hP hM (by linear_combination qtBracket s u (x + y + z) 2 * qtBracket s u x 1 * key) using 1
  all_goals ring

/-- The paths from `(x, y, z)` to `(x - 1, y, z)` agree. -/
theorem paths_lower_first (h : IsGeneric s u) {x y z : ℤ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    shiftCoeff s u y x z * lowerCoeff s u (x - 1) z (y + 1) +
        lowerCoeff s u x y z * shiftCoeff s u (z - 1) x y =
      shiftCoeff s u z x y * lowerCoeff s u (x - 1) y (z + 1) +
        lowerCoeff s u x z y * shiftCoeff s u (y - 1) x z := by
  rcases (show (y = 0 ∧ z = 0) ∨ 1 ≤ y + z by omega) with ⟨rfl, rfl⟩ | hj
  · simp
  have hP := h.bracket_one_ne_zero (n := y + z + 1) (by omega)
  have hM := h.bracket_one_ne_zero (n := y + z - 1) (by omega)
  have key := bracket_square_identity h.left_ne_zero h.right_ne_zero (s := s) (u := u) y z
  simp only [shiftCoeff, lowerCoeff, pieriDen, div_mul_div_comm]
  rw [show x - 1 + z + (y + 1) = x + y + z by ring, show x - 1 + (y + 1) = x + y by ring,
    show z + (y + 1) = y + z + 1 by ring, show z - 1 + y = y + z - 1 by ring,
    show x - 1 + y + (z + 1) = x + y + z by ring, show x - 1 + (z + 1) = x + z by ring,
    show y + (z + 1) = y + z + 1 by ring, show y - 1 + z = y + z - 1 by ring,
    show x + z + y = x + y + z by ring, show z + y = y + z by ring]
  convert div_add_div_eq_of_cross
    (A := qtBracket s u y 1 * qtBracket s u x 0 *
      (qtBracket s u (y + 1) 0 * qtBracket s u (x + y + z) 1))
    (B := qtBracket s u z 0 * qtBracket s u (x + y + z) 1 *
      (qtBracket s u (z - 1) 1 * qtBracket s u x 0))
    (C := qtBracket s u z 1 * qtBracket s u x 0 *
      (qtBracket s u (z + 1) 0 * qtBracket s u (x + y + z) 1))
    (E := qtBracket s u y 0 * qtBracket s u (x + y + z) 1 *
      (qtBracket s u (y - 1) 1 * qtBracket s u x 0))
    (P := qtBracket s u (x + z) 1 * qtBracket s u (y + z) 1 * qtBracket s u (x + y) 1)
    hP hM (by linear_combination -qtBracket s u (x + y + z) 1 * qtBracket s u x 0 * key) using 1
  all_goals ring

/-- The paths from `(x, y, z)` to `(x, y - 1, z + 1)` agree. -/
theorem paths_exchange (h : IsGeneric s u) {x y z : ℤ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    raiseCoeff s u x y z * lowerCoeff s u x (z + 1) y +
        shiftCoeff s u x y z * shiftCoeff s u z (x + 1) (y - 1) =
      lowerCoeff s u x z y * raiseCoeff s u x (y - 1) z +
        shiftCoeff s u z x y * shiftCoeff s u (x - 1) y (z + 1) := by
  rcases (show y = 0 ∨ 1 ≤ y by omega) with rfl | hy'
  · simp
  have hP := h.bracket_one_ne_zero (n := y + z + 1) (by omega)
  have hM := h.bracket_one_ne_zero (n := y + z - 1) (by omega)
  have key := bracket_degree_identity h.left_ne_zero h.right_ne_zero (s := s) (u := u) x (y + z)
  simp only [raiseCoeff, shiftCoeff, lowerCoeff, pieriDen, div_mul_div_comm, ← add_assoc] at key ⊢
  rw [show x + z + 1 + y = x + y + z + 1 by ring, show z + 1 + y = y + z + 1 by ring,
    show z + (y - 1) = y + z - 1 by ring, show x + 1 + (y - 1) = x + y by ring,
    show x + (y - 1) + z = x + y + z - 1 by ring, show y - 1 + z = y + z - 1 by ring,
    show x - 1 + z + 1 = x + z by ring, show x + z + y = x + y + z by ring,
    show z + y = y + z by ring]
  rw [add_comm (qtBracket s u y 0 * qtBracket s u (x + y + z) 1 *
      (qtBracket s u (x + y + z - 1) 2 * qtBracket s u z 1) / _)]
  convert div_add_div_eq_of_cross
    (A := qtBracket s u (x + y + z) 2 * qtBracket s u z 1 *
      (qtBracket s u y 0 * qtBracket s u (x + y + z + 1) 1))
    (B := qtBracket s u x 1 * qtBracket s u y 0 *
      (qtBracket s u z 1 * qtBracket s u (x + 1) 0))
    (C := qtBracket s u z 1 * qtBracket s u x 0 *
      (qtBracket s u (x - 1) 1 * qtBracket s u y 0))
    (E := qtBracket s u y 0 * qtBracket s u (x + y + z) 1 *
      (qtBracket s u (x + y + z - 1) 2 * qtBracket s u z 1))
    (P := qtBracket s u (x + z) 1 * qtBracket s u (y + z) 1 * qtBracket s u (x + y) 1)
    hP hM (by linear_combination qtBracket s u y 0 * qtBracket s u z 1 * key) using 1
  all_goals ring

/-- The rules distinguishing the third and the second excess commute on every family. -/
theorem pieriThree_pieriTwo_comm (h : IsGeneric s u) (G : ℤ → ℤ → ℤ → M) {x y z : ℤ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) :
    pieriThree s u (pieriTwo s u G) x y z = pieriTwo s u (pieriThree s u G) x y z := by
  have e₁ := paths_raise_first h (x := x) hy hz
  have e₂ := paths_lower_first h (x := x) hy hz
  have e₃ := paths_exchange h (x := x) hy hz
  have e₄ := paths_exchange h (x := x) hz hy
  have s₁ : raiseCoeff s u x y z * raiseCoeff s u x (z + 1) y =
      raiseCoeff s u x z y * raiseCoeff s u x (y + 1) z := by
    simp only [raiseCoeff, pieriDen, div_mul_div_comm]; ring_nf
  have s₂ : raiseCoeff s u x y z * shiftCoeff s u (z + 1) x y =
      shiftCoeff s u z x y * raiseCoeff s u (x - 1) y (z + 1) := by
    simp only [raiseCoeff, shiftCoeff, pieriDen, div_mul_div_comm]; ring_nf
  have s₃ : shiftCoeff s u x y z * shiftCoeff s u (x + 1) z (y - 1) =
      shiftCoeff s u x z y * shiftCoeff s u (x + 1) y (z - 1) := by
    simp only [shiftCoeff, pieriDen, div_mul_div_comm]; ring_nf
  have s₄ : shiftCoeff s u x y z * lowerCoeff s u (x + 1) z (y - 1) =
      lowerCoeff s u x z y * shiftCoeff s u x (y - 1) z := by
    simp only [shiftCoeff, lowerCoeff, pieriDen, div_mul_div_comm]; ring_nf
  have s₅ : shiftCoeff s u y x z * raiseCoeff s u (x - 1) z (y + 1) =
      raiseCoeff s u x z y * shiftCoeff s u (y + 1) x z := by
    simp only [raiseCoeff, shiftCoeff, pieriDen, div_mul_div_comm]; ring_nf
  have s₆ : shiftCoeff s u y x z * shiftCoeff s u z (x - 1) (y + 1) =
      shiftCoeff s u z x y * shiftCoeff s u y (x - 1) (z + 1) := by
    simp only [shiftCoeff, pieriDen, div_mul_div_comm]; ring_nf
  have s₇ : lowerCoeff s u x y z * shiftCoeff s u x (z - 1) y =
      shiftCoeff s u x z y * lowerCoeff s u (x + 1) y (z - 1) := by
    simp only [shiftCoeff, lowerCoeff, pieriDen, div_mul_div_comm]; ring_nf
  have s₈ : lowerCoeff s u x y z * lowerCoeff s u x (z - 1) y =
      lowerCoeff s u x z y * lowerCoeff s u x (y - 1) z := by
    simp only [lowerCoeff, pieriDen, div_mul_div_comm]; ring_nf
  simp only [pieriThree, pieriTwo, pieriSum, smul_add, smul_smul, add_sub_cancel_right,
    sub_add_cancel]
  rw [show x + 1 + 1 = x + 2 by ring, show x - 1 - 1 = x - 2 by ring,
    show y - 1 - 1 = y - 2 by ring, show y + 1 + 1 = y + 2 by ring,
    show z + 1 + 1 = z + 2 by ring, show z - 1 - 1 = z - 2 by ring]
  linear_combination (norm := module) e₁ • G (x + 1) y z + e₂ • G (x - 1) y z +
    e₃ • G x (y - 1) (z + 1) + e₄.symm • G x (y + 1) (z - 1) + s₁ • G x (y + 1) (z + 1) +
    s₂ • G (x - 1) y (z + 2) + s₃ • G (x + 2) (y - 1) (z - 1) + s₄ • G (x + 1) (y - 2) z +
    s₅ • G (x - 1) (y + 2) z + s₆ • G (x - 2) (y + 1) (z + 1) + s₇ • G (x + 1) y (z - 2) +
    s₈ • G x (y - 1) (z - 1)

end GenusTwoDAHA
