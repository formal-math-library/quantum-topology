/-
Weighted two-step identities between the coefficients of the genus two Pieri rules.
-/
import Canon.Lemmas.GenusTwoDAHA.Coefficient

/-!
# Weighted paths

Twisting one Pieri rule by an A loop multiplies each step by the monomial of its label. The four
identities here compare the paths of two rules, so weighted, with the third rule; they give the
triple relation of the genus two knot operators.
-/

namespace GenusTwoDAHA

variable {K : Type*} [Field K] (s u : K)

/-- The monomial `sʲ u`, of which the eigenvalue at the label `j` is the symmetrisation. -/
def labelMonomial (j : ℤ) : K := s ^ j * u

variable {s u}

/-- The weighted paths from `(x, y, z)` to `(x + 1, y, z)`. -/
theorem weighted_raise_first (h : IsGeneric s u) {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    labelMonomial s u (y + z + 1) * (raiseCoeff s u x y z * shiftCoeff s u x (z + 1) y) +
        (labelMonomial s u (y + z - 1))⁻¹ *
          (shiftCoeff s u x y z * raiseCoeff s u (x + 1) z (y - 1)) -
        s⁻¹ * (labelMonomial s u (y + z))⁻¹ *
          (raiseCoeff s u x z y * shiftCoeff s u x (y + 1) z) -
        s⁻¹ * labelMonomial s u (y + z) *
          (shiftCoeff s u x z y * raiseCoeff s u (x + 1) y (z - 1)) =
      (s - s⁻¹) * (labelMonomial s u (x + z) * (labelMonomial s u (x + y))⁻¹) *
        raiseCoeff s u y z x := by
  have hs := h.left_ne_zero
  have hu := h.right_ne_zero
  have hP := h.bracket_one_ne_zero (n := x + y) (by omega)
  have hQ := h.bracket_one_ne_zero (n := x + z) (by omega)
  have hS := h.bracket_one_ne_zero (n := y + z) (by omega)
  have hR := h.bracket_one_ne_zero (n := y + z + 1) (by omega)
  rcases (show (y = 0 ∧ z = 0) ∨ 1 ≤ y + z by omega) with ⟨rfl, rfl⟩ | hj
  · simp only [raiseCoeff, shiftCoeff, pieriDen, add_zero, zero_add, qtBracket_zero_zero,
      mul_zero, zero_div, zero_mul, sub_zero] at *
    field_simp
    simp only [labelMonomial, qtBracket, zpow_one, zpow_zero, zpow_two]
    field_simp
  have hM := h.bracket_one_ne_zero (n := y + z - 1) (by omega)
  simp only [raiseCoeff, shiftCoeff, pieriDen]
  rw [show z + 1 + y = y + z + 1 by ring, show x + 1 + z + (y - 1) = x + y + z by ring,
    show x + 1 + (y - 1) = x + y by ring, show z + (y - 1) = y + z - 1 by ring,
    show y + 1 + z = y + z + 1 by ring, show x + 1 + y + (z - 1) = x + y + z by ring,
    show x + 1 + (z - 1) = x + z by ring, show y + (z - 1) = y + z - 1 by ring,
    show x + z + y = x + y + z by ring, show z + y = y + z by ring, show y + z + x = x + y + z by ring,
    show y + x = x + y by ring, show z + x = x + z by ring]
  field_simp
  simp only [labelMonomial, qtBracket, zpow_add₀ hs, zpow_sub₀ hs, zpow_one, zpow_zero, zpow_two]
  field_simp
  ring

/-- The weighted paths from `(x, y, z)` to `(x - 1, y, z)`. -/
theorem weighted_lower_first (h : IsGeneric s u) {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    labelMonomial s u (y + z + 1) * (shiftCoeff s u y x z * lowerCoeff s u (x - 1) z (y + 1)) +
        (labelMonomial s u (y + z - 1))⁻¹ *
          (lowerCoeff s u x y z * shiftCoeff s u (z - 1) x y) -
        s⁻¹ * (labelMonomial s u (y + z))⁻¹ *
          (shiftCoeff s u z x y * lowerCoeff s u (x - 1) y (z + 1)) -
        s⁻¹ * labelMonomial s u (y + z) *
          (lowerCoeff s u x z y * shiftCoeff s u (y - 1) x z) =
      (s - s⁻¹) * (labelMonomial s u (x + y) * (labelMonomial s u (x + z))⁻¹) *
        lowerCoeff s u y z x := by
  have hs := h.left_ne_zero
  have hu := h.right_ne_zero
  have hP := h.bracket_one_ne_zero (n := x + y) (by omega)
  have hQ := h.bracket_one_ne_zero (n := x + z) (by omega)
  have hS := h.bracket_one_ne_zero (n := y + z) (by omega)
  have hR := h.bracket_one_ne_zero (n := y + z + 1) (by omega)
  rcases (show (y = 0 ∧ z = 0) ∨ 1 ≤ y + z by omega) with ⟨rfl, rfl⟩ | hj
  · simp only [lowerCoeff, shiftCoeff, pieriDen, sub_add_cancel, add_zero, zero_add,
      qtBracket_zero_zero, mul_zero, zero_div, zero_mul, sub_zero] at *
    field_simp
    simp only [labelMonomial, qtBracket, zpow_one, zpow_zero]
    field_simp
  have hM := h.bracket_one_ne_zero (n := y + z - 1) (by omega)
  simp only [lowerCoeff, shiftCoeff, pieriDen]
  rw [show x - 1 + z + (y + 1) = x + y + z by ring, show x - 1 + (y + 1) = x + y by ring,
    show z + (y + 1) = y + z + 1 by ring, show z - 1 + y = y + z - 1 by ring,
    show x - 1 + y + (z + 1) = x + y + z by ring, show x - 1 + (z + 1) = x + z by ring,
    show y + (z + 1) = y + z + 1 by ring, show y - 1 + z = y + z - 1 by ring,
    show x + z + y = x + y + z by ring, show z + y = y + z by ring, show y + z + x = x + y + z by ring,
    show y + x = x + y by ring, show z + x = x + z by ring]
  field_simp
  simp only [labelMonomial, qtBracket, zpow_add₀ hs, zpow_sub₀ hs, zpow_one, zpow_zero]
  field_simp
  ring

/-- The weighted paths from `(x, y, z)` to `(x, y - 1, z + 1)`. -/
theorem weighted_exchange (h : IsGeneric s u) {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    labelMonomial s u (y + z + 1) * (raiseCoeff s u x y z * lowerCoeff s u x (z + 1) y) +
        (labelMonomial s u (y + z - 1))⁻¹ *
          (shiftCoeff s u x y z * shiftCoeff s u z (x + 1) (y - 1)) -
        s⁻¹ * labelMonomial s u (y + z) *
          (lowerCoeff s u x z y * raiseCoeff s u x (y - 1) z) -
        s⁻¹ * (labelMonomial s u (y + z))⁻¹ *
          (shiftCoeff s u z x y * shiftCoeff s u (x - 1) y (z + 1)) =
      (s - s⁻¹) * (labelMonomial s u (x + z) * labelMonomial s u (x + y)) *
        shiftCoeff s u z y x := by
  have hs := h.left_ne_zero
  have hu := h.right_ne_zero
  rcases (show y = 0 ∨ 1 ≤ y by omega) with rfl | hy'
  · simp
  have hP := h.bracket_one_ne_zero (n := x + y) (by omega)
  have hQ := h.bracket_one_ne_zero (n := x + z) (by omega)
  have hS := h.bracket_one_ne_zero (n := y + z) (by omega)
  have hR := h.bracket_one_ne_zero (n := y + z + 1) (by omega)
  have hM := h.bracket_one_ne_zero (n := y + z - 1) (by omega)
  simp only [raiseCoeff, shiftCoeff, lowerCoeff, pieriDen, ← add_assoc]
  rw [show x + z + 1 + y = x + y + z + 1 by ring, show z + 1 + y = y + z + 1 by ring,
    show z + (y - 1) = y + z - 1 by ring, show x + 1 + (y - 1) = x + y by ring,
    show x + (y - 1) + z = x + y + z - 1 by ring, show y - 1 + z = y + z - 1 by ring,
    show x - 1 + z + 1 = x + z by ring, show x + z + y = x + y + z by ring,
    show z + y = y + z by ring, show y + x = x + y by ring, show z + x = x + z by ring]
  field_simp
  simp only [labelMonomial, qtBracket, zpow_add₀ hs, zpow_sub₀ hs, zpow_one, zpow_zero, zpow_two]
  field_simp
  ring

/-- The weighted paths from `(x, y, z)` to `(x, y + 1, z - 1)`. -/
theorem weighted_exchange_swap (h : IsGeneric s u) {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (labelMonomial s u (y + z - 1))⁻¹ *
          (lowerCoeff s u x y z * raiseCoeff s u x (z - 1) y) +
        labelMonomial s u (y + z + 1) *
          (shiftCoeff s u y x z * shiftCoeff s u (x - 1) z (y + 1)) -
        s⁻¹ * (labelMonomial s u (y + z))⁻¹ *
          (raiseCoeff s u x z y * lowerCoeff s u x (y + 1) z) -
        s⁻¹ * labelMonomial s u (y + z) *
          (shiftCoeff s u x z y * shiftCoeff s u y (x + 1) (z - 1)) =
      (s - s⁻¹) * ((labelMonomial s u (x + z))⁻¹ * (labelMonomial s u (x + y))⁻¹) *
        shiftCoeff s u y z x := by
  have hs := h.left_ne_zero
  have hu := h.right_ne_zero
  rcases (show z = 0 ∨ 1 ≤ z by omega) with rfl | hz'
  · simp
  have hP := h.bracket_one_ne_zero (n := x + y) (by omega)
  have hQ := h.bracket_one_ne_zero (n := x + z) (by omega)
  have hS := h.bracket_one_ne_zero (n := y + z) (by omega)
  have hR := h.bracket_one_ne_zero (n := y + z + 1) (by omega)
  have hM := h.bracket_one_ne_zero (n := y + z - 1) (by omega)
  simp only [raiseCoeff, shiftCoeff, lowerCoeff, pieriDen, ← add_assoc]
  rw [show x + y + 1 + z = x + y + z + 1 by ring, show y + 1 + z = y + z + 1 by ring,
    show x + (z - 1) + y = x + y + z - 1 by ring, show z - 1 + y = y + z - 1 by ring,
    show y + (z - 1) = y + z - 1 by ring, show x + 1 + (z - 1) = x + z by ring,
    show x - 1 + y + 1 = x + y by ring, show z + y + 1 = y + z + 1 by ring,
    show x + z + y = x + y + z by ring,
    show z + y = y + z by ring, show y + x = x + y by ring, show z + x = x + z by ring]
  field_simp
  simp only [labelMonomial, qtBracket, zpow_add₀ hs, zpow_sub₀ hs, zpow_one, zpow_zero, zpow_two]
  field_simp
  ring

end GenusTwoDAHA
