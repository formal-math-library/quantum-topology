import Canon.Lemmas.Graph.Cable.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The weights of the cable graphs

The weights of the two cables of a diagram are rational functions of a root `x` of
`X ^ 2 + 3 * X + 1`, the value of `t ^ (1 / 2)` at which the loop value `-x - x⁻¹` of the Jones
state sum is `3`. This file shows that none of them vanishes, that such a root in `ℂ` is no
root of unity, and that there is one, integral over `ℚ`.

* `Graph.Cable.weight_ne_zero`, `Graph.Cable.weight₂_ne_zero`, `Graph.Cable.kappa_ne_zero`.
* `Graph.Cable.pow_ne_one_of_root`, `Graph.Cable.exists_root`.
-/

namespace Graph.Cable

open Polynomial

section Weights

variable {M : Type*} [Field M] [CharZero M]

/-- A root of `X ^ 2 + 3 * X + 1` is not zero. -/
theorem ne_zero_of_root {x : M} (hx : x ^ 2 + 3 * x + 1 = 0) : x ≠ 0 := by
  rintro rfl
  norm_num at hx

/-- The weights of the first cable do not vanish. -/
theorem weight_ne_zero {x : M} (hx : x ^ 2 + 3 * x + 1 = 0) (c : Fin 5) : weight x c ≠ 0 := by
  have h2 : x + 2 ≠ 0 := fun h => by
    have h' : (-1 : M) = 0 := by linear_combination hx - (x + 1) * h
    norm_num at h'
  have h3 : (3 : M) ≠ 0 := by norm_num
  have h4 : (-4 : M) ≠ 0 := by norm_num
  have hx0 := ne_zero_of_root hx
  fin_cases c
  · exact h4
  · exact one_ne_zero
  · exact div_ne_zero h2 h3
  · exact one_ne_zero
  · exact div_ne_zero (mul_ne_zero hx0 h2) h3

/-- No weight of the first cable is `-2`. -/
theorem weight_add_two_ne_zero {x : M} (hx : x ^ 2 + 3 * x + 1 = 0) (c : Fin 5) :
    weight x c + 2 ≠ 0 := by
  have h8 : x + 8 ≠ 0 := fun h => by
    have h' : (41 : M) = 0 := by linear_combination hx - (x - 5) * h
    norm_num at h'
  have h5 : x - 5 ≠ 0 := fun h => by
    have h' : (41 : M) = 0 := by linear_combination hx - (x + 8) * h
    norm_num at h'
  fin_cases c
  · change (-4 : M) + 2 ≠ 0
    norm_num
  · change (1 : M) + 2 ≠ 0
    norm_num
  · change (x + 2) / 3 + 2 ≠ 0
    intro h
    exact h8 (by linear_combination 3 * h)
  · change (1 : M) + 2 ≠ 0
    norm_num
  · change x * (x + 2) / 3 + 2 ≠ 0
    intro h
    exact h5 (by linear_combination hx - 3 * h)

/-- A class of the second cable is `0`, `1` or a second class. -/
theorem eq_zero_or_eq_one_or_eq_secondClass (c : Fin 12) :
    c = 0 ∨ c = 1 ∨ ∃ k s, c = secondClass k s := by
  revert c
  decide

/-- The weights of the second cable do not vanish. -/
theorem weight₂_ne_zero {x : M} (hx : x ^ 2 + 3 * x + 1 = 0) (c : Fin 12) :
    weight₂ x c ≠ 0 := by
  have h3 : (3 : M) ≠ 0 := by norm_num
  rcases eq_zero_or_eq_one_or_eq_secondClass c with rfl | rfl | ⟨k, s, rfl⟩
  · rw [weight₂_zero]
    norm_num
  · rw [weight₂_one]
    exact one_ne_zero
  · cases s
    · rw [weight₂_secondClass_false]
      exact div_ne_zero (neg_ne_zero.2 (weight_add_two_ne_zero hx k)) (by norm_num)
    · rw [weight₂_secondClass_true]
      exact div_ne_zero (neg_ne_zero.2 (weight_add_two_ne_zero hx k))
        (mul_ne_zero h3 (weight_ne_zero hx k))

/-- The constant of the second cable does not vanish. -/
theorem kappa_ne_zero {x : M} (hx : x ^ 2 + 3 * x + 1 = 0) : kappa x ≠ 0 := by
  have h := weight₂_ne_zero hx
  unfold kappa
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (div_ne_zero (by norm_num) (by norm_num)) (pow_ne_zero 2 (h 3))) (h 5)) (h 7)) (h 9)) (h 11)

end Weights

/-- A root of `X ^ 2 + 3 * X + 1` in the complex numbers is no root of unity: it is not of
modulus one, since `3 * z = -(z ^ 2 + 1)`. -/
theorem pow_ne_one_of_root {z : ℂ} (hz : z ^ 2 + 3 * z + 1 = 0) (m : ℕ) (hm : 0 < m) :
    z ^ m ≠ 1 := by
  intro h
  have hn : ‖z‖ = 1 := by
    have h1 : ‖z‖ ^ m = 1 := by rw [← norm_pow, h, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hm.ne').1 h1
  have h3 : 3 * z = -(z ^ 2 + 1) := by linear_combination hz
  have h4 : ‖3 * z‖ = 3 := by
    rw [norm_mul, hn, mul_one]
    norm_num
  have h5 : ‖-(z ^ 2 + 1)‖ ≤ 2 := by
    rw [norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow, hn, norm_one]
    norm_num
  rw [h3] at h4
  linarith

/-- The polynomial `X ^ 2 + 3 * X + 1` has a root in the complex numbers, and the root is
integral over the rational numbers. -/
theorem exists_root : ∃ z : ℂ, z ^ 2 + 3 * z + 1 = 0 ∧ IsIntegral ℚ z := by
  have hdeg : (X ^ 2 + C 3 * X + 1 : ℂ[X]).degree ≠ 0 := by
    have h : (X ^ 2 + C 3 * X + 1 : ℂ[X]).degree = 2 := by compute_degree!
    rw [h]
    norm_num
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (X ^ 2 + C 3 * X + 1 : ℂ[X]) hdeg
  have hz' : z ^ 2 + 3 * z + 1 = 0 := by simpa using hz
  refine ⟨z, hz', X ^ 2 + C 3 * X + 1, ?_, ?_⟩
  · monicity!
  · simpa using hz'

end Graph.Cable
