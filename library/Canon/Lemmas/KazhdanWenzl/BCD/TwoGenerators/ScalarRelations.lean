/-
Scalars of two braidings with a common summand.
-/
import Mathlib.Tactic.LinearCombination

/-!
# Scalars of two braidings with a common summand

* `TubaWenzl.eq_and_eq_inv_of_values`: two scalars `u`, `v` whose squares and inverses are among the
  eigenvalues `p ^ 2`, `q ^ 2`, `p * q * v⁻¹` and `p ^ 2`, `q ^ 2`, `p * q * u⁻¹` are equal, unless
  they satisfy one of finitely many relations.
-/

namespace TubaWenzl

variable {k : Type*} [Field k] {u v s P Q : k}

/-- If `v⁻¹ = P`, then `u = v`. -/
theorem eq_of_mul_eq_one (hv0 : v ≠ 0) (hu0 : u ≠ 0) (hs : s ^ 2 = P * Q) (hu3 : u ^ 3 ≠ 1)
    (hv2 : v ^ 2 ≠ 1) (hv3 : v ^ 3 ≠ 1) (h3 : s * u ^ 3 ≠ 1) (h3' : s * v ^ 3 ≠ 1)
    (h' : v * P = 1) (h : v ^ 2 = P ∨ v ^ 2 = Q ∨ v ^ 2 * u = s)
    (g : u ^ 2 = P ∨ u ^ 2 = Q ∨ u ^ 2 * v = s) (g' : u * P = 1 ∨ u * Q = 1 ∨ v = s * u) :
    v = u := by
  rcases g' with g' | g' | g'
  · linear_combination u * h' - v * g'
  · rcases h with h | h | h
    · exact absurd (by linear_combination v * h + h') hv3
    · have e : u * v ^ 2 = 1 := by linear_combination u * h + g'
      rcases g with g | g | g
      · have e' : v * u ^ 2 = 1 := by linear_combination v * g + h'
        exact absurd (by linear_combination (u ^ 2 * v + 1) * e' - u ^ 3 * e) hu3
      · exact absurd (by linear_combination u * g + g') hu3
      · exact absurd (by linear_combination (u * v ^ 2 + 1) * e - v ^ 3 * g) h3'
    · rcases g with g | g | g
      · have e : v * u ^ 2 = 1 := by linear_combination v * g + h'
        exact absurd (by linear_combination (v * u ^ 2 + 1) * e - u ^ 3 * h) h3
      · exact absurd (by linear_combination u * g + g') hu3
      · exact mul_left_cancel₀ (mul_ne_zero hu0 hv0) (by linear_combination h - g)
  · rcases h with h | h | h
    · exact absurd (by linear_combination v * h + h') hv3
    · have e : v = u ^ 2 := mul_left_cancel₀ hv0 (by
        linear_combination (v + s * u) * g' + u ^ 2 * (hs - P * h + v * h'))
      rcases g with g | g | g
      · exact absurd (by linear_combination v * e + v * g + h') hv2
      · have e' : v = 1 := mul_left_cancel₀ hv0 (by linear_combination h - g - e)
        exact absurd (by rw [e', one_pow]) hv2
      · have e' : v * u = 1 := mul_left_cancel₀ hv0 (by
          linear_combination u * (v * e + g) - g')
        exact absurd (by linear_combination e' - u * e) hu3
    · have e : v * u ^ 2 = 1 := mul_left_cancel₀ hv0 (by linear_combination u * h - g')
      exact absurd (by linear_combination (v * u ^ 2 + 1) * e - u ^ 3 * h) h3

/-- If `v⁻¹ = s * u⁻¹`, then `u⁻¹` is not `P`. -/
theorem mul_ne_one_of_eq_mul (hv0 : v ≠ 0) (hu0 : u ≠ 0) (hs : s ^ 2 = P * Q) (hu3 : u ^ 3 ≠ 1)
    (hv2 : v ^ 2 ≠ 1) (hv3 : v ^ 3 ≠ 1) (h3' : s * v ^ 3 ≠ 1) (h' : u = s * v)
    (h : v ^ 2 = P ∨ v ^ 2 = Q ∨ v ^ 2 * u = s) (g : u ^ 2 = P ∨ u ^ 2 = Q ∨ u ^ 2 * v = s) :
    u * P ≠ 1 := by
  intro g'
  have key : u * v ^ 2 ≠ 1 := fun e => h3' (by linear_combination e - v ^ 2 * h')
  rcases h with h | h | h
  · exact key (by linear_combination u * h + g')
  · rcases g with g | g | g
    · exact hu3 (by linear_combination u * g + g')
    · have e : u = v ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 hv0) (by
        linear_combination u * (h - g) + u * (u + s * v) * h' + u * v ^ 2 * hs + Q * v ^ 2 * g' -
          v ^ 2 * h)
      exact hv2 (mul_left_cancel₀ (pow_ne_zero 2 hv0) (by
        linear_combination g - h - (u + v ^ 2) * e))
    · exact key (mul_left_cancel₀ hu0 (by linear_combination v * g - h'))
  · exact hv3 (mul_left_cancel₀ hu0 (by linear_combination v * h - h'))

/-- Let `u`, `v` be scalars and `p`, `q` two others, such that `v ^ 2` and `v⁻¹` are among `p ^ 2`,
`q ^ 2`, `p * q * u⁻¹` and `u ^ 2` and `u⁻¹` among `p ^ 2`, `q ^ 2`, `p * q * v⁻¹`. Then `u = v`,
and `u⁻¹` is one of the two squares, unless `u`, `v` or `p * q` satisfies a relation. -/
theorem eq_and_eq_inv_of_values {p q : k} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu3 : u ^ 3 ≠ 1)
    (hv2 : v ^ 2 ≠ 1) (hv3 : v ^ 3 ≠ 1) (hpq : (p * q) ^ 2 ≠ 1) (h3 : p * q * u ^ 3 ≠ 1)
    (h3' : p * q * v ^ 3 ≠ 1)
    (h : v ^ 2 = p ^ 2 ∨ v ^ 2 = q ^ 2 ∨ v ^ 2 * u = p * q)
    (h' : v * p ^ 2 = 1 ∨ v * q ^ 2 = 1 ∨ u = p * q * v)
    (g : u ^ 2 = p ^ 2 ∨ u ^ 2 = q ^ 2 ∨ u ^ 2 * v = p * q)
    (g' : u * p ^ 2 = 1 ∨ u * q ^ 2 = 1 ∨ v = p * q * u) :
    v = u ∧ (u * p ^ 2 = 1 ∨ u * q ^ 2 = 1) := by
  have hs : (p * q) ^ 2 = p ^ 2 * q ^ 2 := mul_pow p q 2
  have hs' : (p * q) ^ 2 = q ^ 2 * p ^ 2 := hs.trans (mul_comm _ _)
  rcases h' with h' | h' | h'
  · have e := eq_of_mul_eq_one hv0 hu0 hs hu3 hv2 hv3 h3 h3' h' h g g'
    exact ⟨e, .inl (e ▸ h')⟩
  · have e := eq_of_mul_eq_one hv0 hu0 hs' hu3 hv2 hv3 h3 h3' h' (or_left_comm.1 h)
      (or_left_comm.1 g) (or_left_comm.1 g')
    exact ⟨e, .inr (e ▸ h')⟩
  · rcases g' with g' | g' | g'
    · exact absurd g' (mul_ne_one_of_eq_mul hv0 hu0 hs hu3 hv2 hv3 h3' h' h g)
    · exact absurd g' (mul_ne_one_of_eq_mul hv0 hu0 hs' hu3 hv2 hv3 h3' h' (or_left_comm.1 h)
        (or_left_comm.1 g))
    · exact absurd (mul_left_cancel₀ hu0 (by linear_combination -h' - p * q * g')) hpq

end TubaWenzl
