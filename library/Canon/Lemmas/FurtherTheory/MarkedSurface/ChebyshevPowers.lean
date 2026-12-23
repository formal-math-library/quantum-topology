/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KhovanovRozansky.Potential
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Powers as positive combinations of Chebyshev polynomials

The power `x ^ k` is the sum of `k.choose j * a ^ j` times the `(k - 2 j)`-th Dickson polynomial of
the first kind in `x` with parameter `a`, where the last summand for an even `k` has no polynomial.

## Main results

* `FurtherTheory.pow_eq_sum_dickson`: the expansion.
-/

open Finset Polynomial

namespace FurtherTheory

/-- The power `(u + v) ^ k` in the power sums of `u` and `v`. -/
theorem add_pow_eq_sum_pow_add_pow {A : Type*} [CommRing A] (u v : A) (k : ℕ) :
    (u + v) ^ k = ∑ j ∈ range (k / 2 + 1), k.choose j * (u * v) ^ j *
      if k = 2 * j then 1 else u ^ (k - 2 * j) + v ^ (k - 2 * j) := by
  set f : ℕ → A := fun i => u ^ i * v ^ (k - i) * k.choose i with hf
  have h1 : ∀ j ∈ range (k / 2 + 1), k.choose j * (u * v) ^ j *
      (if k = 2 * j then 1 else u ^ (k - 2 * j) + v ^ (k - 2 * j)) =
        f j + if k = 2 * j then 0 else f (k - j) := by
    intro j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le
      (show 2 * j ≤ k by have := mem_range.1 hj; omega)
    have e1 : 2 * j + m - 2 * j = m := by omega
    have e2 : 2 * j + m - j = j + m := by omega
    have e3 : 2 * j + m - (j + m) = j := by omega
    have e4 : (2 * j + m).choose (j + m) = (2 * j + m).choose j := by
      rw [← Nat.choose_symm (by omega : j ≤ 2 * j + m), e2]
    simp only [hf, e1, e2, e3, e4]
    split_ifs with h
    · obtain rfl : m = 0 := by omega
      simp; ring
    · ring
  rw [sum_congr rfl h1, sum_add_distrib, add_pow,
    ← sum_range_add_sum_Ico f (by omega : k / 2 + 1 ≤ k + 1)]
  congr 1
  rw [sum_ite, sum_const_zero, zero_add]
  refine (sum_nbij' (fun j => k - j) (fun j => k - j) ?_ ?_ ?_ ?_ fun _ _ => rfl).symm <;>
    simp only [mem_filter, mem_range, mem_Ico] <;> omega

/-- **A power of `x` is a positive combination of the Chebyshev polynomials** with parameter `a`. -/
theorem pow_eq_sum_dickson {F : Type*} [Field F] (a x : F) (k : ℕ) :
    x ^ k = ∑ j ∈ range (k / 2 + 1), k.choose j * a ^ j *
      if k = 2 * j then 1 else (dickson 1 a (k - 2 * j)).eval x := by
  let φ := algebraMap F (AlgebraicClosure F)
  have hdeg : (X ^ 2 - C (φ x) * X + C (φ a)).degree = 2 := by compute_degree!
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root _ (hdeg.trans_ne two_ne_zero)
  have ha : φ a = u * (φ x - u) := by simp at hu; linear_combination hu
  have hx : φ x = u + (φ x - u) := by ring
  refine φ.injective ?_
  rw [map_pow, map_sum, hx, add_pow_eq_sum_pow_add_pow]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, map_pow, map_natCast, apply_ite φ, map_one, ← ha, ← eval_map_apply,
    map_dickson, ha, ← KhovanovRozansky.dickson_eval_add_mul, ← hx]

end FurtherTheory
