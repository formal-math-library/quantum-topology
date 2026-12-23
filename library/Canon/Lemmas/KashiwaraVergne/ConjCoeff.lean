import Canon.Lemmas.KashiwaraVergne.FreeLie

/-!
# Low coefficients of a conjugate of a generator

For a noncommutative formal series `g` with constant term `1` and a generator `x_k`, the
conjugate `g x_k g⁻¹` is `x_k` plus terms of higher degree. This file computes its coefficients
on words of length three when `g` has no linear term:

* `KV.Ass.coeff_triple_conj_gen`: the coefficient of `x_i x_j x_l` is
  `[l = k] g_{ij} - [i = k] g_{jl}`, where `g_{ij}` is the coefficient of `x_i x_j` in `g`.

The inverse is Mathlib's `Ring.inverse`, which is the inverse of the unit `g`
(`KV.Ass.mul_inverse_of_coeff_nil`); its coefficients on words of length at most two are
computed first (`KV.Ass.coeff_nil_inverse`, `KV.Ass.coeff_single_inverse`,
`KV.Ass.coeff_pair_inverse`).
-/

namespace KV

namespace Ass

variable {K : Type*} [Field K] {X : Type*}

/-- A series with constant term `1` is a unit. -/
theorem isUnit_of_coeff_nil {g : Ass K X} (hg : coeff [] g = 1) : IsUnit g := by
  apply GradedCompletion.isUnit_of_component_zero_eq_one
  have h1 : coeff [] (g - 1) = 0 := by
    rw [map_sub, hg, coeff_one, if_pos rfl, sub_self]
  have h2 := component_zero_eq_zero_iff.mpr h1
  rwa [map_sub, GradedCompletion.component_zero_one, sub_eq_zero] at h2

/-- A series with constant term `1` times its inverse is `1`. -/
theorem mul_inverse_of_coeff_nil {g : Ass K X} (hg : coeff [] g = 1) :
    g * Ring.inverse g = 1 :=
  Ring.mul_inverse_cancel g (isUnit_of_coeff_nil hg)

/-- The inverse of a series with constant term `1` has constant term `1`. -/
theorem coeff_nil_inverse {g : Ass K X} (hg : coeff [] g = 1) :
    coeff [] (Ring.inverse g) = 1 := by
  have h := congrArg (coeff []) (mul_inverse_of_coeff_nil hg)
  rw [coeff_mul, coeff_one, if_pos rfl] at h
  simpa [hg] using h

/-- The linear coefficients of the inverse of a series with constant term `1` are the
negatives of those of the series. -/
theorem coeff_single_inverse {g : Ass K X} (hg : coeff [] g = 1) (i : X) :
    coeff [i] (Ring.inverse g) = -coeff [i] g := by
  have h := congrArg (coeff [i]) (mul_inverse_of_coeff_nil hg)
  rw [coeff_mul, coeff_one, if_neg (by simp)] at h
  simp only [List.length_singleton, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    List.take_zero, List.drop_zero, zero_add, List.take_succ_cons, List.drop_succ_cons, hg,
    coeff_nil_inverse hg, one_mul, mul_one] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The quadratic coefficients of the inverse of a series `g` with constant term `1`: on
`x_i x_j` it is `g_i g_j - g_{ij}`. -/
theorem coeff_pair_inverse {g : Ass K X} (hg : coeff [] g = 1) (i j : X) :
    coeff [i, j] (Ring.inverse g) = coeff [i] g * coeff [j] g - coeff [i, j] g := by
  have h := congrArg (coeff [i, j]) (mul_inverse_of_coeff_nil hg)
  rw [coeff_mul, coeff_one, if_neg (by simp)] at h
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, List.take_zero, List.drop_zero, zero_add, List.take_succ_cons,
    List.drop_succ_cons, hg, coeff_nil_inverse hg, coeff_single_inverse hg, one_mul,
    mul_one] at h
  linear_combination h

variable [DecidableEq X]

/-- The coefficient of `x_i x_j x_l` in the conjugate `g x_k g⁻¹` of a generator by a series
`g` with constant term `1` and no linear term: `[l = k] g_{ij} - [i = k] g_{jl}`, where
`g_{ij}` is the coefficient of `x_i x_j` in `g`. -/
theorem coeff_triple_conj_gen {g : Ass K X} (hg : coeff [] g = 1)
    (hlin : ∀ x, coeff [x] g = 0) (i j l k : X) :
    coeff [i, j, l] (g * gen k * Ring.inverse g) =
      (if l = k then coeff [i, j] g else 0) - (if i = k then coeff [j, l] g else 0) := by
  rw [coeff_mul]
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, List.take_zero, List.drop_zero, zero_add, List.take_succ_cons,
    List.drop_succ_cons, coeff_mul_gen, coeff_nil_inverse hg, coeff_single_inverse hg,
    coeff_pair_inverse hg, hlin]
  by_cases hi : i = k <;> by_cases hl : l = k <;> simp [hi, hl, hg, sub_eq_neg_add]

end Ass

end KV
