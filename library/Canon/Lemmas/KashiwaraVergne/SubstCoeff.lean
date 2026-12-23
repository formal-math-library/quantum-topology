import Canon.Lemmas.KashiwaraVergne.TanExp

/-!
# Coefficients of a substituted series in low degrees

Let `Ψ` be a noncommutative formal series in the letters `Y` and `b p`, for `p` in `Y`, series
without constant term in the letters `X`. This file computes the coefficients of the series
`Ψ(b)` obtained by substitution at the words of length at most two:

* `KV.Ass.coeff_nil_subst`: the constant term is that of `Ψ`;
* `KV.Ass.coeff_single_subst`: the coefficient of a letter `i` is `∑ p, Ψ_p (b p)_i`;
* `KV.Ass.coeff_pair_subst`: the coefficient of a word `i j` is
  `∑ p, Ψ_p (b p)_{ij} + ∑ p q, Ψ_{pq} (b p)_i (b q)_j`.

They follow from the fact that a series agrees with its terms of degree at most two up to
degree three (`KV.Ass.sub_truncation_mem_degreeGE`). The file also gives the coefficient of a
letter in a product `e^{c s} f` (`KV.Ass.coeff_single_exp_smul_mul`).
-/

open GradedCompletion (degreeGE)
open FreeAlgebra (gradedPart)

namespace KV

open Ass

variable {K : Type*} [Field K] {X Y : Type*}

/-- A series agrees up to degree three with its terms of degree at most two: the constant
term, the letters and the words of two letters, with their coefficients. -/
theorem Ass.sub_truncation_mem_degreeGE [Fintype X] (f : Ass K X) :
    f - (algebraMap K (Ass K X) (coeff [] f) + ∑ p, coeff [p] f • gen p +
      ∑ p, ∑ q, coeff [p, q] f • (gen p * gen q)) ∈ degreeGE (gradedPart K X) 3 := by
  classical
  rw [mem_degreeGE_iff_coeff]
  intro w hw
  have h1 : ∀ v : List X, coeff v (algebraMap K (Ass K X) (coeff [] f)) =
      if v = [] then coeff [] f else 0 := by
    intro v
    rw [Algebra.algebraMap_eq_smul_one, map_smul, coeff_one, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
  simp only [map_sub, map_add, map_sum, map_smul, smul_eq_mul, h1, coeff_gen, coeff_gen_mul]
  match w, hw with
  | [], _ => simp
  | [i], _ => simp
  | [i, j], _ => simp
  | _ :: _ :: _ :: _, hw => exact absurd hw (by simp)

/-- Substitution keeps the constant term. -/
theorem Ass.coeff_nil_subst (b : Y → Ass K X) (Ψ : Ass K Y) :
    coeff [] (subst b Ψ) = coeff [] Ψ := by
  have h := subst_mem_degreeGE b (sub_algebraMap_coeff_nil_mem Ψ)
  rw [map_sub, subst_algebraMap, mem_degreeGE_one_iff, map_sub, coeff_nil_algebraMap,
    sub_eq_zero] at h
  exact h

/-- The series `Ψ(b)` agrees up to degree three with the value of the terms of `Ψ` of degree at
most two. -/
private theorem subst_sub_mem_degreeGE [Fintype Y] {b : Y → Ass K X}
    (hb : ∀ p, coeff [] (b p) = 0) (Ψ : Ass K Y) :
    subst b Ψ - (algebraMap K (Ass K X) (coeff [] Ψ) + ∑ p, coeff [p] Ψ • b p +
      ∑ p, ∑ q, coeff [p, q] Ψ • (b p * b q)) ∈ degreeGE (gradedPart K X) 3 := by
  have h := subst_mem_degreeGE b (sub_truncation_mem_degreeGE Ψ)
  simp only [map_sub, map_add, map_sum, map_smul, subst_algebraMap, subst_mul,
    subst_gen_of_coeff_nil (hb _)] at h
  exact h

/-- The coefficient of a letter `i` in `Ψ(b)`, for series `b p` without constant term: the sum
over the letters `p` of the coefficient of `p` in `Ψ` times the coefficient of `i` in `b p`. -/
theorem Ass.coeff_single_subst [Fintype Y] {b : Y → Ass K X} (hb : ∀ p, coeff [] (b p) = 0)
    (Ψ : Ass K Y) (i : X) :
    coeff [i] (subst b Ψ) = ∑ p, coeff [p] Ψ * coeff [i] (b p) := by
  rw [coeff_eq_of_sub_mem_degreeGE (subst_sub_mem_degreeGE hb Ψ) (by simp)]
  have h1 : coeff [i] (algebraMap K (Ass K X) (coeff [] Ψ)) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, coeff_one, if_neg (List.cons_ne_nil i []),
      smul_zero]
  have h2 : ∀ p q, coeff [i] (b p * b q) = 0 := by
    intro p q
    rw [coeff_mul]
    simp [Finset.sum_range_succ, hb p, hb q]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, h1, h2, mul_zero, Finset.sum_const_zero,
    zero_add, add_zero]

/-- The coefficient of a word `i j` in `Ψ(b)`, for series `b p` without constant term: the sum
over the letters `p` of the coefficient of `p` in `Ψ` times the coefficient of `i j` in `b p`,
plus the sum over the words `p q` of the coefficient of `p q` in `Ψ` times the coefficients of
`i` in `b p` and of `j` in `b q`. -/
theorem Ass.coeff_pair_subst [Fintype Y] {b : Y → Ass K X} (hb : ∀ p, coeff [] (b p) = 0)
    (Ψ : Ass K Y) (i j : X) :
    coeff [i, j] (subst b Ψ) = ∑ p, coeff [p] Ψ * coeff [i, j] (b p) +
      ∑ p, ∑ q, coeff [p, q] Ψ * (coeff [i] (b p) * coeff [j] (b q)) := by
  rw [coeff_eq_of_sub_mem_degreeGE (subst_sub_mem_degreeGE hb Ψ) (by simp)]
  have h1 : coeff [i, j] (algebraMap K (Ass K X) (coeff [] Ψ)) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, coeff_one, if_neg (List.cons_ne_nil i [j]),
      smul_zero]
  have h2 : ∀ p q, coeff [i, j] (b p * b q) = coeff [i] (b p) * coeff [j] (b q) := by
    intro p q
    rw [coeff_mul]
    simp [Finset.sum_range_succ, hb p, hb q]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, h1, h2, zero_add]

/-- The coefficient of a letter `i` in a product `e^{c s} f`, for a series `f` with constant
term `1`: it is `c` times the coefficient of `i` in `s` plus the coefficient of `i` in `f`. -/
theorem Ass.coeff_single_exp_smul_mul [CharZero K] (c : K) (s : Ass K X) {f : Ass K X}
    (hf : coeff [] f = 1) (i : X) :
    coeff [i] (GradedCompletion.exp (c • s) * f) = c * coeff [i] s + coeff [i] f := by
  have h0 : coeff [] (GradedCompletion.exp (c • s)) = 1 := by simp [coeff_exp, coeff_one]
  have h1 : coeff [i] (GradedCompletion.exp (c • s)) = c * coeff [i] s := by
    simp [coeff_exp, Finset.sum_range_succ, coeff_one]
  rw [coeff_mul, List.length_singleton, Finset.sum_range_succ, Finset.sum_range_one,
    List.take_zero, List.drop_zero, h0, one_mul, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, h1, hf, mul_one, add_comm]

end KV
