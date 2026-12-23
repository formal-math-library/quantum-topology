import Canon.Lemmas.KashiwaraVergne.TorsorStep

/-!
# The coefficient of `s ^ 3` of a Duflo function is free

Proposition 6.2 of Alekseev and Torossian says that the even part of a Duflo function of a
solution of the generalized Kashiwara–Vergne problem is determined, while every odd series
without linear term is the odd part of a Duflo function of some solution. This file proves the
second half in degree three.

The tangential derivation `σ = ([y, [y, x]], [x, [x, y]])` kills `x + y`, and its divergence is
the class of `x y y + y x x`, which is `-1 / 3` times the class of `x ^ 3 + y ^ 3 - (x + y) ^ 3`.
So a solution multiplied on the right by `exp (-3 c σ)` is a solution, whose Duflo functions are
those of the first with `c s ^ 3` added (`KV.exists_isSolution_add_monomial_three`).
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

variable {K : Type*} [Field K]

/-- The tuple `σ = ([y, [y, x]], [x, [x, y]])` of Lie polynomials of degree three. -/
private noncomputable def sigmaThree : Fin 2 → Ass K (Fin 2) :=
  ![gen 1 * (gen 1 * gen 0 - gen 0 * gen 1) - (gen 1 * gen 0 - gen 0 * gen 1) * gen 1,
    gen 0 * (gen 0 * gen 1 - gen 1 * gen 0) - (gen 0 * gen 1 - gen 1 * gen 0) * gen 0]

/-- The tuple `σ` is a tangential derivation. -/
private theorem sigmaThree_mem_tder : (sigmaThree : Fin 2 → Ass K (Fin 2)) ∈ tder K 2 := by
  refine mem_tder_iff.mpr fun k => ?_
  fin_cases k
  · exact ⟨mul_sub_mul_mem_lie (gen_mem_lie 1)
      (mul_sub_mul_mem_lie (gen_mem_lie 1) (gen_mem_lie 0)),
      by simp [sigmaThree, coeff_gen_mul, coeff_mul_gen]⟩
  · exact ⟨mul_sub_mul_mem_lie (gen_mem_lie 0)
      (mul_sub_mul_mem_lie (gen_mem_lie 0) (gen_mem_lie 1)),
      by simp [sigmaThree, coeff_gen_mul, coeff_mul_gen]⟩

/-- The tangential derivation of `σ` kills `x + y`: `[x, [y, [y, x]]] + [y, [x, [x, y]]] = 0`. -/
private theorem tupleDer_sigmaThree :
    tupleDer (sigmaThree : Fin 2 → Ass K (Fin 2)) (gen 0 + gen 1) = 0 := by
  rw [map_add, tupleDer_gen, tupleDer_gen]
  simp only [sigmaThree, Matrix.cons_val_zero, Matrix.cons_val_one, mul_sub, sub_mul, mul_assoc]
  abel

/-- The divergence of `σ` is the class of `x y y + y x x`. -/
private theorem div_sigmaThree :
    div (sigmaThree : Fin 2 → Ass K (Fin 2)) =
      tr.mk (gen 0 * (gen 1 * gen 1) + gen 1 * (gen 0 * gen 0)) := by
  have e0 : partialDeriv 0 (gen 1 * (gen 1 * gen 0 - gen 0 * gen 1) -
      (gen 1 * gen 0 - gen 0 * gen 1) * gen 1 : Ass K (Fin 2)) = gen 1 * gen 1 := by
    simp only [mul_sub, sub_mul, ← mul_assoc, map_sub, partialDeriv_mul_gen]
    simp
  have e1 : partialDeriv 1 (gen 0 * (gen 0 * gen 1 - gen 1 * gen 0) -
      (gen 0 * gen 1 - gen 1 * gen 0) * gen 0 : Ass K (Fin 2)) = gen 0 * gen 0 := by
    simp only [mul_sub, sub_mul, ← mul_assoc, map_sub, partialDeriv_mul_gen]
    simp
  rw [div_apply, Fin.sum_univ_two]
  simp only [sigmaThree, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [e0, e1]

variable [CharZero K]

/-- In `tr_2`, the class of `x y y + y x x` is `-1 / 3` times the class of
`x ^ 3 + y ^ 3 - (x + y) ^ 3`. -/
private theorem tr.mk_cube_sub :
    tr.mk (gen 0 * (gen 1 * gen 1) + gen 1 * (gen 0 * gen 0) : Ass K (Fin 2)) =
      tr.mk ((-1 / 3 : K) • (gen 0 ^ 3 + gen 1 ^ 3 - (gen 0 + gen 1) ^ 3)) := by
  have e1 : tr.mk (gen 0 * (gen 0 * gen 1) : Ass K (Fin 2)) =
      tr.mk (gen 1 * (gen 0 * gen 0)) := by
    rw [← mul_assoc, tr.mk_mul_comm]
  have e2 : tr.mk (gen 0 * (gen 1 * gen 0) : Ass K (Fin 2)) =
      tr.mk (gen 1 * (gen 0 * gen 0)) := by
    rw [tr.mk_mul_comm, mul_assoc]
  have e3 : tr.mk (gen 1 * (gen 1 * gen 0) : Ass K (Fin 2)) =
      tr.mk (gen 0 * (gen 1 * gen 1)) := by
    rw [← mul_assoc, tr.mk_mul_comm]
  have e4 : tr.mk (gen 1 * (gen 0 * gen 1) : Ass K (Fin 2)) =
      tr.mk (gen 0 * (gen 1 * gen 1)) := by
    rw [tr.mk_mul_comm, mul_assoc]
  have h : (gen 0 ^ 3 + gen 1 ^ 3 - (gen 0 + gen 1) ^ 3 : Ass K (Fin 2)) =
      -(gen 0 * (gen 0 * gen 1) + gen 0 * (gen 1 * gen 0) + gen 1 * (gen 0 * gen 0) +
        (gen 1 * (gen 1 * gen 0) + gen 1 * (gen 0 * gen 1) + gen 0 * (gen 1 * gen 1))) := by
    simp only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_assoc]
    abel
  simp only [map_smul, h, map_neg, map_add, e1, e2, e3, e4]
  module

/-- **Proposition 6.2 of Alekseev–Torossian in degree three.** From a solution of the
generalized Kashiwara–Vergne problem with the Duflo function `a`, the product with
`exp (-3 c σ)` on the right is a solution with the Duflo function `a + c s ^ 3`, for every
scalar `c`: the coefficient of `s ^ 3` of a Duflo function is free. -/
theorem exists_isSolution_add_monomial_three {u : tder K 2} (hu : IsSolution u)
    {a : PowerSeries K} (ha : IsDufloFunction u a) (c : K) :
    ∃ v : tder K 2, IsSolution v ∧ IsDufloFunction v (a + PowerSeries.monomial 3 c) := by
  have hg : (-3 * c) • (sigmaThree : Fin 2 → Ass K (Fin 2)) ∈ tder K 2 :=
    Submodule.smul_mem _ _ sigmaThree_mem_tder
  have hsp : tupleDer ((-3 * c) • (sigmaThree : Fin 2 → Ass K (Fin 2))) (gen 0 + gen 1) = 0 := by
    rw [tupleDer_smul, LinearMap.smul_apply, tupleDer_sigmaThree, smul_zero]
  have hdiv : div ((-3 * c) • (sigmaThree : Fin 2 → Ass K (Fin 2))) =
      tr.mk (c • (gen 0 ^ 3 + gen 1 ^ 3 - (gen 0 + gen 1) ^ 3)) := by
    rw [map_smul, div_sigmaThree, tr.mk_cube_sub, ← map_smul, smul_smul]
    congr 2
    ring
  have hD := isDufloFunction_bch_of_special u.2 hg hu.1 ha hsp (by norm_num) hdiv
  refine ⟨⟨_, bch_mem_tder u.2 hg⟩, ⟨?_, _, hD⟩, hD⟩
  change tanExp (bch (u : Fin 2 → Ass K (Fin 2)) _) (gen 0 + gen 1) = ch (gen 0) (gen 1)
  rw [tanExp_bch (tder_le_tupleDegGE_one 2 u.2) (tder_le_tupleDegGE_one 2 hg),
    Module.End.mul_apply, tanExp_apply_of_tupleDer_eq_zero _ hsp]
  exact hu.1

end KV
