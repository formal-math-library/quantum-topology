/-
The standard R-matrices solve the quantum Yang–Baxter equation at every parameter.
-/
import Canon.Lemmas.Hopf.FRT.YangBaxterA
import Canon.Lemmas.Hopf.FRT.YangBaxterBCD

/-!
# The standard R-matrices at every parameter

At a parameter with `q ^ 2 = 1` the standard matrix of a classical series is diagonal, and a
diagonal matrix solves the quantum Yang–Baxter equation.  With the general case this gives the
equation for every series, rank and parameter.

## Main statements

* `FurtherTheory.ClassicalRMatrix.isQYBE_rMatrix`: the equation at every parameter.
-/

open Bialgebra.FRT

universe u

namespace FurtherTheory.ClassicalRMatrix

variable {k : Type u} [Field k]

/-- A diagonal matrix solves the quantum Yang–Baxter equation. -/
theorem isQYBE_of_diagonal {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι × ι → k) :
    IsQYBE (Matrix.diagonal d) := by
  intro i j c m n e
  simp only [Matrix.diagonal_apply, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_zero,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  split_ifs <;> grind

/-- At `q ^ 2 = 1` the standard matrix is diagonal. -/
theorem rMatrix_eq_diagonal (S : ClassicalSeries) (n : ℕ) {t : kˣ}
    (hq : (t ^ S.scale) ^ 2 = 1) :
    S.rMatrix n t = Matrix.diagonal fun x => S.rMatrix n t x x := by
  have hinv : (t ^ S.scale)⁻¹ = t ^ S.scale := inv_eq_of_mul_eq_one_right (by rw [← sq, hq])
  ext x y
  rcases eq_or_ne x y with rfl | h
  · simp
  · have h' : ¬ (y.1 = x.1 ∧ y.2 = x.2) := fun e => h (Prod.ext e.1.symm e.2.symm)
    simp [ClassicalSeries.rMatrix, h, h', hinv]

/-- **The quantum Yang–Baxter equation at every parameter**, with no condition on `q`. -/
theorem isQYBE_rMatrix (S : ClassicalSeries) (n : ℕ) (t : kˣ) : IsQYBE (S.rMatrix n t) := by
  by_cases hq : (t ^ S.scale) ^ 2 = 1
  · rw [rMatrix_eq_diagonal S n hq]
    exact isQYBE_of_diagonal _
  by_cases hS : S = ClassicalSeries.A
  · subst hS
    refine isQYBE_typeA (q := t) fun i j a b => ?_
    simp only [ClassicalSeries.rMatrix, ClassicalSeries.scale, pow_one, Matrix.of_apply, ne_eq,
      not_true, false_and, if_false, sub_zero]
    split_ifs <;> grind
  · exact ClassicalSeries.isQYBE_rMatrix_of_ne_A hS hq

end FurtherTheory.ClassicalRMatrix
