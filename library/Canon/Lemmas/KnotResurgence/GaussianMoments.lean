/-
Integration by parts for formal Gaussian averages.
-/
import Canon.Lemmas.KnotResurgence.ConjugateSeries
import Mathlib.RingTheory.Derivation.Lie

/-!
# Integration by parts for formal Gaussian averages

For a symmetric covariance `P` the average of `xᵢ p` is the sum of the averages of the derivatives
of `p` with the weights `Pᵢⱼ`.  In two variables this computes every moment.
-/

noncomputable section

open Finset MvPolynomial

open scoped Nat

namespace NeumannZagierDatum.ConjugateSeries

variable {ι : Type*} [Fintype ι] {P : Matrix ι ι ℂ}

/-- The Laplacian commutes with derivatives. -/
theorem laplacian_pderiv (j : ι) (p : MvPolynomial ι ℂ) :
    laplacian P (pderiv j p) = pderiv j (laplacian P p) := by
  classical
  have h (a b : ι) (q : MvPolynomial ι ℂ) : pderiv a (pderiv b q) = pderiv b (pderiv a q) := by
    have h0 : ⁅(pderiv a : Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ)), pderiv b⁆ = 0 :=
      derivation_ext fun k => by
        rw [Derivation.commutator_apply, pderiv_X, pderiv_X, Pi.single_apply, Pi.single_apply]
        split_ifs <;> simp
    exact sub_eq_zero.1 ((Derivation.commutator_apply _).symm.trans (DFunLike.congr_fun h0 q))
  simp only [laplacian, map_sum, pderiv_C_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => congrArg _ ?_
  rw [h b j, h a j]

/-- The Laplacian of a product with a variable. -/
theorem laplacian_X_mul (hP : P.IsSymm) (i : ι) (p : MvPolynomial ι ℂ) :
    laplacian P (X i * p) = X i * laplacian P p + C 2 * ∑ j, C (P i j) * pderiv j p := by
  classical
  have h (a b : ι) : C (P a b) * pderiv a (pderiv b (X i * p)) =
      X i * (C (P a b) * pderiv a (pderiv b p)) + (if i = b then C (P a b) * pderiv a p else 0) +
        if i = a then C (P a b) * pderiv b p else 0 := by
    simp only [pderiv_mul, pderiv_X, Pi.single_apply, map_add, apply_ite (pderiv a),
      map_zero, ite_mul, one_mul, zero_mul]
    split_ifs <;> ring
  simp only [laplacian, h, sum_add_distrib, sum_ite_eq, sum_ite_irrel, sum_const_zero, mem_univ,
    if_true, ← mul_sum, hP.apply i]
  rw [show (C 2 : MvPolynomial ι ℂ) = 2 from rfl]
  ring

/-- The iterated Laplacian of a product with a variable. -/
theorem iterate_laplacian_X_mul (hP : P.IsSymm) (i : ι) (k : ℕ) (p : MvPolynomial ι ℂ) :
    (laplacian P)^[k] (X i * p) = X i * (laplacian P)^[k] p +
      C (2 * k : ℂ) * (laplacian P)^[k - 1] (∑ j, C (P i j) * pderiv j p) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    have hD : (∑ j, C (P i j) * pderiv j (laplacian P p)) =
        laplacian P (∑ j, C (P i j) * pderiv j p) := by
      classical
      have hs (s : Finset ι) : laplacian P (∑ j ∈ s, C (P i j) * pderiv j p) =
          ∑ j ∈ s, C (P i j) * pderiv j (laplacian P p) := by
        induction s using Finset.induction_on with
        | empty => simp [laplacian_zero]
        | insert a s ha ih =>
          rw [sum_insert ha, laplacian_add, ih, sum_insert ha, laplacian_C_mul, laplacian_pderiv]
      exact (hs univ).symm
    rw [Function.iterate_succ_apply, laplacian_X_mul hP, iterate_laplacian_add,
      iterate_laplacian_C_mul, ih, hD, ← Function.iterate_succ_apply, Nat.add_sub_cancel]
    rcases k with _ | k
    · simp
    · rw [Nat.add_sub_cancel, ← Function.iterate_succ_apply, Nat.succ_eq_add_one]
      push_cast
      simp only [map_mul, map_add, map_one, Nat.succ_eq_add_one]
      ring

/-- **Integration by parts**: the average of `xᵢ p` is that of the derivative of `p` along the row
`i` of the covariance. -/
theorem gaussianAverage_X_mul (hP : P.IsSymm) (i : ι) (p : MvPolynomial ι ℂ) :
    gaussianAverage P (X i * p) = gaussianAverage P (∑ j, C (P i j) * pderiv j p) := by
  set q := ∑ j, C (P i j) * pderiv j p with hq
  have h1 := iterate_laplacian_eq_zero P (X i * p)
  have h2 := iterate_laplacian_eq_zero P q
  set M := max ((X i * p).totalDegree + 1) (q.totalDegree + 1)
  rw [gaussianAverage_eq P _ (M + 1) (iterate_laplacian_eq_zero_of_le P _ h1 (by omega)),
    gaussianAverage_eq P _ M (iterate_laplacian_eq_zero_of_le P _ h2 (by omega)),
    sum_range_succ']
  simp only [iterate_laplacian_X_mul hP, ← hq]
  simp
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.factorial_succ]
  push_cast
  have : (k + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero k
  field_simp
  ring

variable {P : Matrix (Fin 2) (Fin 2) ℂ}

/-- The moments in two variables, by recursion on the exponent of the first. -/
theorem average_mono_succ (hP : P.IsSymm) (a b : ℕ) : gaussianAverage P (mono (a + 1) b) =
    P 0 0 * a * gaussianAverage P (mono (a - 1) b) +
      P 0 1 * b * gaussianAverage P (mono a (b - 1)) := by
  rw [show mono (a + 1) b = X 0 * mono a b by rw [mono_eq, mono_eq]; ring,
    gaussianAverage_X_mul hP, Fin.sum_univ_two, gaussianAverage_add, pderiv_mono_zero,
    pderiv_mono_one, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, gaussianAverage_C_mul,
    gaussianAverage_C_mul]

/-- The moments of the second variable, by recursion. -/
theorem average_mono_zero_succ (hP : P.IsSymm) (b : ℕ) : gaussianAverage P (mono 0 (b + 1)) =
    P 1 1 * b * gaussianAverage P (mono 0 (b - 1)) := by
  rw [show mono 0 (b + 1) = X 1 * mono 0 b by rw [mono_eq, mono_eq]; ring,
    gaussianAverage_X_mul hP, Fin.sum_univ_two, gaussianAverage_add, pderiv_mono_zero,
    pderiv_mono_one, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, gaussianAverage_C_mul,
    gaussianAverage_C_mul]
  simp

end NeumannZagierDatum.ConjugateSeries

end
