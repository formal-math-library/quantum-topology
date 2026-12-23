/-
The Casimir element on the spin matrices.
-/
import Canon.Lemmas.LieSuper.SlTwoTrace.Spin

/-!
# The Casimir element of the spin matrices

Only scalars commute with the three spin matrices of a dimension, so the sum of their squares is
a scalar, and its trace gives `-(n² - 1) / 4`.

## Main results

* `SlTwoTrace.exists_eq_smul_one_of_forall_commute`
* `SlTwoTrace.sum_spinMatrix_mul_self`
-/

noncomputable section

open Finset

namespace SlTwoTrace

variable (n : ℕ)

/-- Only scalars commute with the three spin matrices. -/
theorem exists_eq_smul_one_of_forall_commute (Q : Matrix (Fin n) (Fin n) ℂ)
    (hQ : ∀ a, Commute Q (spinMatrix n a)) : ∃ r : ℂ, Q = r • 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, Subsingleton.elim _ _⟩
  have hH : Commute Q (rep n (Complex.I / 2) 0 0) := hQ 2
  have hE : Commute Q (rep n (0 : ℂ) 1 0) := by
    have e : rep n (0 : ℂ) 1 0 = (-Complex.I) • spinMatrix n 0 + spinMatrix n 1 := by
      ext i j
      simp only [spinMatrix, rep, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      split_ifs <;> grind [Complex.I_mul_I]
    rw [e]
    exact ((hQ 0).smul_right _).add_right (hQ 1)
  have hdiag : rep n (Complex.I / 2) 0 0 =
      Matrix.diagonal fun i => (weight n i : ℂ) * (Complex.I / 2) := by
    ext i j
    simp only [rep, Matrix.of_apply, Matrix.diagonal_apply, mul_zero, ite_self]
  have hoff : ∀ i j, i ≠ j → Q i j = 0 := fun i j hij => by
    have h := congrFun (congrFun hH.eq i) j
    rw [hdiag, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    have hw : (weight n j : ℂ) ≠ weight n i := fun e => by
      have e' : weight n j = weight n i := by exact_mod_cast e
      simp only [weight] at e'
      exact hij (Fin.ext (by omega))
    have h' : ((weight n j : ℂ) - weight n i) * (Complex.I / 2) * Q i j = 0 := by
      linear_combination h
    simpa [sub_ne_zero.2 hw, Complex.I_ne_zero] using h'
  set d : Fin n → ℂ := fun i => Q i i
  have hQd : Q = Matrix.diagonal d := by
    ext i j
    rcases eq_or_ne i j with rfl | h
    · rw [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ h, hoff i j h]
  have hstep : ∀ m (h : m + 1 < n), d ⟨m + 1, h⟩ = d ⟨m, Nat.lt_of_succ_lt h⟩ := fun m h => by
    have e := congrFun (congrFun hE.eq ⟨m, Nat.lt_of_succ_lt h⟩) ⟨m + 1, h⟩
    rw [hQd, Matrix.mul_diagonal, Matrix.diagonal_mul] at e
    simp only [rep, Matrix.of_apply, Fin.mk.injEq, show ¬ m = m + 1 by omega, if_false, if_true,
      mul_one] at e
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (show m + 1 ≠ 0 by omega))
      (by linear_combination -e)
  have hconst : ∀ m (h : m < n), d ⟨m, h⟩ = d ⟨0, hn⟩ := fun m => by
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih => exact fun h => (hstep m h).trans (ih _)
  refine ⟨d ⟨0, hn⟩, ?_⟩
  rw [hQd, Matrix.smul_one_eq_diagonal]
  exact congrArg _ (funext fun i => hconst i i.2)

/-- The sum of the squares of an arithmetic progression of step two. -/
theorem sum_range_sub_two_mul_sq (x : ℂ) :
    ∀ m : ℕ, ∑ i ∈ range m, (x - 2 * (i : ℂ)) ^ 2 =
      m * x ^ 2 - 2 * m * (m - 1) * x + 2 * m * (m - 1) * (2 * m - 1) / 3
  | 0 => by simp
  | m + 1 => by
    rw [sum_range_succ, sum_range_sub_two_mul_sq x m]
    push_cast
    ring

/-- The sum of the squares of the weights. -/
theorem sum_weight_sq : ∑ i : Fin n, (weight n i : ℂ) ^ 2 = n * ((n : ℂ) ^ 2 - 1) / 3 := by
  have h := sum_range_sub_two_mul_sq ((n : ℂ) - 1) n
  rw [← Fin.sum_univ_eq_sum_range (fun i => ((n : ℂ) - 1 - 2 * (i : ℂ)) ^ 2) n] at h
  simp only [weight]
  push_cast
  rw [h]
  ring

/-- **The Casimir element** in the spin matrices of dimension `n`. -/
theorem sum_spinMatrix_mul_self :
    ∑ a, spinMatrix n a * spinMatrix n a = (-((n : ℂ) ^ 2 - 1) / 4) • 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  obtain ⟨r, hr⟩ := exists_eq_smul_one_of_forall_commute n
    (∑ a, spinMatrix n a * spinMatrix n a) fun b => by
    refine sub_eq_zero.1 ?_
    rw [sum_mul, mul_sum, ← sum_sub_distrib]
    rw [sum_congr rfl (g := fun a => spinMatrix n a *
        (spinMatrix n a * spinMatrix n b - spinMatrix n b * spinMatrix n a) +
        (spinMatrix n a * spinMatrix n b - spinMatrix n b * spinMatrix n a) * spinMatrix n a)
      fun a _ => by noncomm_ring]
    have hε : Jacobi.epsilonInt = fun a b c => (![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]],
        ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]],
        ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]] a b c : ℤ) := by decide
    simp only [spinMatrix_commutator, Fin.sum_univ_three, Jacobi.epsilon, hε]
    fin_cases b <;> simp
  have ht : ∀ a, Matrix.trace (spinMatrix n a * spinMatrix n a) =
      -(n * ((n : ℂ) ^ 2 - 1) / 3) / 4 := fun a => by
    have h := trace_sum_smul_spinMatrix_pow n (Pi.single a 1) 2
    rw [Fintype.sum_eq_single a fun e he => by rw [Pi.single_eq_of_ne he, zero_smul],
      Pi.single_eq_same, one_smul, Fintype.sum_eq_single a fun e he => by
        rw [Pi.single_eq_of_ne he]; ring, Pi.single_eq_same, sum_weight_sq, sq] at h
    rw [h, div_pow, Complex.I_sq]
    norm_num
    ring
  have e := congrArg Matrix.trace hr
  rw [Matrix.trace_sum, sum_congr rfl fun a _ => ht a, sum_const, card_univ, Fintype.card_fin,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul] at e
  rw [hr]
  congr 1
  refine mul_right_cancel₀ (Nat.cast_ne_zero.2 hn.ne') (e.symm.trans ?_)
  push_cast
  ring

end SlTwoTrace

end
