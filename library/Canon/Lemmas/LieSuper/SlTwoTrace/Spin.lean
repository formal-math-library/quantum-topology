/-
The spin matrices of each dimension.
-/
import Canon.Lemmas.Jacobi.StateSum
import Canon.Lemmas.LieSuper.SlTwoTrace.Power

/-!
# Spin matrices

The spin matrices of dimension `n` are `I / 2` times the images of the Pauli matrices in the
representation of that dimension. Their commutators are given by the alternating tensor.

## Main definitions and results

* `SlTwoTrace.spinMatrix`
* `SlTwoTrace.spinMatrix_commutator`
* `SlTwoTrace.trace_sum_smul_spinMatrix_pow`
-/

noncomputable section

open Finset

namespace SlTwoTrace

/-- The spin matrices of dimension `n`: `I / 2` times the images of the Pauli matrices. -/
def spinMatrix (n : ℕ) : Fin 3 → Matrix (Fin n) (Fin n) ℂ :=
  ![rep n 0 (Complex.I / 2) (Complex.I / 2), rep n 0 (1 / 2) (-(1 / 2)),
    rep n (Complex.I / 2) 0 0]

variable (n : ℕ)

/-- The matrices represent a Lie algebra. -/
theorem rep_commutator (a b c a' b' c' : ℂ) :
    rep n a b c * rep n a' b' c' - rep n a' b' c' * rep n a b c =
      rep n (b * c' - b' * c) (2 * (a * b' - a' * b)) (2 * (a' * c - a * c')) := by
  refine Matrix.ext_iff_mulVec.2 fun v => ?_
  classical
  set p : Polynomial ℂ := ∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)
  have hp : ∀ j, n ≤ j → p.coeff j = 0 := fun j hj => by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    exact sum_eq_zero fun i _ => by rw [if_neg (by have := i.2; omega), mul_zero]
  have hv : v = fun i : Fin n => p.coeff i := funext fun i => by
    simp [p, Polynomial.coeff_X_pow, Fin.val_inj]
  have hdeg : ∀ (A B C : ℂ) (q : Polynomial ℂ), (∀ j, n ≤ j → q.coeff j = 0) →
      ∀ j, n ≤ j → (action n A B C q).coeff j = 0 := fun A B C q hq j hj => by
    rcases j with _ | j
    · simp [action, Polynomial.coeff_derivative, hq 1 (by omega), hq 0 hj]
    · rcases j with _ | j
      · rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [action, Polynomial.coeff_derivative, mul_assoc, hq 0, hq 1, hq 2]
        · obtain rfl : n = 1 := by omega
          simp [action, Polynomial.coeff_derivative, mul_assoc, hq 1, hq 2]
      · simp only [action, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul, Polynomial.coeff_derivative, hq _ hj,
          hq (j + 2 + 1) (by omega)]
        push_cast
        rcases Nat.lt_or_ge (j + 1) n with h | h
        · obtain rfl : n = j + 2 := by omega
          push_cast
          ring
        · rw [hq _ h]
          ring
  have hact : ∀ (A B C : ℂ) (q : Polynomial ℂ), (∀ j, n ≤ j → q.coeff j = 0) →
      (rep n A B C).mulVec (fun i : Fin n => q.coeff i) =
        fun i : Fin n => (action n A B C q).coeff i :=
    fun A B C q hq => funext fun i => rep_mulVec_coeff n A B C hq i
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv, hact a' b' c' p hp,
    hact a b c p hp, hact a b c _ (hdeg a' b' c' p hp), hact a' b' c' _ (hdeg a b c p hp),
    hact _ _ _ p hp]
  funext i
  rw [Pi.sub_apply, ← Polynomial.coeff_sub]
  congr 1
  simp only [action, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, zero_mul,
    zero_add, map_mul, map_sub, map_ofNat, map_one, Polynomial.derivative_ofNat,
    Polynomial.derivative_one]
  ring

/-- **The commutators of the spin matrices.** -/
theorem spinMatrix_commutator (a b : Fin 3) :
    spinMatrix n a * spinMatrix n b - spinMatrix n b * spinMatrix n a =
      ∑ e, Jacobi.epsilon ℂ e b a • spinMatrix n e := by
  have hε : Jacobi.epsilonInt = fun a b c => (![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]],
      ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]], ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]] a b c : ℤ) :=
    by decide
  fin_cases a <;> fin_cases b <;>
    simp [spinMatrix, rep_commutator, Fin.sum_univ_three, Jacobi.epsilon, hε] <;>
    ext i j <;> simp [rep] <;> split_ifs <;> grind [Complex.I_mul_I]

/-- The trace of a power of a combination of the spin matrices. -/
theorem trace_sum_smul_spinMatrix_pow (t : Fin 3 → ℂ) (k : ℕ) :
    Matrix.trace ((∑ a, t a • spinMatrix n a) ^ k) =
      (∑ i : Fin n, (weight n i : ℂ) ^ k) * (Complex.I / 2) ^ k * (∑ a, t a ^ 2) ^ (k / 2) := by
  have h : ∑ a, t a • spinMatrix n a = rep n (Complex.I / 2 * t 2)
      (Complex.I / 2 * t 0 + t 1 / 2) (Complex.I / 2 * t 0 - t 1 / 2) := by
    ext i j
    simp only [spinMatrix, rep, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [h, trace_rep_pow_eq_powerSum, powerSum]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hk
  · rw [← two_mul, Nat.mul_div_cancel_left m two_pos, pow_mul (Complex.I / 2), mul_assoc,
      ← mul_pow, Fin.sum_univ_three]
    congr 2
    linear_combination (-(t 1 ^ 2) / 4) * Complex.I_sq
  · rw [sum_weight_pow_of_odd n hk, zero_mul, zero_mul, zero_mul]

end SlTwoTrace

end
