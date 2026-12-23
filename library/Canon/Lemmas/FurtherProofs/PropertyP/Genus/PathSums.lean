/-
Products of matrices as sums over chains.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Sums over chains

The entries of a product of matrices are sums over chains of indices.  If the entries of the
matrices are numbers of letters which lead from one index to another, then those of the product are
numbers of words.

## Main definition

* `FurtherProofs.PropertyP.letterMatrix`: the numbers of letters from one index to another.

## Main results

* `FurtherProofs.PropertyP.list_prod_apply_eq_sum`: the entries of a product.
* `FurtherProofs.PropertyP.sum_words_eq_prod`: words in several necks.
-/

open Finset Function

namespace FurtherProofs.PropertyP

variable {K R : Type*} [DecidableEq K] [CommSemiring R]

/-- The number of letters which lead from `p` to `q`.  The letter `z` leads from `point z 1` to
`point z (-1)` and is counted with the number `ε z`. -/
def letterMatrix {Z : Type*} [Fintype Z] (point : Z → ℤˣ → K) (ε : Z → R) : Matrix K K R :=
  .of fun p q => ∑ z with point z 1 = p ∧ point z (-1) = q, ε z

variable [Fintype K]

/-- **The entries of a product of matrices** are sums over chains of indices. -/
theorem list_prod_apply_eq_sum {m : ℕ} (M : Fin m → Matrix K K R) (p q : K) :
    (List.ofFn M).prod p q = ∑ w : Fin (m + 1) → K,
      if w 0 = p ∧ w (Fin.last m) = q then ∏ i, M i (w i.castSucc) (w i.succ) else 0 := by
  induction m generalizing p with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) K).symm.sum_comp]
    simp [Matrix.one_apply, Fin.last, ite_and]
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply,
      ← (Fin.consEquiv fun _ : Fin (m + 2) => K).sum_comp, Fintype.sum_prod_type]
    have h1 : ∀ x (w : Fin (m + 1) → K), (∏ i, M i
        ((Fin.cons x w : Fin (m + 2) → K) i.castSucc) ((Fin.cons x w : Fin (m + 2) → K) i.succ)) =
          M 0 x (w 0) * ∏ i : Fin m, M i.succ (w i.castSucc) (w i.succ) := fun x w => by
      rw [Fin.prod_univ_succ]
      simp
    have h2 : ∀ x (w : Fin (m + 1) → K), (Fin.cons x w : Fin (m + 2) → K) (Fin.last (m + 1)) =
        w (Fin.last m) := fun x w => by
      rw [← Fin.succ_last, Fin.cons_succ]
    simp only [ih, Fin.consEquiv_apply, Fin.cons_zero, h1, h2, mul_sum]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single (w 0), Finset.sum_eq_single p]
    · simp
    all_goals simp +contextual [eq_comm]

/-- **Words in several necks** `a`, which lead from `p a` to `q a`, are counted by products of
matrices.  The word in the neck `a` has `m a` letters. -/
theorem sum_words_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    {Z : (Σ a, Fin (m a)) → Type*} [∀ i, Fintype (Z i)] (point : ∀ i, Z i → ℤˣ → K)
    (ε : ∀ i, Z i → R) (p q : ι → K) :
    (∑ z : ∀ i, Z i, ∑ w : (Σ a, Fin (m a + 1)) → K,
      if (∀ a, w ⟨a, 0⟩ = p a ∧ w ⟨a, Fin.last _⟩ = q a) ∧
        ∀ i, point i (z i) 1 = w ⟨i.1, i.2.castSucc⟩ ∧ point i (z i) (-1) = w ⟨i.1, i.2.succ⟩
      then ∏ i, ε i (z i) else 0) =
    ∏ a, (List.ofFn fun i => letterMatrix (point ⟨a, i⟩) (ε ⟨a, i⟩)).prod (p a) (q a) := by
  have h1 : ∀ w : (Σ a, Fin (m a + 1)) → K, (∑ z : ∀ i, Z i, if
      ∀ i, point i (z i) 1 = w ⟨i.1, i.2.castSucc⟩ ∧ point i (z i) (-1) = w ⟨i.1, i.2.succ⟩
      then ∏ i, ε i (z i) else 0) = ∏ i : Σ a, Fin (m a), letterMatrix (point i) (ε i)
        (w ⟨i.1, i.2.castSucc⟩) (w ⟨i.1, i.2.succ⟩) := fun w => by
    simp only [letterMatrix, Matrix.of_apply, sum_filter, prod_univ_sum, Fintype.piFinset_univ,
      prod_ite_zero, mem_univ, true_imp_iff]
  rw [sum_comm]
  simp only [list_prod_apply_eq_sum, prod_univ_sum, Fintype.piFinset_univ, prod_ite_zero, mem_univ,
    true_imp_iff]
  rw [← (Equiv.piCurry fun (a : ι) (_ : Fin (m a + 1)) => K).sum_comp]
  refine sum_congr rfl fun w _ => ?_
  split_ifs with h2
  · have h3 : ∀ a, w ⟨a, 0⟩ = p a ∧ w ⟨a, Fin.last _⟩ = q a := h2
    simp only [and_iff_right h3]
    rw [h1, Fintype.prod_sigma]
    rfl
  · exact sum_eq_zero fun z _ => if_neg fun h => h2 h.1

end FurtherProofs.PropertyP
