/-
Reversal of words fixes the path elements.
-/
import Canon.Lemmas.Hecke.Seminormal.PathEigen
import Canon.Lemmas.Hecke.Seminormal.PathElement
import Canon.Lemmas.Hecke.Seminormal.RevTrace

/-!
# Reversal and path elements

The last Jucys–Murphy element commutes with the algebra on one strand less and is a palindrome,
so the reversal of words fixes the path element of every standard tableau, at every unit.

* `HeckeAlgebraB.ContentRep.commute_incl_jm`: the commutation.
* `HeckeAlgebraB.ContentRep.rev_stdElt`: reversal fixes the path elements.
-/

open Polynomial

namespace HeckeAlgebraB

namespace ContentRep

variable {R : Type*} [CommRing R] (t : Rˣ)

/-- The last Jucys–Murphy element commutes with the algebra on one strand less. -/
theorem commute_incl_jm {m : ℕ} (x : HeckeAlgebraB R ((t : R) - 1) t m) :
    Commute (incl ((t : R) - 1) (t : R) (Nat.le_succ m) x) (jm t (m + 1) m) := by
  induction x using induction_on with
  | scalar r =>
    rw [AlgHom.commutes]
    exact Algebra.commutes r _
  | gen i =>
    rw [incl_T]
    exact commute_T_jm_of_ge t _ (by
      have := i.2
      show (i : ℕ) + 2 ≤ m
      omega)
  | add x y hx hy => rw [map_add]; exact hx.add_left hy
  | mul x y hx hy => rw [map_mul]; exact hx.mul_left hy

/-- Reversal fixes a power of a Jucys–Murphy element. -/
theorem rev_jm_pow (m j k : ℕ) :
    rev ((t : R) - 1) (t : R) (jm t m j ^ k) = jm t m j ^ k := by
  induction k with
  | zero => rw [pow_zero, rev_one]
  | succ k ih => rw [pow_succ, rev_mul, ih, rev_jm, ← pow_succ', pow_succ]

/-- Reversal fixes a polynomial in a Jucys–Murphy element. -/
theorem rev_aeval_jm (m j : ℕ) (p : R[X]) :
    rev ((t : R) - 1) (t : R) (aeval (jm t m j) p) = aeval (jm t m j) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial k a => rw [aeval_monomial, ← Algebra.smul_def, map_smul, rev_jm_pow]

/-- **Reversal fixes the path elements.** -/
theorem rev_stdElt (n : ℕ) :
    ∀ {m : ℕ} (S : YoungDiagram.Std m),
      rev ((t : R) - 1) (t : R) (stdElt t n m S) = stdElt t n m S
  | 0, S => by rw [stdElt_zero, rev_one]
  | m + 1, S => by
    rw [stdElt_succ, rev_mul, rev_incl, rev_stdElt n S.trunc, lagElt, rev_aeval_jm,
      aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by
      rw [smul_mul_assoc, mul_smul_comm, ((commute_incl_jm t _).pow_right k).eq]

end ContentRep

end HeckeAlgebraB
