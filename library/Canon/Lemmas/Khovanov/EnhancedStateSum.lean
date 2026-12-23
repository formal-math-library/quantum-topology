import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma

/-!
# Sums over labellings of circles

An enhanced state of a link diagram is a state together with a labelling of the circles of its
smoothing by two symbols.  This file evaluates, model-free, the generating function of such
labellings: if the symbol `b` contributes the exponent `ε b`, the sum of `T ^ (∑ k, ε (ℓ k))`
over all labellings `ℓ` of a finite set of `n` circles is `(T ^ ε false + T ^ ε true) ^ n`.

* `EnhancedStateSum.sum_labellings`: the generating function of the labellings of one state.
* `EnhancedStateSum.sum_sigma_labellings`: the resulting formula for a sum over all pairs
  (state, labelling).

The finiteness instances on the types of labellings are arguments, so that the lemmas apply
whatever instance a caller has at hand.
-/

namespace EnhancedStateSum

open LaurentPolynomial

/-- The generating function of the labellings of a finite set `K` by Booleans, the label `b`
contributing the exponent `ε b`, is the `|K|`-th power of `T ^ ε false + T ^ ε true`. -/
theorem sum_labellings (K : Type*) [Fintype K] [inst : Fintype (K → Bool)] (ε : Bool → ℤ) :
    ∑ ℓ : K → Bool, (T (∑ k, ε (ℓ k)) : ℤ[T;T⁻¹]) =
      (T (ε false) + T (ε true)) ^ Fintype.card K := by
  classical
  have h : ∀ ℓ : K → Bool, (T (∑ k, ε (ℓ k)) : ℤ[T;T⁻¹]) = ∏ k, T (ε (ℓ k)) := by
    intro ℓ
    induction (Finset.univ : Finset K) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, T_add, ih]
  simp_rw [h]
  obtain rfl : inst = Pi.instFintype := Subsingleton.elim _ _
  rw [← Fintype.prod_sum (fun (_ : K) (b : Bool) => (T (ε b) : ℤ[T;T⁻¹]))]
  simp [Finset.prod_const, Finset.card_univ, add_comm]

/-- A sum over all pairs (state `s`, labelling of the circles `K s`), in which a pair
contributes `a s • T ^ (b s + ∑ k, ε (ℓ k))`, is the sum over the states of
`a s • (T ^ b s * (T ^ ε false + T ^ ε true) ^ |K s|)`. -/
theorem sum_sigma_labellings {S : Type*} [Fintype S] (K : S → Type*) [∀ s, Fintype (K s)]
    [inst : Fintype (Σ s : S, K s → Bool)] (a : S → ℤ) (b : S → ℤ) (ε : Bool → ℤ) :
    ∑ x : (Σ s : S, K s → Bool), a x.1 • (T (b x.1 + ∑ k, ε (x.2 k)) : ℤ[T;T⁻¹]) =
      ∑ s : S, a s • (T (b s) * (T (ε false) + T (ε true)) ^ Fintype.card (K s)) := by
  classical
  obtain rfl : inst = Sigma.instFintype := Subsingleton.elim _ _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← sum_labellings (K s) ε, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [T_add]

end EnhancedStateSum
