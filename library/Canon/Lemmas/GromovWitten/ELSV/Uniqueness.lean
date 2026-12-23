/-
Linear Hodge integrals are determined by the formula of Ekedahl, Lando, Shapiro and Vainshtein.
-/
import Canon.Lemmas.GromovWitten.ELSV.RecursionNumbers
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Numbers that satisfy the ELSV formula

Both sides of the formula are, up to the same factor, polynomials in the pole orders.  Numbers that
satisfy it for all large pole orders are therefore the numbers of the recursions.

## Main results

* `GromovWitten.eq_hodgeNumber_of_elsv`.
-/

noncomputable section

open Finset TopologicalRecursion.Local Homfly.TorusKnot
open scoped Nat

namespace GromovWitten

/-- Polynomials that agree at all large positive integers have equal coefficients. -/
theorem eq_of_forall_sum_prod_pow_eq {n : ℕ} (N : ℕ) {B : Finset (Fin n → ℕ)}
    {a b : (Fin n → ℕ) → ℂ}
    (h : ∀ w : Fin n → ℕ+, (∀ i, N ≤ (w i : ℕ)) →
      ∑ K ∈ B, (∏ i, ((w i : ℕ) : ℂ) ^ K i) * a K = ∑ K ∈ B, (∏ i, ((w i : ℕ) : ℂ) ^ K i) * b K)
    {K : Fin n → ℕ} (hK : K ∈ B) : a K = b K := by
  set P : ((Fin n → ℕ) → ℂ) → MvPolynomial (Fin n) ℂ := fun c =>
    ∑ K ∈ B, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm K) (c K)
  have hc : ∀ c, (P c).coeff (Finsupp.equivFunOnFinite.symm K) = c K := fun c => by
    rw [MvPolynomial.coeff_sum, sum_eq_single K]
    · simp
    · intro L _ hL
      rw [MvPolynomial.coeff_monomial,
        if_neg fun e => hL (Finsupp.equivFunOnFinite.symm.injective e)]
    · exact fun h => absurd hK h
  have hev : ∀ c (x : Fin n → ℂ), MvPolynomial.eval x (P c) = ∑ K ∈ B, (∏ i, x i ^ K i) * c K :=
    fun c x => by
      rw [map_sum]
      refine sum_congr rfl fun L _ => ?_
      rw [MvPolynomial.eval_monomial, mul_comm, Finsupp.prod_fintype _ _ fun i => pow_zero _]
      rfl
  have hs : (((↑) : ℕ → ℂ) '' Set.Ioi N).Infinite :=
    (Set.Ioi_infinite N).image Nat.cast_injective.injOn
  have hP : P a = P b := by
    refine MvPolynomial.funext_set _ (fun _ => hs) fun x hx => ?_
    choose v hv hvx using fun i => hx i (Set.mem_univ i)
    obtain rfl : (fun i => (v i : ℂ)) = x := funext hvx
    rw [hev, hev]
    exact h (fun i => ⟨v i, (Nat.zero_le N).trans_lt (hv i)⟩) fun i => (hv i).le
  rw [← hc a, hP, hc b]

/-- **Numbers that satisfy the formula** of Ekedahl, Lando, Shapiro and Vainshtein for all large
pole orders are the linear Hodge integrals of the recursions. -/
theorem eq_hodgeNumber_of_elsv {g n : ℕ} (h : 2 ≤ 2 * g + n) (N : ℕ) {A : (Fin (n + 1) → ℕ) → ℂ}
    (hA : ∀ w : Fin (n + 1) → ℕ+, (∀ i, N ≤ (w i : ℕ)) →
      (cumulant factorizationSeries (w 0) (List.ofFn (Fin.tail w))).coeff
          (2 * (g : ℤ) - 1 + n + (∑ i, (w i : ℕ) : ℕ)) =
        (∏ i, ((w i : ℕ) : ℂ) ^ (w i : ℕ) / (((w i : ℕ) - 1)! : ℂ)) *
          ∑ K ∈ Fintype.piFinset fun _ : Fin (n + 1) => range (3 * g + (n + 1)),
            (∏ i, ((w i : ℕ) : ℂ) ^ K i) * A K)
    {K : Fin (n + 1) → ℕ} (hK : ∀ i, K i < 3 * g + (n + 1)) :
    A K = hodgeNumber g (labels K univ) (dualHodgePolynomial g (1 : ℂ)) := by
  refine eq_of_forall_sum_prod_pow_eq (a := A) (b := fun K => hodgeNumber g (labels K univ)
    (dualHodgePolynomial g (1 : ℂ))) N (fun w hw => ?_)
    (Fintype.mem_piFinset.2 fun i => mem_range.2 (hK i))
  refine mul_left_cancel₀ (prod_ne_zero_iff.2 fun i _ => ?_)
    ((hA w hw).symm.trans (coeff_cumulant_factorizationSeries h w))
  exact div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (w i).pos.ne'))
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))

end GromovWitten
