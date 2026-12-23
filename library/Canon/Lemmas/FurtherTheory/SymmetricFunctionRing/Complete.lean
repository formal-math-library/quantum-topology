/-
The complete homogeneous symmetric polynomials by their coefficients.
-/
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Complete homogeneous symmetric polynomials

## Main results

* `FurtherTheory.SymmetricLimit.coeff_hsymm`: the coefficients of `h_n` are `1` in degree `n` and
  `0` elsewhere.
* `FurtherTheory.SymmetricLimit.killCompl_hsymm`: setting variables to zero takes `h_n` to `h_n`.
-/

namespace FurtherTheory.SymmetricLimit

open MvPolynomial

variable {σ τ R : Type*} [CommSemiring R] [DecidableEq σ] [DecidableEq τ]

/-- The product of the variables of a multiset is its monomial. -/
theorem prod_map_X_eq_monomial (s : Multiset σ) :
    (s.map (X : σ → MvPolynomial σ R)).prod = monomial (Multiset.toFinsupp s) 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, X, monomial_mul, one_mul,
      ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton]

variable [Fintype σ] [Fintype τ]

/-- **The complete polynomial `h_n` is the sum of all monomials of degree `n`.** -/
theorem coeff_hsymm (n : ℕ) (m : σ →₀ ℕ) :
    coeff m (hsymm σ R n) = if m.degree = n then 1 else 0 := by
  have hcard : ∀ s : Multiset σ, (Multiset.toFinsupp s).degree = s.card := fun s => by
    conv_rhs => rw [← Multiset.toFinsupp_toMultiset s, Finsupp.card_toMultiset]
    rfl
  rw [hsymm, coeff_sum]
  simp only [prod_map_X_eq_monomial, coeff_monomial]
  split_ifs with h
  · have hc : (Finsupp.toMultiset m).card = n := by
      rw [← h, ← hcard, Finsupp.toMultiset_toFinsupp]
    refine (Finset.sum_eq_single (⟨Finsupp.toMultiset m, hc⟩ : Sym σ n) (fun s _ hs => if_neg ?_)
      fun hs => (hs (Finset.mem_univ (α := Sym σ n) _)).elim).trans
        (if_pos (Finsupp.toMultiset_toFinsupp m))
    rintro rfl
    exact hs (Subtype.ext (Multiset.toFinsupp_toMultiset _).symm)
  · refine Finset.sum_eq_zero fun s _ => if_neg ?_
    rintro rfl
    exact h ((hcard _).trans s.2)

/-- The complete polynomial `h_n` is homogeneous of degree `n`. -/
theorem isHomogeneous_hsymm (n : ℕ) : (hsymm σ R n).IsHomogeneous n := by
  intro m hm
  rw [coeff_hsymm] at hm
  by_contra h
  refine hm (if_neg ?_)
  rwa [Finsupp.degree_eq_weight_one]

/-- Setting variables to zero takes the complete polynomial `h_n` to `h_n`. -/
theorem killCompl_hsymm {f : σ → τ} (hf : Function.Injective f) (n : ℕ) :
    killCompl hf (hsymm τ R n) = hsymm σ R n := by
  ext m
  rw [coeff_killCompl, coeff_hsymm, coeff_hsymm, Finsupp.degree_mapDomain]

end FurtherTheory.SymmetricLimit
