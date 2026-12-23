import Canon.Lemmas.Links.QuantumGroup.PBWMonomial
import Canon.Lemmas.QuantumGroup.IdempotentedDividedPowers
import Canon.Lemmas.QuantumGroup.SmallFrobenius.PBWVector

/-!
# The inverse norms of the PBW monomials

`QuantumGroup.LusztigAlgebraB.pbwInvNorm` is a product over the letters of a word.  For every word
it is made of the values of Lusztig's bilinear form at the divided powers of the generators, and for
a reduced word in finite type it is the inverse of the value of the form at the PBW monomial and
itself.

## Main results

* `Published.Links.PBWNorm.pbwInvNorm_eq_prod`: all words, by divided powers.
* `Published.Links.PBWNorm.pbwInvNorm_eq`: reduced words, by PBW monomials.
-/

namespace Published.Links.PBWNorm

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {w : List I}

/-- **The product by divided powers.** For every word `w = (i_1, …, i_N)` and all exponents, the
product `QuantumGroup.LusztigAlgebraB.pbwInvNorm` is the inverse of the product of the values of
Lusztig's form at the divided powers `θ_(i_r)^(c_r)` and themselves. -/
theorem pbwInvNorm_eq_prod (c : Fin w.length → ℕ) :
    LusztigAlgebraB.pbwInvNorm C w c = (∏ r, LusztigAlgebraB.form C
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d (w.get r))
        (LusztigAlgebraB.theta C (w.get r)) (c r))
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d (w.get r))
        (LusztigAlgebraB.theta C (w.get r)) (c r)))⁻¹ := by
  have h (i : I) (n : ℕ) : Udot.TensorRep.divNorm C i n =
      ∏ s ∈ Finset.range n, (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * (s + 1)))⁻¹ := by
    induction n with
    | zero => rw [Udot.TensorRep.divNorm_zero, Finset.prod_range_zero]
    | succ n ih => rw [Udot.TensorRep.divNorm_succ, ih, Finset.prod_range_succ, mul_comm]
  refine Eq.trans ?_ (congrArg (·⁻¹) (Finset.prod_congr rfl fun r _ => (h (w.get r) (c r)).symm))
  simp only [LusztigAlgebraB.pbwInvNorm, Finset.prod_inv_distrib, inv_inv]

/-- **The inverse norm of a PBW monomial.** For a reduced word in finite type and all exponents, the
product `QuantumGroup.LusztigAlgebraB.pbwInvNorm` is the inverse of the value of Lusztig's form at
the PBW monomial and itself. -/
theorem pbwInvNorm_eq [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) (hw : C.IsReducedWord w)
    (c : Fin w.length → ℕ) : LusztigAlgebraB.pbwInvNorm C w c =
      (LusztigAlgebraB.form C (Published.QuantumGroup.pbwMonomial hC hw c)
        (Published.QuantumGroup.pbwMonomial hC hw c))⁻¹ := by
  rw [Published.QuantumGroup.form_pbwMonomial, if_pos rfl]
  simp only [LusztigAlgebraB.pbwInvNorm, Finset.prod_inv_distrib, inv_inv]

end Published.Links.PBWNorm
