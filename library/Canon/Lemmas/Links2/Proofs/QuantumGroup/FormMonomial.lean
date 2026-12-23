/-
The monomials of the R-matrix in Lusztig's form are divided PBW monomials.
-/
import Canon.Lemmas.Links2.Proofs.QuantumGroup.RMatrixMonomial
import Canon.Other.Proofs.QuantumGroup.RMatrixAction

/-!
# The monomials of the R-matrix in Lusztig's form

The R-matrix of a proof of this library acts at a value of the parameter by elements
`E_1^(m_1) ⋯ E_t^(m_t)` of Lusztig's form, products of divided powers of the root vectors of a word
in increasing order of the position. They are the official PBW monomials
`QuantumGroup.Uq.posPBWMonomial`, which have the same order, divided by quantum factorials. The
official monomials `QuantumGroup.Uq.posDividedMonomial` have the same factors in decreasing order.

## Main statements

* `Published2.Links.QuantumGroup.coe_formMonomialE_eq`: comparison with the PBW monomials.
* `Published2.Links.QuantumGroup.coe_formMonomialE_eq_of_commute`,
  `Published2.Links.QuantumGroup.coe_formMonomialE_ne`: comparison with the monomials in decreasing
  order.
-/

namespace Published2.Links.QuantumGroup

open _root_.QuantumGroup
open Canon.LusztigSpecialisation (formMonomialE coe_formMonomialE)

/-- The ordered product of the multiples `c i • x i` is the product of the scalars times the ordered
product of the `x i`. -/
private theorem prod_ofFn_smul {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A] :
    ∀ {n : ℕ} (c : Fin n → K) (x : Fin n → A),
      (List.ofFn fun i => c i • x i).prod = (∏ i, c i) • (List.ofFn x).prod
  | 0, c, x => by simp
  | n + 1, c, x => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_smul, List.ofFn_succ, List.prod_cons,
      Fin.prod_univ_succ, smul_mul_smul_comm]

variable {I : Type*} [DecidableEq I] (C : CartanDatum I) (w : List I) (m : Fin w.length → ℕ)

/-- **Monomials of the R-matrix.** For every Cartan datum and every word, the monomial
`E_1^(m_1) ⋯ E_t^(m_t)` of Lusztig's form by which the R-matrix of the proof acts is the official
PBW monomial `E_1^m_1 ⋯ E_t^m_t` divided by the quantum factorials of the exponents. -/
theorem coe_formMonomialE_eq :
    (formMonomialE C.toOther w m : Canon.GenericQuantumGroup C.toOther) =
      Uq.otherEquiv C Canon.qVar
        ((∏ r, (qFactorial (Canon.qVar ^ C.d (w.get r)) (m r))⁻¹) •
          Uq.posPBWMonomial (RatFunc ℚ) Canon.qVar C w m) := by
  rw [← RootVector.toRootDatum_rootLattice, map_smul, ← RootVector.pbwE_eq, coe_formMonomialE,
    Canon.QuantumGroup.rMatrixMonomialE, prod_ofFn_smul]
  simp only [← otherQFactorial_eq]
  rfl

variable {w m} in
/-- The official monomial `E_t^(m_t) ⋯ E_1^(m_1)` has the same factors in the opposite order, so the
two agree when the root vectors with a non-zero exponent commute. -/
theorem coe_formMonomialE_eq_of_commute
    (h : ∀ r s, m r ≠ 0 → m s ≠ 0 → Commute (Uq.posRootVector (RatFunc ℚ) Canon.qVar C w r)
      (Uq.posRootVector (RatFunc ℚ) Canon.qVar C w s)) :
    (formMonomialE C.toOther w m : Canon.GenericQuantumGroup C.toOther) =
      Uq.otherEquiv C Canon.qVar (Uq.posDividedMonomial (RatFunc ℚ) Canon.qVar C w m) := by
  rw [coe_formMonomialE_eq, Uq.posPBWMonomial, ← prod_ofFn_smul, Uq.posDividedMonomial,
    (List.reverse_perm _).prod_eq' (List.pairwise_reverse.2 (List.pairwise_ofFn.2 fun r s _ => ?_))]
  · simp only [dividedPowerB, Ring.inverse_eq_inv']
  · rcases eq_or_ne (m r) 0 with hr | hr
    · simp [hr, dividedPowerB]
    rcases eq_or_ne (m s) 0 with hs | hs
    · simp [hs, dividedPowerB]
    exact (((h s r hs hr).pow_pow _ _).smul_left _).smul_right _

/-- The root vectors `E_1` and `E_2` of the word `s_1 s_2 s_1` in type `A_2` do not commute. -/
private theorem not_commute_posRootVector {k : Type*} [Field k] {q : kˣ} (hq : q ^ 2 ≠ 1) :
    ¬ Commute (Uq.posRootVector k q (CartanDatum.typeA 2) [0, 1, 0] 0)
      (Uq.posRootVector k q (CartanDatum.typeA 2) [0, 1, 0] 2) := by
  obtain ⟨q, rfl⟩ : ∃ q', q = q'⁻¹ := ⟨q⁻¹, (inv_inv q).symm⟩
  intro h
  have h' := h.map (RMatrixMonomial.exchange k (CartanDatum.typeA 2) q)
  rw [RMatrixMonomial.exchange_posRootVector, RMatrixMonomial.exchange_posRootVector] at h'
  refine RMatrixMonomial.rMatrixMonomialF_ne q (by rwa [inv_pow, inv_ne_one] at hq)
    (RMatrixMonomial.rMatrixMonomialF_eq_of_commute _ q _ _ fun r s hr hs => ?_)
  have h02 := MulOpposite.commute_op.1 h'
  fin_cases r <;> fin_cases s <;> first
    | exact Commute.refl _
    | exact h02
    | exact h02.symm
    | exact absurd rfl hr
    | exact absurd rfl hs

/-- In type `A_2`, for the reduced word `s_1 s_2 s_1` of the longest element and the exponents
`1, 0, 1`, the monomial of the proof is `E_1 E_2` and the official one in decreasing order is
`E_2 E_1`; they differ. -/
theorem coe_formMonomialE_ne :
    (formMonomialE (CartanDatum.typeA 2).toOther [0, 1, 0] ![1, 0, 1] :
        Canon.GenericQuantumGroup (CartanDatum.typeA 2).toOther) ≠
      Uq.otherEquiv (CartanDatum.typeA 2) Canon.qVar
        (Uq.posDividedMonomial (RatFunc ℚ) Canon.qVar (CartanDatum.typeA 2) [0, 1, 0]
          ![1, 0, 1]) := by
  intro h
  rw [coe_formMonomialE_eq] at h
  have h' := (Uq.otherEquiv (CartanDatum.typeA 2) Canon.qVar).injective h
  refine not_commute_posRootVector (Canon.NegativeHalf.qVar_pow_ne_one 2 two_pos)
    ((commute_iff_eq _ _).2 ?_)
  simpa [Uq.posPBWMonomial, Uq.posDividedMonomial, dividedPowerB, Fin.prod_univ_succ] using h'

end Published2.Links.QuantumGroup
