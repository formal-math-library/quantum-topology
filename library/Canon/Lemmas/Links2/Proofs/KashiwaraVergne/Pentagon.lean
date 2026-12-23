import Canon.KashiwaraVergne.Associator
import Canon.KashiwaraVergne.Solution
import Canon.Lemmas.KashiwaraVergne.AssociatorTder
import Canon.Lemmas.Links2.Proofs.KashiwaraVergne.Derivation
import Canon.Other.Proofs.FiniteType.KashiwaraVergne

/-!
# Associators and solutions of the Kashiwara–Vergne problem

The proofs evaluate a series `Φ` in two variables at the derivations `t^{1,2}` and `t^{2,3}` in
three variables, and say that an operator `Φ` is induced by a tangential automorphism `F = exp u`
when `F^{1,2} F^{12,3} Φ = F^{2,3} F^{1,23}`.  Both agree with the official notions: the first with
`KV.assocAut` for the strands `1, 2, 3`, the second with the equality of `Φ` and
`KV.pentagonSolution u`.

## Main results

* `Published2.Links.KashiwaraVergne.conj_exchangeEval`: the values `Φ(t^{1,2}, t^{2,3})`.
* `Published2.Links.KashiwaraVergne.isInducedBy_iff`: the operators in three variables.
-/

noncomputable section

namespace Published2.Links.KashiwaraVergne

variable {K : Type*} [Field K]

/-- The derivation `t = (y, x)` is the official `t^{1,2}` in two variables. -/
theorem tderEquiv_exchange :
    (tderEquiv (Canon.TangentialDerivation.exchange : Canon.TangentialDerivation K 2) :
      Fin 2 → KV.Ass K (Fin 2)) = KV.infBraid K 2 0 1 := by
  funext k
  fin_cases k
  · exact seriesEquiv_var 1
  · exact seriesEquiv_var 0

/-- **The evaluations at the infinitesimal braids agree.**  For every series `Φ` in two variables
the operator `Φ(t^{1,2}, t^{2,3})` of the proofs is the official one for the strands `1, 2, 3` of
three. -/
theorem conj_exchangeEval (Φ : Canon.FreeSeries K (Fin 2)) :
    (seriesEquiv K (Fin 3)).toLinearEquiv.conj (Canon.exchangeEval Φ) =
      KV.assocAut (seriesEquiv K (Fin 2) Φ) (0 : Fin 3) 1 2 := by
  rw [Canon.exchangeEval, conj_evalOperators, KV.assocAut]
  · refine congrArg _ (funext fun y => ?_)
    fin_cases y
    · refine (conj_toEnd _).trans (congrArg KV.tupleDer ?_)
      rw [tderEquiv_pullback, tderEquiv_exchange, KV.ins_infBraid]
      funext p
      fin_cases p <;> simp [KV.strandSum, KV.infBraid, Finset.sum_filter, Fin.sum_univ_three]
    · refine (conj_toEnd _).trans (congrArg KV.tupleDer ?_)
      rw [tderEquiv_pullback, tderEquiv_exchange, KV.ins_infBraid]
      funext p
      fin_cases p <;> simp [KV.strandSum, KV.infBraid, Finset.sum_filter, Fin.sum_univ_three]
  · intro y
    fin_cases y
    · exact Canon.TangentialDerivation.raisesDegree_toEnd _
    · exact Canon.TangentialDerivation.raisesDegree_toEnd _

/-- **The automorphisms in three variables agree.**  An operator on series in three variables is
induced by the tangential automorphism `exp u`, in the sense of the proofs, exactly when it is the
official combination `(F^{12,3})⁻¹ (F^{1,2})⁻¹ F^{2,3} F^{1,23}` of `F = exp u`. -/
theorem isInducedBy_iff [CharZero K] (u : Canon.TangentialDerivation K 2)
    (Φ : Module.End K (Canon.FreeSeries K (Fin 3))) :
    Canon.IsInducedBy u Φ ↔ (seriesEquiv K (Fin 3)).toLinearEquiv.conj Φ =
      KV.pentagonSolution (tderEquiv u : Fin 2 → KV.Ass K (Fin 2)) := by
  have h : ∀ f : Fin 3 → Option (Fin 2),
      (seriesEquiv K (Fin 3)).toLinearEquiv.conj (u.pullback f).exp.toLinearMap =
        KV.tanExp (KV.ins f (tderEquiv u : Fin 2 → KV.Ass K (Fin 2))) := fun f => by
    rw [conj_exp, tderEquiv_pullback]
  rw [Canon.IsInducedBy, ← (seriesEquiv K (Fin 3)).toLinearEquiv.conj.injective.eq_iff,
    LinearEquiv.conj_comp, LinearEquiv.conj_comp, LinearEquiv.conj_comp, h, h, h, h,
    KV.pentagonSolution]
  simp only [← Module.End.mul_eq_comp]
  constructor
  · intro e
    rw [mul_assoc, ← e, mul_assoc, ← mul_assoc (KV.tanExp (-KV.ins ![some 0, some 1, none] _)),
      KV.tanExp_neg_mul_tanExp, one_mul, ← mul_assoc, KV.tanExp_neg_mul_tanExp, one_mul]
  · intro e
    rw [e, mul_assoc, mul_assoc, ← mul_assoc (KV.tanExp (KV.ins ![some 0, some 0, some 1] _)),
      KV.tanExp_mul_tanExp_neg, one_mul, ← mul_assoc, KV.tanExp_mul_tanExp_neg, one_mul]

end Published2.Links.KashiwaraVergne
