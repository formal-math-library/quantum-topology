import Canon.Lemmas.Links2.Proofs.QuantumAffine.MonomialOrder
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Monomials
import Canon.Published2.QCharacter.HighestMonomial

/-!
# The highest monomial of a q-character

In the proofs `QuantumGroup.QuantumAffine.HasTopMonomial` says that a Laurent polynomial in the
variables `Y_{i,a}` is a monomial plus products of that monomial with factors `A_{i,a}⁻¹`. That
monomial is the official highest one.

## Main results

* `Published2.Links.QCharacter.hasTopMonomial_iff`: the top monomial is the highest monomial.
-/

open QuantumGroup QuantumGroup.QuantumAffine

namespace Published2.Links.QCharacter

/-- **The top monomial of the proofs is the official highest monomial**, for all Laurent polynomials
`χ` in the variables `Y_{i,a}` and all monomials `m`. -/
theorem hasTopMonomial_iff {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
    {χ : QCharacterRing I} {m : I × ℂˣ →₀ ℤ} :
    HasTopMonomial C q χ m ↔ Published2.QCharacter.IsHighestMonomial C q χ m := by
  refine and_congr_right fun _ => forall₂_congr fun n _ => ?_
  rw [← MonomialOrder.sub_mem_lowerCone_iff]
  exact ⟨fun ⟨y, hy, e⟩ => e ▸ (add_sub_cancel_left m y).symm ▸ hy, fun h =>
    ⟨n - m, h, (add_sub_cancel m n).symm⟩⟩

end Published2.Links.QCharacter
