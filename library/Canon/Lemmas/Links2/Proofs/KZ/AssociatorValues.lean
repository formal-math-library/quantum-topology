/-
The coefficients of the Knizhnik–Zamolodchikov associator from its values at nilpotent elements.
-/
import Canon.Bridge.Proofs.KZ.Phi

/-!
# The associator at nilpotent elements

A family of complex numbers indexed by the words in two letters gives the values of the associator
at all pairs of nilpotent elements of complex Banach algebras exactly if it is the family of
coefficients of the official series `KZ.phi`.

## Main results

* `Published2.Links.KZAssociator.evaluatesPhi_iff`: the coefficients of `KZ.phi` are the only ones
  that give all values.
* `Published2.Links.KZAssociator.phiCoeff_eq`: the coefficients read off from operators on functions
  of short words are those of `KZ.phi`.
-/

namespace Published2.Links.KZAssociator

open Canon.FiniteType.KZ (EvaluatesPhi phiCoeff letterOperator wordValue isWordCoeff_wordValue
  isNilpotentSpace_lengthRaising letterOperator_mem)

attribute [local instance] Bridge.KZ.shortWordFintype

/-- The coefficient of a word read off from operators on functions of short words is that of the
official associator. -/
theorem phiCoeff_eq (w : List (Fin 2)) :
    phiCoeff w = KZ.wordCoeff (FreeMonoid.ofList w) KZ.phi := by
  rw [Bridge.KZ.wordCoeff_phi, Canon.FiniteType.KZ.phiCoeff_eq_coeff, FreeMonoid.toList_ofList]

/-- **Values of the associator.**  Numbers indexed by the words in two letters give the values of
the associator at all pairs of nilpotent elements exactly if they are the coefficients of the
official series. -/
theorem evaluatesPhi_iff (c : List (Fin 2) → ℂ) :
    EvaluatesPhi c ↔ ∀ w, c w = KZ.wordCoeff (FreeMonoid.ofList w) KZ.phi := by
  refine ⟨fun hc w => ?_, fun hc => ?_⟩
  · have hw : w.length < w.length + 1 := Nat.lt_succ_self _
    have e := Canon.FiniteType.KZ.sum_shortWord (w.length + 1) fun v => c v •
      (v.map ![letterOperator (w.length + 1) 0, letterOperator (w.length + 1) 1]).prod
    simp only [List.map_ofFn, Function.comp_def] at e
    rw [← phiCoeff_eq, phiCoeff, hc (isNilpotentSpace_lengthRaising (w.length + 1))
      (letterOperator_mem _ 0) (letterOperator_mem _ 1), ← e, map_sum]
    simp only [map_smul, (isWordCoeff_wordValue _).apply_prod _ hw]
    rw [Fintype.sum_eq_single ⟨w, hw⟩ fun v hv => by
      rw [if_neg fun h => hv (Subtype.ext h.symm), smul_zero]]
    simp
  · rw [show c = phiCoeff from funext fun w => (hc w).trans (phiCoeff_eq w).symm]
    exact Canon.FiniteType.KZ.evaluatesPhi_phiCoeff

end Published2.Links.KZAssociator
