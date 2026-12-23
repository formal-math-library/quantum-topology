import Canon.Lemmas.Links.Proofs.QuantumGroup.PBWMonomial
import Canon.Lemmas.QuantumGroup.SmallFrobenius.SmallPart

/-!
# The PBW monomials of the integral form

The monomial `QuantumGroup.RestrictedUq.pbwElt` in the integral form of Lusztig's algebra `f` is the
official PBW monomial of the opposite word.

## Main results

* `Published.Links.IntegralPBWMonomial.coe_pbwElt`: the two monomials are equal.
-/

namespace Published.Links.IntegralPBWMonomial

open _root_.QuantumGroup PBWMonomial

/-- The monomial `QuantumGroup.RestrictedUq.pbwElt` of a longest word is, as an element of `f`, the
monomial `Published.QuantumGroup.pbwMonomial` of the opposite word with the opposite exponents. -/
theorem coe_pbwElt {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w) (c : Fin w.length → ℕ) :
    (RestrictedUq.pbwElt hC hw c : LusztigAlgebraB C) =
      Published.QuantumGroup.pbwMonomial hC (isLongestWord_oppositeWord hw).1
        (oppositeExponents hw c) :=
  PBWMonomial.pbwMonomial hw hC c

end Published.Links.IntegralPBWMonomial
