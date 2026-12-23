import Canon.CobordismGeneral.Values.Proofs.Exchange.Chain
import Canon.Lemmas.Links3.HigherCat.TripleSpace

/-!
# Trisimplicial Segal spaces in the proofs on values of cobordisms

The condition `CobordismGeneral.Exchange.IsTripleSegal` of
`Canon.CobordismGeneral.Values.Proofs.Exchange.Chain` is the 3-uple Segal condition.

## Main results

* `Published3.Links.TripleSegalValues.isTripleSegal_iff`
-/

universe u

open CategoryTheory HigherCat Published3.TripleSpace

namespace Published3.Links.TripleSegalValues

/-- **Trisimplicial Segal spaces.** A trisimplicial space is Segal in its three directions exactly
when it is a 3-uple Segal space, as a functor of three indices. -/
theorem isTripleSegal_iff (W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{u}))) :
    CobordismGeneral.Exchange.IsTripleSegal W ↔ IsNUpleSegal (tripleSpace W) :=
  (⟨fun h => ⟨h.row, h.column, h.depth⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩ : _ ↔ _).trans
    (isNUpleSegal_tripleSpace_iff W).symm

end Published3.Links.TripleSegalValues
