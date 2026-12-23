import Canon.Lemmas.FurtherNotions.FermionTwist.FermionicPowers
import Canon.Lemmas.FurtherNotions.FermionTwist.FockFermion
import Canon.Lemmas.FurtherNotions.FermionTwist.InvertibleFock

/-!
# The powers of the fermionic twist exist

## Main results

* `FurtherNotions.nonempty_fermionicPowers`: there are the powers of the fermionic twist.
-/

namespace FurtherNotions

/-- There are the powers of the fermionic twist. -/
theorem nonempty_fermionicPowers : Nonempty Supermanifold.FermionicPowers.{0} :=
  ⟨FlatTwist.fermionicPowers isInvertible_fockTwist fockFermion⟩

end FurtherNotions
