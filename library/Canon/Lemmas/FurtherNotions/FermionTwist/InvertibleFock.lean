import Canon.Lemmas.FurtherNotions.FermionTwist.Fibre.Endomorphisms
import Canon.Lemmas.FurtherNotions.FermionTwist.FockTwist
import Canon.Lemmas.FurtherNotions.FermionTwist.Inverse.Invertible

/-!
# The twist of Fock spaces is invertible

## Main results

* `FurtherNotions.isInvertible_fockTwist`: the algebras of the ends of a bordism generate the
  endomorphisms of its Fock space, without relations.
-/

noncomputable section

namespace FurtherNotions

open Supermanifold LineBordism

/-- The algebras of the ends of a bordism generate the endomorphisms of its Fock space, without
relations. -/
theorem isInvertible_fockTwist : fockTwist.IsInvertible := fun B s =>
  (isGlued (isGluing_reflRight B) s).isTensorProduct (isGlued (isGluing_reflLeft B) s) rfl rfl
    (LinearMap.ext (pullSpinors_id (isGluing_reflRight B).1.1 s))
    (LinearMap.ext (pullSpinors_id (isGluing_reflLeft B).1.2 s))

end FurtherNotions

end
