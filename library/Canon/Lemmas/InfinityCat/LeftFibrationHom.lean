import Canon.Lemmas.InfinityCat.LeftAnodyne

/-!
# Internal homs into left fibrations

Maps from a simplicial set into a left fibration form a left fibration.

## Main results

* `SSet.leftFibrations_ihom_map`: internal homs into a left fibration.
-/

universe u

open CategoryTheory MonoidalClosed Limits

namespace SSet

/-- Maps from a simplicial set into a left fibration form a left fibration. -/
theorem leftFibrations_ihom_map {E B : SSet.{u}} {p : E ⟶ B} (hp : leftFibrations p)
    (K : SSet.{u}) : leftFibrations ((ihom K).map p) :=
  leftFibrations_pullbackObjObjπ hp
    (Functor.PullbackObjObj.ofIsInitial MonoidalClosed.internalHom (initial.to K) p
      initialIsInitial)

end SSet
