import Canon.Lemmas.Links.Proofs.DrinfeldDouble.RightHalfBraiding
import Canon.Published.DrinfeldDouble.Center

/-!
# The functor from representations of the double to the centre, in two versions

The functor from the finite-dimensional representations of the Drinfeld double of `H` to the centre
by right half-braidings of the category of those of `H` is in the library as
`Hopf.DoubleCenter.toRightCenter` and as `Published.DrinfeldDouble.toCenter`.

## Main result

* `Published.Links.ToRightCentre.toRightCenter_eq_toCenter`: the two functors are equal.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalOpposite
open Hopf (FDRep)

namespace Published.Links.ToRightCentre

/-- **The functors to the centre agree.** For a finite-dimensional Hopf algebra `H` the functors
`Hopf.DoubleCenter.toRightCenter` and `Published.DrinfeldDouble.toCenter` are equal, on objects and
on morphisms. The first one is also defined for a field and an algebra in different universes, the
second one for one universe only. -/
theorem toRightCenter_eq_toCenter {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] :
    Hopf.DoubleCenter.toRightCenter k H = Published.DrinfeldDouble.toCenter := by
  have lift_congr (β β' : ∀ M, HalfBraiding ((DrinfeldDouble.restriction k H ⋙ mopFunctor _).obj M))
      (h : β = β') (hβ hβ') : liftToRightCenter (DrinfeldDouble.restriction k H) β hβ =
        liftToRightCenter (DrinfeldDouble.restriction k H) β' hβ' := by
    subst h
    rfl
  have h : Hopf.DoubleCenter.rightHalfBraiding (k := k) (H := H) = DrinfeldDouble.halfBraiding :=
    funext RightHalfBraiding.rightHalfBraiding_eq
  exact lift_congr _ _ h (fun f X => Hopf.DoubleCenter.restrictMap_rightHalfBraiding f X) _

end Published.Links.ToRightCentre
