/-
Pullback of classes along a map of Hopf algebras.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.FiniteOver
import Canon.Lemmas.RingTheory.CentralQuotientExt.Reduce

/-!
# Pullback of classes along a map of Hopf algebras

A map of Hopf algebras `π : H → Q` restricts `Q`-modules to `H`-modules and carries the trivial
module to the trivial module, so it pulls the cohomology of `Q` back to that of `H`.

* `GarsideBaxter.FiniteGeneration.comapTrivialIso`: the trivial module restricts to the trivial
  one.
* `GarsideBaxter.FiniteGeneration.comapHom`: the map of cohomology algebras.
* `GarsideBaxter.FiniteGeneration.EvenClass.comap`: the pullback of a class of even degree.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits
open scoped ModuleCat

namespace GarsideBaxter.FiniteGeneration

variable {k H Q : Type u} [Field k] [Ring H] [HopfAlgebra k H] [Ring Q] [HopfAlgebra k Q]

/-- A map of bialgebras as a map of rings. -/
abbrev ringHomOf (π : H →ₐc[k] Q) : H →+* Q :=
  (π : H →ₐ[k] Q).toRingHom

/-- The restriction is linear over the field. -/
instance (π : H →ₐc[k] Q) :
    (ModuleCat.restrictScalars.{u} (ringHomOf π)).Linear k :=
  inferInstanceAs ((ModuleCat.restrictScalars.{u} (π : H →ₐ[k] Q).toRingHom).Linear k)

/-- The trivial module restricts to the trivial module. -/
def comapTrivialIso (π : H →ₐc[k] Q) :
    (ModuleCat.restrictScalars (ringHomOf π)).obj (Bialgebra.trivialModule k Q) ≅
      Bialgebra.trivialModule k H :=
  let e : (ModuleCat.restrictScalars (ringHomOf π)).obj (Bialgebra.trivialModule k Q) ≃ₗ[H]
      Bialgebra.trivialModule k H :=
    { toFun := fun c => (show k from c)
      invFun := fun c => (show k from c)
      map_add' := fun _ _ => rfl
      map_smul' := fun h c => congrArg (fun t : k => t * (show k from c))
        (CoalgHomClass.counit_comp_apply π h) }
  e.toModuleIso

/-- The pullback of a class along a map of bialgebras. -/
def EvenClass.comap (π : H →ₐc[k] Q) (c : EvenClass k Q) : EvenClass k H where
  degree := c.degree
  even := c.even
  cls := ExtAlgebra.mapToComponent k (ModuleCat.restrictScalars (ringHomOf π))
    (comapTrivialIso π) c.degree c.cls

/-- The map of cohomology algebras. -/
def comapHom (π : H →ₐc[k] Q) :
    Bialgebra.CohomologyAlgebra k Q →ₐ[k] Bialgebra.CohomologyAlgebra k H :=
  ExtAlgebra.mapTo k (ModuleCat.restrictScalars (ringHomOf π)) (comapTrivialIso π)

/-- The element of a pulled back class. -/
theorem EvenClass.element_comap (π : H →ₐc[k] Q) (c : EvenClass k Q) :
    (c.comap π).element = comapHom π c.element :=
  (ExtAlgebra.mapTo_of k _ _ c.degree c.cls).symm

end GarsideBaxter.FiniteGeneration

end
