import Canon.CategoryTheory.Monad.CentralHopfMonad.Proofs.Existence
import Canon.Published.HopfMonad.CentralAntipode

/-!
# The right antipode of the central Hopf monad

The central Hopf monad of a rigid category with a centralizer `Z` has a right antipode, made in
`CategoryTheory.Centralizer.Structure.rightAntipode` from the duals of the free central objects and
in `Published.HopfMonad.rightAntipode` from the duals of the universal natural transformation.  Both
are the same family of morphisms, as the central Hopf monad has only one right antipode.

## Main results

* `Published.Links.RightAntipode.rightAntipode_app`: the two right antipodes are equal.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Published.Links.RightAntipode

open HopfMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {Z : Centralizer C}

/-- A right antipode of the central Hopf monad consists of the morphisms
`Published.HopfMonad.rightAntipode`. -/
theorem app_eq (s : Z.Structure) (t : s.toMonad.RightAntipode) :
    t.app = HopfMonad.rightAntipode Z :=
  funext fun X => (Z.conjCoend (ᘁ(Z.functor.obj X) : C)).hom_ext₀ _ _ fun Y => by
    have h := (universalMap_rightAntipode s t X Y).trans
      (universalMap_universalLift Z _ (rightTranspose_universalMap_naturality Z X) Y).symm
    rwa [universalMap_eq] at h

/-- **The two right antipodes agree**: for every structure of the centralizer `Z`, the right
antipode `CategoryTheory.Centralizer.Structure.rightAntipode` of its monad consists of the morphisms
`Published.HopfMonad.rightAntipode Z X : Z(Z(X)∨) ⟶ X∨`. -/
theorem rightAntipode_app (s : Z.Structure) :
    s.rightAntipode.app = HopfMonad.rightAntipode Z :=
  app_eq s s.rightAntipode

end Published.Links.RightAntipode
