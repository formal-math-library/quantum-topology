import Canon.CategoryTheory.Monad.CentralHopfMonad.Proofs.Existence
import Canon.Published.HopfMonad.CentralAntipode

/-!
# The left antipode of the central Hopf monad

The central Hopf monad of a rigid category with a centralizer `Z` has a left antipode, made in
`CategoryTheory.Centralizer.Structure.leftAntipode` from the duals of the free central objects and
in `Published.HopfMonad.leftAntipode` from the duals of the universal natural transformation.  Both
are the same family of morphisms, as the central Hopf monad has only one left antipode.

## Main results

* `Published.Links.LeftAntipode.leftAntipode_app`: the two left antipodes are equal.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Published.Links.LeftAntipode

open HopfMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {Z : Centralizer C}

/-- A left antipode of the central Hopf monad consists of the morphisms
`Published.HopfMonad.leftAntipode`. -/
theorem app_eq (s : Z.Structure) (t : s.toMonad.LeftAntipode) :
    t.app = HopfMonad.leftAntipode Z :=
  funext fun X => (Z.conjCoend ((Z.functor.obj X)ᘁ : C)).hom_ext₀ _ _ fun Y => by
    have h := (universalMap_leftAntipode s t X Y).trans
      (universalMap_universalLift Z _ (leftTranspose_universalMap_naturality Z X) Y).symm
    rwa [universalMap_eq] at h

/-- **The two left antipodes agree**: for every structure of the centralizer `Z`, the left antipode
`CategoryTheory.Centralizer.Structure.leftAntipode` of its monad consists of the morphisms
`Published.HopfMonad.leftAntipode Z X : Z(∨Z(X)) ⟶ ∨X`. -/
theorem leftAntipode_app (s : Z.Structure) :
    s.leftAntipode.app = HopfMonad.leftAntipode Z :=
  app_eq s s.leftAntipode

end Published.Links.LeftAntipode
