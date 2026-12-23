/-
The braiding of the modules of the central Hopf monad.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.Proofs.ModulesBraiding
import Canon.Lemmas.Links.HopfMonad.CentralQuasitriangular
import Canon.Published.HopfMonad.ModuleBraiding

/-!
# The braiding of the modules of the central Hopf monad

The monad of a centralizer of a rigid category is a Hopf monad with an R-matrix. The braiding of its
modules is the braiding that this R-matrix gives.

* `Published.Links.CentralModulesBraiding.modulesBraiding_eq`: the two braided categories are equal.
-/

universe v u

open CategoryTheory MonoidalCategory Published.HopfMonad

namespace Published.Links.CentralModulesBraiding

attribute [local instance] Monad.Algebra.monoidalCategory isHopfMonad_toMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
variable {Z : Centralizer C} (s : Z.Structure)

/-- The braiding `CategoryTheory.Centralizer.Structure.modulesBraiding` of the monoidal category of
modules of the central Hopf monad of a rigid category is the braiding
`Published.HopfMonad.modulesBraidedCategory` given by the canonical R-matrix of the monad. -/
theorem modulesBraiding_eq :
    s.modulesBraiding = modulesBraidedCategory (isRMatrix_rMatrix s) :=
  rfl

end Published.Links.CentralModulesBraiding
