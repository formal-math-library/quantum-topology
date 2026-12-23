/-
The identity monad of a braided category as a quasitriangular Hopf monad.
-/
import Canon.CategoryTheory.Monad.HopfMonad
import Canon.Lemmas.CategoryTheory.HopfMonadModels.Identity
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The identity monad

* `Published.HopfMonad.isHopfMonad_identity`: the identity monad of a monoidal category is a Hopf
  monad.
* `Published.HopfMonad.isRMatrix_braiding`: the braiding of a braided category with duals is an
  R-matrix of its identity monad.
* `Published.HopfMonad.identityModule`: an object as a module of the identity monad.
-/

universe v u

open CategoryTheory MonoidalCategory Monad HopfMonadSanity

namespace Published.HopfMonad

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The identity monad is a Hopf monad. -/
theorem isHopfMonad_identity : (identity C).IsHopfMonad where
  unit_δ X Y := by simp
  unit_counit := by simp
  mul_δ X Y := by simp
  mul_counit := by simp
  isIso_leftFusion X Y := by
    simp only [leftFusion, identity_δ]; dsimp; infer_instance
  isIso_rightFusion X Y := by
    simp only [rightFusion, identity_δ]; dsimp; infer_instance

attribute [local instance] isHopfMonad_identity

/-- The braiding of a category with duals is an R-matrix of the identity monad. -/
theorem isRMatrix_braiding [BraidedCategory C] [RightRigidCategory C] :
    (identity C).IsRMatrix (fun X Y => (β_ X Y).hom) where
  natural f g := (tensorHom_def f g).symm ▸ BraidedCategory.braiding_naturality f g
  comm_δ X Y := by simp
  tensor_left X Y Z := by simp
  tensor_right X Y Z := by simp
  unit_left X := by simp
  unit_right X := by simp

variable {C} in
omit [MonoidalCategory C] in
/-- An object as a module of the identity monad. -/
def identityModule (X : C) : (identity C).Algebra where
  A := X
  a := 𝟙 X

end Published.HopfMonad
