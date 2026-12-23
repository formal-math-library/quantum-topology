/-
The dual of a module 2-category with a free retraction is a fusion 2-category.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.FreeFunctor
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Adjoints
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.FiniteSimples
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.LinearEndMonoidal
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.LinearSplit
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSum.LinearDirectSums
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SimpleUnit
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension

/-!
# The dual of a module 2-category with a free retraction

A finite semisimple linear module 2-category with a generator with simple identity and a free
retraction through adjointable transformations has a fusion dual, as soon as
the dual has duals.

* `HigherFusion.Reduction.FreeRetraction.hasAdjoints_linearEnd`: adjoints in the dual.
* `HigherFusion.Reduction.FreeRetraction.isFiniteSemisimpleTwoCategory_linearEnd`: the underlying
  2-category of the dual.
* `HigherFusion.Reduction.FreeRetraction.isFusionTwoCategory_linearEnd`: the dual is fusion.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction.FreeRetraction

open ModuleTwoFunctor

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u₁} [Bicategory.{w₁, v₁} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, CategoryTheory.Linear k (a ⟶ b)] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, CategoryTheory.Linear k (a ⟶ b)] [LocallyLinear k M] {A : ModuleTwoCategory MC M} [A.IsLinear k]
  (R : FreeRetraction k A) (hM : IsFiniteSemisimpleTwoCategory M k)
  (hs : HasAdjoints R.sect) (hr : HasAdjoints R.retr)

omit [IsAlgClosed k] in
include R hM hs hr in
/-- **Every 1-morphism of the dual has adjoints.** -/
theorem hasAdjoints_linearEnd {F G : LinearModuleEnd k A} (f : F ⟶ G) : HasAdjoints f := by
  have : ∀ x y : M, IsIdempotentComplete (x ⟶ y) := fun x y =>
    have := (hM.isFiniteSemisimple x y).1
    inferInstance
  obtain ⟨⟨g, ⟨a⟩⟩, g', ⟨a'⟩⟩ := R.hasAdjoints hs hr hM.hasAdjoints exists_app_unit_iso f.hom
  exact ⟨⟨InducedBicategory.mkHom g, ⟨{
      unit := InducedBicategory.mkHom₂ a.unit
      counit := InducedBicategory.mkHom₂ a.counit
      left_triangle := InducedBicategory.hom₂_ext a.left_triangle
      right_triangle := InducedBicategory.hom₂_ext a.right_triangle }⟩⟩,
    InducedBicategory.mkHom g', ⟨{
      unit := InducedBicategory.mkHom₂ a'.unit
      counit := InducedBicategory.mkHom₂ a'.counit
      left_triangle := InducedBicategory.hom₂_ext a'.left_triangle
      right_triangle := InducedBicategory.hom₂_ext a'.right_triangle }⟩⟩

include R hM hs hr in
/-- **The underlying 2-category of the dual is finite semisimple.** -/
theorem isFiniteSemisimpleTwoCategory_linearEnd [LocallyLinear k (LinearModuleEnd k A)] :
    IsFiniteSemisimpleTwoCategory (LinearModuleEnd k A) k where
  isFiniteSemisimple := R.isFiniteSemisimple_linearEnd_hom hM.isFiniteSemisimple
  hasAdjoints := R.hasAdjoints_linearEnd hM hs hr
  hasFiniteDirectSums :=
    have := hM.hasFiniteDirectSums
    hasFiniteDirectSums_linearEnd k A
  separableMonadsSplit :=
    have : ∀ x y : M, IsIdempotentComplete (x ⟶ y) := fun x y =>
      have := (hM.isFiniteSemisimple x y).1
      inferInstance
    separableMonadsSplit_linearEnd k A hM.separableMonadsSplit
  finite_equivalenceClasses :=
    R.finite_simple_linearEnd hM (R.hasAdjoints_linearEnd hM hs hr) fun X =>
      ⟨A.freeFunctor X, A.freeFunctor_isLinear X k, A.unitApp X, A.freeFunctor_obj_unit X,
        fun H g => exists_app_unit_iso (F := A.freeFunctor X) (G := H) (A.unitApp X ≫ g)⟩

include R hM hs hr in
/-- **The dual of a module 2-category with a free retraction is a fusion 2-category.** -/
theorem isFusionTwoCategory_linearEnd {J : M} [Simple (𝟙 J)]
    (hgen : ∀ m : M, ¬ IsZero (𝟙 m) → ∃ (c : C) (f : A.actObj c J ⟶ m), ¬ IsZero f)
    (hdual : ∀ X : LinearModuleEnd k A,
      (∃ P : (LinearModuleEnd.monoidal k A).DualPair, P.left = X) ∧
        ∃ P : (LinearModuleEnd.monoidal k A).DualPair, P.right = X) :
    IsFusionTwoCategory k (LinearModuleEnd.monoidal k A) where
  isLinear := R.isLinear_monoidal hM.isFiniteSemisimple
  isFiniteSemisimpleTwoCategory := R.isFiniteSemisimpleTwoCategory_linearEnd hM hs hr
  exists_rightDual X := (hdual X).1
  exists_leftDual X := (hdual X).2
  simple_unit :=
    have := (R.isFiniteSemisimple_linearEnd_hom hM.isFiniteSemisimple
      (LinearModuleEnd.monoidal k A).tensorUnit.unit
      (LinearModuleEnd.monoidal k A).tensorUnit.unit).1.toIsPresemisimple
    simple_id_end_unit hM hgen

end HigherFusion.Reduction.FreeRetraction

end
