/-
Pairs of an object and a retract of it.
-/
import Canon.Lemmas.RibbonGraph.MapColours
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Retract

/-!
# Pairs of an object and a retract of it

The pairs of an object and a retract of it, with all pairs of morphisms, are a monoidal category
with right duals, and both projections respect products, the unit and right duals.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.RetractPair C`: the pairs.
* `FurtherTheorems.GeneralisedOrbifolds.RetractPair.small`,
  `FurtherTheorems.GeneralisedOrbifolds.RetractPair.big`: the projections.
* `FurtherTheorems.GeneralisedOrbifolds.RetractPair.const`: the pairs of equal objects.
* `FurtherTheorems.GeneralisedOrbifolds.RetractPair.IsCut`,
  `FurtherTheorems.GeneralisedOrbifolds.RetractPair.IsExtended`: morphisms whose first part comes from
  the second, and the other way round.
-/

open CategoryTheory MonoidalCategory
open LatticeConjectures.Skein (IsStrictOnObjects)

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

/-- An object and a retract of it. -/
structure RetractPair (C : Type u) [Category.{v} C] where
  /-- The retract. -/
  fst : C
  /-- The object. -/
  snd : C
  /-- The inclusion and the projection. -/
  retract : Retract fst snd

namespace RetractPair

variable {C : Type u} [Category.{v} C]

/-- All pairs of morphisms. -/
instance category : Category.{v} (RetractPair C) where
  Hom X Y := (X.fst ⟶ Y.fst) × (X.snd ⟶ Y.snd)
  id X := (𝟙 X.fst, 𝟙 X.snd)
  comp f g := (f.1 ≫ g.1, f.2 ≫ g.2)

/-- The retracts. -/
def small : RetractPair C ⥤ C where
  obj X := X.fst
  map f := f.1

/-- The objects. -/
def big : RetractPair C ⥤ C where
  obj X := X.snd
  map f := f.2

/-- Every object is a retract of itself. -/
def const : C ⥤ RetractPair C where
  obj X := ⟨X, X, .refl X⟩
  map f := (f, f)

/-- The first part of the morphism is the second between the retracts. -/
def IsCut {X Y : RetractPair C} (f : X ⟶ Y) : Prop :=
  f.1 = X.retract.i ≫ f.2 ≫ Y.retract.r

/-- The second part of the morphism is the first, extended by the projection and the inclusion. -/
def IsExtended {X Y : RetractPair C} (f : X ⟶ Y) : Prop :=
  f.2 = X.retract.r ≫ f.1 ≫ Y.retract.i

theorem IsExtended.isCut {X Y : RetractPair C} {f : X ⟶ Y} (hf : IsExtended f) : IsCut f := by
  simp [IsCut, show f.2 = _ from hf]

/-- A pair is determined by the inclusion and the projection. -/
theorem ext_retract {X Y : C} {e e' : Retract X Y} (h : e.i = e'.i) (h' : e.r = e'.r) :
    (⟨X, Y, e⟩ : RetractPair C) = ⟨X, Y, e'⟩ := by
  obtain ⟨i, r, _⟩ := e
  obtain ⟨i', r', _⟩ := e'
  obtain rfl : i = i' := h
  obtain rfl : r = r' := h'
  rfl

/-- An isomorphism in each place. -/
def isoMk {X Y : RetractPair C} (e : X.fst ≅ Y.fst) (e' : X.snd ≅ Y.snd) : X ≅ Y where
  hom := (e.hom, e'.hom)
  inv := (e.inv, e'.inv)
  hom_inv_id := Prod.ext e.hom_inv_id e'.hom_inv_id
  inv_hom_id := Prod.ext e.inv_hom_id e'.inv_hom_id

section Monoidal

variable [MonoidalCategory C]

/-- Products, the unit and the structure morphisms are taken in both places. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct (RetractPair C) where
  tensorObj X Y := ⟨X.fst ⊗ Y.fst, X.snd ⊗ Y.snd, {
    i := X.retract.i ⊗ₘ Y.retract.i
    r := X.retract.r ⊗ₘ Y.retract.r
    retract := by simp [MonoidalCategory.tensorHom_comp_tensorHom] }⟩
  tensorUnit := const.obj (𝟙_ C)
  tensorHom f g := (f.1 ⊗ₘ g.1, f.2 ⊗ₘ g.2)
  whiskerLeft X _ _ f := (X.fst ◁ f.1, X.snd ◁ f.2)
  whiskerRight f Y := (f.1 ▷ Y.fst, f.2 ▷ Y.snd)
  associator X Y Z := isoMk (α_ X.fst Y.fst Z.fst) (α_ X.snd Y.snd Z.snd)
  leftUnitor X := isoMk (λ_ X.fst) (λ_ X.snd)
  rightUnitor X := isoMk (ρ_ X.fst) (ρ_ X.snd)

instance monoidalCategory : MonoidalCategory (RetractPair C) where
  tensorHom_def f g := Prod.ext (MonoidalCategory.tensorHom_def f.1 g.1)
    (MonoidalCategory.tensorHom_def f.2 g.2)
  id_tensorHom_id X Y := Prod.ext (MonoidalCategory.id_tensorHom_id X.fst Y.fst)
    (MonoidalCategory.id_tensorHom_id X.snd Y.snd)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := Prod.ext
    (MonoidalCategory.tensorHom_comp_tensorHom f₁.1 f₂.1 g₁.1 g₂.1)
    (MonoidalCategory.tensorHom_comp_tensorHom f₁.2 f₂.2 g₁.2 g₂.2)
  whiskerLeft_id X Y := Prod.ext (MonoidalCategory.whiskerLeft_id X.fst Y.fst)
    (MonoidalCategory.whiskerLeft_id X.snd Y.snd)
  id_whiskerRight X Y := Prod.ext (MonoidalCategory.id_whiskerRight X.fst Y.fst)
    (MonoidalCategory.id_whiskerRight X.snd Y.snd)
  associator_naturality f₁ f₂ f₃ := Prod.ext
    (MonoidalCategory.associator_naturality f₁.1 f₂.1 f₃.1)
    (MonoidalCategory.associator_naturality f₁.2 f₂.2 f₃.2)
  leftUnitor_naturality f := Prod.ext (MonoidalCategory.leftUnitor_naturality f.1)
    (MonoidalCategory.leftUnitor_naturality f.2)
  rightUnitor_naturality f := Prod.ext (MonoidalCategory.rightUnitor_naturality f.1)
    (MonoidalCategory.rightUnitor_naturality f.2)
  pentagon W X Y Z := Prod.ext (MonoidalCategory.pentagon W.fst X.fst Y.fst Z.fst)
    (MonoidalCategory.pentagon W.snd X.snd Y.snd Z.snd)
  triangle X Y := Prod.ext (MonoidalCategory.triangle X.fst Y.fst)
    (MonoidalCategory.triangle X.snd Y.snd)

variable [RightRigidCategory C]

/-- The dual of a retract is a retract of the dual. -/
def dual (X : RetractPair C) : RetractPair C :=
  ⟨X.fstᘁ, X.sndᘁ, {
    i := X.retract.rᘁ
    r := X.retract.iᘁ
    retract := by rw [← comp_rightAdjointMate, X.retract.retract, rightAdjointMate_id] }⟩

/-- Duals are taken in both places. -/
instance exactPairing (X : RetractPair C) : ExactPairing X (dual X) where
  coevaluation' := (η_ X.fst X.fstᘁ, η_ X.snd X.sndᘁ)
  evaluation' := (ε_ X.fst X.fstᘁ, ε_ X.snd X.sndᘁ)
  coevaluation_evaluation' := Prod.ext (ExactPairing.coevaluation_evaluation X.fst X.fstᘁ)
    (ExactPairing.coevaluation_evaluation X.snd X.sndᘁ)
  evaluation_coevaluation' := Prod.ext (ExactPairing.evaluation_coevaluation X.fst X.fstᘁ)
    (ExactPairing.evaluation_coevaluation X.snd X.sndᘁ)

instance rightRigidCategory : RightRigidCategory (RetractPair C) where
  rightDual X := ⟨dual X⟩

variable (C)

theorem isStrictOnObjects_small : IsStrictOnObjects (small : RetractPair C ⥤ C) where
  obj_unit := rfl
  obj_tensor _ _ := rfl
  obj_dual _ := rfl

theorem isStrictOnObjects_big : IsStrictOnObjects (big : RetractPair C ⥤ C) where
  obj_unit := rfl
  obj_tensor _ _ := rfl
  obj_dual _ := rfl

theorem isStrictOnObjects_const : IsStrictOnObjects (const : C ⥤ RetractPair C) where
  obj_unit := rfl
  obj_tensor X Y := ext_retract (id_tensorHom_id X Y).symm (id_tensorHom_id X Y).symm
  obj_dual _ := ext_retract rightAdjointMate_id.symm rightAdjointMate_id.symm

end Monoidal

end RetractPair

end FurtherTheorems.GeneralisedOrbifolds

end
