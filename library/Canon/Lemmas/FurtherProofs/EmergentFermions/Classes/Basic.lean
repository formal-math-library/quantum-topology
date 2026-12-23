/-
The objects of one class in a bicategory.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.Basic
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# The objects of one class

Let the objects of a bicategory fall into classes. The objects of one class, with all morphisms
between them, form a bicategory to which pseudofunctors, their transformations and retractions
restrict.

## Main definitions

* `FurtherProofs.EmergentFermions.ClassPart`: the bicategory of the objects of one class.
* `FurtherProofs.EmergentFermions.ClassPart.functor`,
  `FurtherProofs.EmergentFermions.ClassPart.trans`,
  `FurtherProofs.EmergentFermions.ClassPart.retraction`: restrictions to it.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {Γ : Type*}

/-- The objects of one class. -/
structure ClassPart (cls : M → Γ) (γ : Γ) where
  /-- The object. -/
  obj : M
  cls_obj : cls obj = γ

namespace ClassPart

variable {cls : M → Γ} {γ : Γ}

/-- The objects of one class, with all morphisms between them. -/
instance : Bicategory (ClassPart cls γ) where
  Hom X Y := X.obj ⟶ Y.obj
  id X := 𝟙 X.obj
  comp f g := f ≫ g
  homCategory X Y := inferInstanceAs (Category (X.obj ⟶ Y.obj))
  whiskerLeft f _ _ η := f ◁ η
  whiskerRight η h := η ▷ h
  associator f g h := α_ f g h
  leftUnitor f := λ_ f
  rightUnitor f := ρ_ f
  whisker_exchange η θ := whisker_exchange η θ

variable (cls γ)

/-- A pseudofunctor on the objects of one class. -/
def functor (F : M ⥤ᵖ D) : ClassPart cls γ ⥤ᵖ D where
  obj X := F.obj X.obj
  map f := F.map f
  map₂ η := F.map₂ η
  mapId X := F.mapId X.obj
  mapComp f g := F.mapComp f g
  map₂_id f := F.map₂_id f
  map₂_comp η θ := F.map₂_comp η θ
  map₂_whisker_left f _ _ η := F.map₂_whisker_left f η
  map₂_whisker_right η h := F.map₂_whisker_right η h
  map₂_associator f g h := F.map₂_associator f g h
  map₂_left_unitor f := F.map₂_left_unitor f
  map₂_right_unitor f := F.map₂_right_unitor f

/-- A transformation on the objects of one class. -/
def trans {F F' : M ⥤ᵖ D} (θ : F ⟶ F') : functor cls γ F ⟶ functor cls γ F' where
  app X := θ.app X.obj
  naturality f := θ.naturality f
  naturality_naturality η := θ.naturality_naturality η
  naturality_id X := θ.naturality_id X.obj
  naturality_comp f g := θ.naturality_comp f g

variable {cls γ}

/-- The retractions onto the objects of a class. -/
def retraction {R : Γ → M} (hR : ∀ γ, cls (R γ) = γ) (r : ∀ X, PointRetraction (R (cls X)) X) :
    ∀ X : ClassPart cls γ, PointRetraction ⟨R γ, hR γ⟩ X
  | ⟨X, h⟩ =>
    let r' : PointRetraction (R γ) X := h ▸ r X
    { point := r'.point
      back := r'.back
      sec := r'.sec
      ret := r'.ret
      sec_ret := r'.sec_ret }

end ClassPart

end FurtherProofs.EmergentFermions

end
