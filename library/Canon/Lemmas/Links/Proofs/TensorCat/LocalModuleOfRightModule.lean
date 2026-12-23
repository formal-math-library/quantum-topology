import Canon.Lemmas.TensorCat.RightModule.LocalClosure
import Canon.Published.LocalModule.Inclusion

/-!
# Local right modules as objects of the category of local modules

A right module over an algebra of a braided monoidal category that is local in the sense of
`TensorCat.RightMod.isLocal` is turned into an object of the category `TensorCat.LocalMod` by
`TensorCat.LocalMod.ofRightMod`. This file shows that the local modules are exactly the objects so
obtained, with the same morphisms.

## Main definitions

* `Published.Links.OfRightMod.functor`: the functor from the full subcategory of local right
  modules that is `TensorCat.LocalMod.ofRightMod` on objects.

## Main results

* `Published.Links.OfRightMod.inclusion_obj_eq_iff`: the module `TensorCat.LocalMod.ofRightMod M h`
  is the only object of `TensorCat.LocalMod` whose underlying right module is `M`.
* `Published.Links.OfRightMod.functor_comp_lift`, `lift_comp_functor`: the functor is an isomorphism
  of categories, inverse to the inclusion of local modules into right modules.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat

namespace Published.Links.OfRightMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- `TensorCat.LocalMod.ofRightMod` gives the objects of `TensorCat.LocalMod`: for a local right
module `M`, the local module `TensorCat.LocalMod.ofRightMod M h` is the only one whose underlying
right module is `M`. -/
theorem inclusion_obj_eq_iff {A : C} [MonObj A] {M : RightMod A} (h : RightMod.isLocal A M)
    {N : LocalMod A} :
    (Published.LocalModule.inclusion A).obj N = M ↔ N = LocalMod.ofRightMod M h :=
  ⟨by rintro rfl; rfl, by rintro rfl; rfl⟩

variable (A : C) [MonObj A]

/-- The functor from the full subcategory of local right modules to the category of local modules
that is `TensorCat.LocalMod.ofRightMod` on objects and keeps the morphisms. -/
def functor : (RightMod.isLocal A).FullSubcategory ⥤ LocalMod A where
  obj M := LocalMod.ofRightMod M.obj M.property
  map f := ⟨f.hom.1, f.hom.2⟩

/-- The functor followed by the inclusion of local modules into right modules, with values in the
full subcategory, is the identity. -/
theorem functor_comp_lift :
    functor A ⋙ (RightMod.isLocal A).lift (Published.LocalModule.inclusion A)
      (fun N => N.act_local) = 𝟭 (RightMod.isLocal A).FullSubcategory :=
  rfl

/-- The inclusion of local modules into right modules, with values in the full subcategory, followed
by the functor is the identity. -/
theorem lift_comp_functor :
    (RightMod.isLocal A).lift (Published.LocalModule.inclusion A) (fun N => N.act_local) ⋙
      functor A = 𝟭 (LocalMod A) :=
  rfl

end Published.Links.OfRightMod
