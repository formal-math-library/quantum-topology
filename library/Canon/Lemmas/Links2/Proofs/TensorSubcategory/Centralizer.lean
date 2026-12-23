import Canon.CategoryTheory.Monoidal.Center.Unitary
import Canon.Other.Proofs.Category.MuegerCentre.Subcategory

/-!
# The centralizer of a tensor subcategory

Two conventions for the centralizer of a class of objects of a braided category compose the two
braidings in the two possible orders.  They define the same class of objects, and on a tensor
subcategory this is the class of objects of its centralizer.

## Main results

* `centralizer_eq`: `Canon.centralizer K` is `BraidedCategory.centralizer K`, for every class `K`
  of objects of a braided category.
* `tensorSubcategory_centralizer_prop`: the objects of `Canon.TensorSubcategory.centralizer S` are
  those of the official centralizer of the class of objects of `S`.
-/

open CategoryTheory MonoidalCategory

namespace Published2.Links.TensorSubcategory

universe v u

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The double braiding of `X` and `Y` is trivial on `X ⊗ Y` exactly when it is on `Y ⊗ X`. -/
theorem centralizes_iff (X Y : C) :
    Canon.Centralizes X Y ↔ (β_ Y X).hom ≫ (β_ X Y).hom = 𝟙 (Y ⊗ X) :=
  ⟨fun h => by rw [← cancel_epi (β_ X Y).hom, ← Category.assoc, Category.comp_id,
      show (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ from h, Category.id_comp],
    fun h => show _ = _ by rw [← cancel_epi (β_ Y X).hom, ← Category.assoc, Category.comp_id, h,
      Category.id_comp]⟩

/-- The centralizer of a class of objects of a braided category is the official one, although the
two braidings are composed in the other order. -/
theorem centralizer_eq (K : ObjectProperty C) :
    Canon.centralizer K = BraidedCategory.centralizer K :=
  funext fun X => propext (forall_congr' fun Y => imp_congr_right fun _ => centralizes_iff X Y)

end Braided

/-- The centralizer of a tensor subcategory `S` of an abelian rigid braided category has the
objects of the official centralizer of the class of objects of `S`. -/
theorem tensorSubcategory_centralizer_prop {C : Type u} [Category.{v} C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] [BraidedCategory C]
    (S : Canon.TensorSubcategory C) :
    S.centralizer.prop = BraidedCategory.centralizer S.prop :=
  centralizer_eq S.prop

end Published2.Links.TensorSubcategory
