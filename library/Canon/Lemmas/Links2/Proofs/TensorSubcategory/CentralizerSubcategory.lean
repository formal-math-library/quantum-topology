/-
The tensor subcategory of the objects that centralize a class is the official centralizer.
-/
import Canon.Lemmas.Links2.Proofs.TensorSubcategory.Centralizer
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.StackingCharge

/-!
# The centralizer of a class of objects as a tensor subcategory

The proofs on minimal modular extensions take the centralizer of any class of objects of an abelian
rigid braided category as a tensor subcategory. It is the only tensor subcategory with the objects
of the official centralizer.

## Main results

* `Published2.Links.TensorSubcategory.centralizerSubcategory_prop`
* `Published2.Links.TensorSubcategory.eq_centralizerSubcategory_iff`
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published2.Links.TensorSubcategory

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [BraidedCategory C]

/-- **The objects of the centralizer of a class `K` as a tensor subcategory are those of the
official centralizer of `K`**, for every class `K` of objects of an abelian rigid braided
category. -/
theorem centralizerSubcategory_prop (K : ObjectProperty C) :
    (Canon.centralizerSubcategory K).prop = BraidedCategory.centralizer K :=
  centralizer_eq K

/-- A tensor subcategory is the centralizer of `K` exactly when its objects are those of the
official centralizer. -/
theorem eq_centralizerSubcategory_iff (K : ObjectProperty C) (S : Canon.TensorSubcategory C) :
    S = Canon.centralizerSubcategory K ↔ S.prop = BraidedCategory.centralizer K := by
  refine ⟨fun h => h ▸ centralizerSubcategory_prop K, fun h => ?_⟩
  cases S
  obtain rfl := h.trans (centralizerSubcategory_prop K).symm
  rfl

end Published2.Links.TensorSubcategory
