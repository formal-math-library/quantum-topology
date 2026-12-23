import Canon.Lemmas.InfinityCat.ElementsSection
import Canon.Lemmas.InfinityCat.PointedObjects

/-!
# Pointed objects of a symmetric monoidal infinity-category without morphisms

The nerve of the category of elements of a functor `F` from pointed finite sets to sets is a
symmetric monoidal infinity-category, when it is one, all of whose morphisms over identities
are identities.  Only its unit object has a map from the unit object, so its pointed objects
form the trivial symmetric monoidal infinity-category, the identity of `N(Fin_*)`; and it is
not its own infinity-category of pointed objects as soon as it has two objects.

## Main results

* `InfinityCat.isPointedObjects_nerveMap_elementsSection`: the pointed objects form the
  trivial symmetric monoidal infinity-category.
* `InfinityCat.not_isPointedObjects_id_nerveMap_π`: not every object is pointed.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable (F : FinPtd.{u} ⥤ Type u)

/-- For a functor `F` from pointed finite sets to sets, a family of elements `a n` of the sets
`F.obj n` that the maps of `F` carry to one another exhibits the identity of `N(Fin_*)`, the
trivial symmetric monoidal infinity-category, as the pointed objects of the nerve of the
category of elements of `F`: the forgetful functor is the section given by the family, the
unit objects. -/
theorem isPointedObjects_nerveMap_elementsSection (a : ∀ n : FinPtd.{u}, F.obj n)
    (ha : ∀ {m n : FinPtd.{u}} (f : m ⟶ n), F.map f (a m) = a n) :
    IsPointedObjects (V := nerve F.Elements) (nerveMap (CategoryOfElements.π F)) (𝟙 NFin.{u})
      (nerveMap (elementsSection F a ha)) :=
  ⟨inferInstance, ⟨nerveMap_elementsSection_comp F a ha,
    fun _ _ => isCoCartesianEdge_nerveMap_π F _⟩,
    isCoCartesianFibration_nerveMap_elementsSection F a ha,
    isCoCartesianEdge_nerveMap_elementsSection F a ha, exists_unit_id⟩

/-- The nerve of the category of elements of a functor `F` from pointed finite sets to sets
with two different elements over `{*, 1}` is not its own infinity-category of pointed objects:
its underlying infinity-category is a set with at least two elements, which has no initial
object. -/
theorem not_isPointedObjects_id_nerveMap_π {x y : F.obj (FinPtd.of 1)} (hxy : x ≠ y) :
    ¬ IsPointedObjects (V := nerve F.Elements) (nerveMap (CategoryOfElements.π F))
      (nerveMap (CategoryOfElements.π F)) (𝟙 _) := by
  rintro ⟨-, -, -, -, -, x₀, -, -, -, hx₀⟩
  exact not_isStronglyInitial_underlying_nerveMap_π F hxy x₀ hx₀

end InfinityCat
