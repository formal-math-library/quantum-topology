import Mathlib.CategoryTheory.Iso

/-!
# Congruence for maps in categories written differently

Compositions, images under functors and maps of isomorphisms are heterogeneously equal when their
parts are, also when the categories themselves are only equal and not syntactically the same.
Mathlib's `heq_comp` is the case of one category. With these lemmas two long composites are
compared part by part, without unfolding a composition.

## Main results

* `CategoryTheory.heq_comp_of_category_eq`, `CategoryTheory.heq_map_of_category_eq`,
  `CategoryTheory.heq_obj_of_category_eq`,
  `CategoryTheory.Iso.heq_hom_of_category_eq`
-/

universe v v' u u'

namespace CategoryTheory

/-- Compositions of equal maps are equal, also across equal categories. -/
theorem heq_comp_of_category_eq {C : Type u} [instC : Category.{v} C] {C' : Type u}
    [instC' : Category.{v} C'] {X Y Z : C} {X' Y' Z' : C'} {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} (hC : C = C') (hI : instC ≍ instC') (hX : X ≍ X') (hY : Y ≍ Y')
    (hZ : Z ≍ Z') (hf : f ≍ f') (hg : g ≍ g') : f ≫ g ≍ f' ≫ g' := by
  subst hC
  cases hI
  cases hX
  cases hY
  cases hZ
  cases hf
  cases hg
  rfl

/-- Images of equal maps under equal functors are equal, also across equal categories. -/
theorem heq_map_of_category_eq {C : Type u} [instC : Category.{v} C] {D : Type u'}
    [instD : Category.{v'} D] {C' : Type u} [instC' : Category.{v} C'] {D' : Type u'}
    [instD' : Category.{v'} D'] {F : C ⥤ D} {F' : C' ⥤ D'} {X Y : C} {X' Y' : C'} {f : X ⟶ Y}
    {f' : X' ⟶ Y'} (hC : C = C') (hI : instC ≍ instC') (hD : D = D') (hJ : instD ≍ instD')
    (hF : F ≍ F') (hX : X ≍ X') (hY : Y ≍ Y') (hf : f ≍ f') : F.map f ≍ F'.map f' := by
  subst hC
  cases hI
  subst hD
  cases hJ
  cases hF
  cases hX
  cases hY
  cases hf
  rfl

/-- Values of equal functors at equal objects are equal, also across equal categories. -/
theorem heq_obj_of_category_eq {C : Type u} [instC : Category.{v} C] {D : Type u'}
    [instD : Category.{v'} D] {C' : Type u} [instC' : Category.{v} C'] {D' : Type u'}
    [instD' : Category.{v'} D'] {F : C ⥤ D} {F' : C' ⥤ D'} {X : C} {X' : C'} (hC : C = C')
    (hI : instC ≍ instC') (hD : D = D') (hJ : instD ≍ instD') (hF : F ≍ F') (hX : X ≍ X') :
    F.obj X ≍ F'.obj X' := by
  subst hC
  cases hI
  subst hD
  cases hJ
  cases hF
  cases hX
  rfl

/-- The maps of equal isomorphisms are equal, also across equal categories. -/
theorem Iso.heq_hom_of_category_eq {C : Type u} [instC : Category.{v} C] {C' : Type u}
    [instC' : Category.{v} C'] {X Y : C} {X' Y' : C'} {i : X ≅ Y} {i' : X' ≅ Y'} (hC : C = C')
    (hI : instC ≍ instC') (hX : X ≍ X') (hY : Y ≍ Y') (hi : i ≍ i') : i.hom ≍ i'.hom := by
  subst hC
  cases hI
  cases hX
  cases hY
  cases hi
  rfl

end CategoryTheory
