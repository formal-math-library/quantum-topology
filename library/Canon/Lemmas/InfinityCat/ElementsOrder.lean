import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Thin

/-!
# Categories of elements over a category with one object and one map

The category of elements of a functor to sets on a category with one object and one map has no
maps but identities.  Its nerve is the nerve of a partial order: its objects, with the order
in which `x ≤ y` only if `x = y`.

## Main definitions and results

* `InfinityCat.ElementsOrder`: the objects of the category of elements, with the order in which
  `x ≤ y` when there is a map from `x` to `y`.
* `InfinityCat.elementsOrderIso`: the isomorphism from the nerve of the category of elements to
  the nerve of this partial order.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace InfinityCat

variable {B : Type u} [Category.{0} B] (F : B ⥤ Type u)

/-- The objects of the category of elements of a functor to sets, to be ordered by `x ≤ y`
when there is a map from `x` to `y`. -/
def ElementsOrder : Type u := F.Elements

variable [Subsingleton B] [Quiver.IsThin B]

/-- In the category of elements of a functor on a category with one object and one map, the
two ends of a map are equal. -/
theorem elements_eq_of_hom {x y : F.Elements} (f : x ⟶ y) : x = y := by
  obtain ⟨b, a⟩ := x
  obtain ⟨b', a'⟩ := y
  obtain rfl : b = b' := Subsingleton.elim _ _
  obtain ⟨g, hg⟩ := f
  obtain rfl : g = 𝟙 b := Subsingleton.elim _ _
  have h : a = a' := by simpa using hg
  rw [h]

/-- The category of elements of a functor on a category with one object and one map has at
most one map between two objects. -/
instance isThin_elements : Quiver.IsThin F.Elements := fun _ _ =>
  ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩

/-- The order on the elements of a functor on a category with one object and one map: `x ≤ y`
when there is a map from `x` to `y`, that is when `x = y`. -/
instance ElementsOrder.partialOrder : PartialOrder (ElementsOrder F) where
  le x y := Nonempty ((show F.Elements from x) ⟶ (show F.Elements from y))
  le_refl x := ⟨𝟙 (show F.Elements from x)⟩
  le_trans _ _ _ := fun ⟨f⟩ ⟨g⟩ => ⟨f ≫ g⟩
  le_antisymm _ _ := fun ⟨f⟩ _ => elements_eq_of_hom F f

/-- The functor from the category of elements to the partial order of its objects. -/
def elementsToOrder : F.Elements ⥤ ElementsOrder F where
  obj x := x
  map f := homOfLE ⟨f⟩

/-- The functor from the partial order of the objects of the category of elements to the
category of elements. -/
noncomputable def elementsOfOrder : ElementsOrder F ⥤ F.Elements where
  obj x := x
  map f := (leOfHom f).some
  map_id _ := (isThin_elements F _ _).elim _ _
  map_comp _ _ := (isThin_elements F _ _).elim _ _

/-- The nerve of the category of elements of a functor to sets on a category with one object
and one map is the nerve of a partial order: that of its objects, in which `x ≤ y` only if
`x = y`. -/
noncomputable def elementsOrderIso : nerve F.Elements ≅ nerve (ElementsOrder F) where
  hom := { app := fun Δ => ↾fun σ => σ ⋙ elementsToOrder F }
  inv := { app := fun Δ => ↾fun σ => σ ⋙ elementsOfOrder F }
  hom_inv_id := by
    ext Δ σ : 4
    exact (CategoryTheory.Functor.ext (fun _ => rfl)
      (fun _ _ _ => (isThin_elements F _ _).elim _ _) :
      (σ ⋙ elementsToOrder F) ⋙ elementsOfOrder F = σ)
  inv_hom_id := by
    ext Δ σ : 4
    exact (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _) :
      (σ ⋙ elementsOfOrder F) ⋙ elementsToOrder F = σ)

end InfinityCat
