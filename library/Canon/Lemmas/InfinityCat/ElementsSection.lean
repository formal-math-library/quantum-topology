import Canon.Lemmas.InfinityCat.UnitObjects

/-!
# Sections of a category of elements

A functor `F` from a category `B` to sets has a category of elements over `B`.  A family of
elements `a b` of the sets `F.obj b` that the maps of `F` carry to one another is a section of
it; on nerves the section is a left fibration, since the category of elements has only the
morphisms that `F` forces.  Over pointed finite sets the nerve of a category of elements is a
symmetric monoidal infinity-category whose underlying infinity-category is a set, which has an
initial object only if it has one element.

## Main definitions and results

* `InfinityCat.elementsSection`: the section given by a compatible family of elements.
* `InfinityCat.isCoCartesianEdge_nerveMap_elementsSection`,
  `InfinityCat.isCoCartesianFibration_nerveMap_elementsSection`: on nerves it is a left
  fibration.
* `InfinityCat.not_isStronglyInitial_underlying_nerveMap_π`: no initial object among two
  different elements.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

section Elements

variable {B : Type u} [Category.{v} B] (F : B ⥤ Type u)

/-- The section of the category of elements of `F` given by a family of elements `a b` of the
sets `F.obj b` that the maps of `F` carry to one another: it sends `b` to `(b, a b)`. -/
def elementsSection (a : ∀ b : B, F.obj b)
    (ha : ∀ {b b' : B} (f : b ⟶ b'), F.map f (a b) = a b') : B ⥤ F.Elements where
  obj b := ⟨b, a b⟩
  map f := ⟨f, ha f⟩

variable (a : ∀ b : B, F.obj b) (ha : ∀ {b b' : B} (f : b ⟶ b'), F.map f (a b) = a b')

/-- The map of nerves of a section of the category of elements is a section of the map to the
nerve of the base. -/
theorem nerveMap_elementsSection_comp :
    nerveMap (elementsSection F a ha) ≫ nerveMap (CategoryOfElements.π F) = 𝟙 _ :=
  rfl

/-- Every edge of the nerve of the base is coCartesian for a section of the category of
elements: a morphism of the category of elements is determined by its image in the base. -/
theorem isCoCartesianEdge_nerveMap_elementsSection (e : (nerve B) _⦋1⦌) :
    IsCoCartesianEdge (nerveMap (elementsSection F a ha)) e := by
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine (isCoCartesianEdge_nerveMap_mk₁_iff (elementsSection F a ha) f).2 fun z g w hw => ?_
  refine ⟨w.1, ⟨Subtype.ext rfl, congrArg Subtype.val hw⟩, ?_⟩
  rintro h ⟨rfl, -⟩
  rfl

/-- A section of the category of elements induces a coCartesian fibration on nerves: a
morphism out of a member of the family ends in a member of the family. -/
theorem isCoCartesianFibration_nerveMap_elementsSection :
    IsCoCartesianFibration (nerveMap (elementsSection F a ha)) := by
  refine ⟨innerFibration_nerveMap _, fun x f hxf => ?_⟩
  obtain ⟨X, Y, φ, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨b, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hX : X = (elementsSection F a ha).obj b :=
    congrArg (fun s : ComposableArrows F.Elements 0 => s.obj 0) hxf
  subst hX
  obtain ⟨y, t⟩ := Y
  obtain rfl : a y = t := (ha φ.1).symm.trans φ.2
  refine ⟨ComposableArrows.mk₁ φ.1, ComposableArrows.ext₀ rfl, ?_,
    isCoCartesianEdge_nerveMap_elementsSection F a ha _⟩
  rw [nerveMap_app_mk₁]
  rfl

end Elements

section Discrete

variable (F : FinPtd.{u} ⥤ Type u)

/-- In the infinity-category underlying the nerve of the category of elements of a functor
from pointed finite sets to sets, a set, every object equals an initial one. -/
theorem eq_of_isStronglyInitial_underlying_nerveMap_π
    {x₀ : (underlying (nerveMap (CategoryOfElements.π F)) : SSet.{u}) _⦋0⦌}
    (hx₀ : IsStronglyInitial x₀)
    (z : (underlying (nerveMap (CategoryOfElements.π F)) : SSet.{u}) _⦋0⦌) : z = x₀ := by
  obtain ⟨g⟩ := hx₀.nonempty_edge z
  exact g.tgt_eq.symm.trans ((δ_one_eq_δ_zero_fibre_nerveMap_π F (FinPtd.of 1) g.edge).symm.trans
    g.src_eq)

/-- The infinity-category underlying the nerve of the category of elements of a functor `F`
from pointed finite sets to sets with two different elements over `{*, 1}` has no initial
object: it is a set with at least two elements. -/
theorem not_isStronglyInitial_underlying_nerveMap_π {x y : F.obj (FinPtd.of 1)} (hxy : x ≠ y)
    (x₀ : (underlying (nerveMap (CategoryOfElements.π F)) : SSet.{u}) _⦋0⦌) :
    ¬ IsStronglyInitial x₀ := fun hx₀ =>
  hxy ((fibreElementsEquiv F (FinPtd.of 1) (op ⦋0⦌)).symm.injective
    ((eq_of_isStronglyInitial_underlying_nerveMap_π F hx₀ _).trans
      (eq_of_isStronglyInitial_underlying_nerveMap_π F hx₀ _).symm))

end Discrete

end InfinityCat
