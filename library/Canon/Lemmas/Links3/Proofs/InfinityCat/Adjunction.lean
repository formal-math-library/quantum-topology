import Canon.InfinityCat.Adjunction
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FunctorEdge

/-!
# Two forms of adjunctions between quasicategories

`SSet.IsAdjunction η ε` asks for the triangle equalities in the homotopy categories of functors, and
`InfinityCat.Adjunction F G` holds a unit and a counit with triangles that fill the equalities. For
quasicategories a unit and a counit satisfy the first exactly when they are those of the second.

## Main results

* `Published3.Links.Adjunction.isAdjunction_iff`: the comparison for a given unit and counit.
-/

universe u

open CategoryTheory SSet

namespace Published3.Links.Adjunction

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- **Adjunctions between quasicategories.** A natural transformation `η` from the identity to
`F ≫ G` and a natural transformation `ε` from `G ≫ F` to the identity satisfy the triangle
equalities of `SSet.IsAdjunction` exactly when they are the unit and the counit of an official
adjunction with left adjoint `F` and right adjoint `G`. -/
theorem isAdjunction_iff (η : Homotopy (𝟙 C.obj) (F.hom ≫ G.hom))
    (ε : Homotopy (G.hom ≫ F.hom) (𝟙 D.obj)) :
    IsAdjunction η ε ↔ ∃ a : InfinityCat.Adjunction F G, a.unit = η.h ∧ a.counit = ε.h := by
  have := C.property
  have := D.property
  rw [isAdjunction_iff_triangles]
  constructor
  · rintro ⟨hl, hr⟩
    exact ⟨⟨η.h, ε.h, η.h₀, η.h₁, ε.h₀, ε.h₁, hl, hr⟩, rfl, rfl⟩
  · rintro ⟨a, hη, hε⟩
    have hl := a.left_triangle
    have hr := a.right_triangle
    rw [hη, hε] at hl hr
    exact ⟨hl, hr⟩

end Published3.Links.Adjunction
