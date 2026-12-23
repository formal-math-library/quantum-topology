import Canon.Lemmas.Ocneanu.Tangent
import Canon.Published.TensorCategory.LinearizedPentagon

/-!
# The linearised pentagon of a first order change of the associator

`Published.TensorCategory.pentagonCoboundary a` is the coboundary of a family `a` of morphisms
`(X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)`. `TensorCat.Ocneanu.Change.pentagonDefect c` is the difference of the
two sides of the linearised pentagon for a first order change `c` of the constraints of a monoidal
category, which consists of a natural family `c.a` of this kind and of changes of the two unitors.

## Main results

* `Published.Links.LinearizedPentagon.pentagonDefect_eq`: the defect of `c` is the coboundary
  of `c.a`.
* `Published.Links.LinearizedPentagon.exists_pentagonDefect_eq`: the coboundary of every natural
  family is such a defect.
-/

open CategoryTheory MonoidalCategory Published.TensorCategory TensorCat.Ocneanu

universe v u

namespace Published.Links.LinearizedPentagon

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- **The two linearised pentagons agree.** For a first order change `c` of the constraints of a
preadditive monoidal category, `TensorCat.Ocneanu.Change.pentagonDefect` is the coboundary
`Published.TensorCategory.pentagonCoboundary` of the change `c.a` of the associator. -/
theorem pentagonDefect_eq (c : Change C) : c.pentagonDefect = pentagonCoboundary c.a := by
  funext W X Y Z
  rw [Change.pentagonDefect, pentagonCoboundary]
  abel

/-- For every natural family `a` the coboundary `Published.TensorCategory.pentagonCoboundary a` is
the defect `TensorCat.Ocneanu.Change.pentagonDefect` of the first order change that is `a` on the
associator and leaves the unitors as they are. -/
theorem exists_pentagonDefect_eq (a : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z))
    (ha : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃),
      ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ a Y₁ Y₂ Y₃ = a X₁ X₂ X₃ ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃))) :
    ∃ c : Change C, c.a = a ∧ c.l = 0 ∧ c.r = 0 ∧ c.pentagonDefect = pentagonCoboundary a :=
  ⟨{ a, l := 0, r := 0, a_naturality := ha, l_naturality := by simp, r_naturality := by simp },
    rfl, rfl, rfl, pentagonDefect_eq _⟩

end Published.Links.LinearizedPentagon
