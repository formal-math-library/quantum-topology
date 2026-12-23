/-
Lists with concatenation as a symmetric monoidal category in which all objects are isomorphic.
-/
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# A thin symmetric monoidal category whose tensor product does not commute on objects

The objects are the lists of truth values, there is exactly one morphism between any two, and the
tensor product is concatenation.  All diagrams commute, but `X ⊗ Y` and `Y ⊗ X` are in general
different objects.

## Main definitions

* `FurtherTheorems.OpenClosed.WordTensor`: the objects.
-/

open CategoryTheory

namespace FurtherTheorems.OpenClosed

/-- A list of truth values, as an object of a category with unique morphisms. -/
structure WordTensor where
  /-- The list. -/
  val : List Bool

namespace WordTensor

/-- Any two objects are comparable. -/
instance : Preorder WordTensor where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial

/-- The unique isomorphism between two objects. -/
def iso (X Y : WordTensor) : X ≅ Y where
  hom := homOfLE trivial
  inv := homOfLE trivial

/-- Concatenation as tensor product. -/
instance monoidalCategory : MonoidalCategory WordTensor where
  tensorObj X Y := ⟨X.val ++ Y.val⟩
  whiskerLeft _ _ _ _ := (iso _ _).hom
  whiskerRight _ _ := (iso _ _).hom
  tensorUnit := ⟨[]⟩
  associator _ _ _ := iso _ _
  leftUnitor _ := iso _ _
  rightUnitor _ := iso _ _

/-- The symmetry. -/
instance symmetricCategory : SymmetricCategory WordTensor where
  braiding _ _ := iso _ _

end WordTensor

end FurtherTheorems.OpenClosed
