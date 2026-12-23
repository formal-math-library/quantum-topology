import Canon.CategoryTheory.Monoidal.Braided.ReverseCategory
import Canon.Other.Proofs.Category.ReverseBraided

/-!
# The reverse of a braided category, defined twice

`CategoryTheory.reverseBraidedCategory` and `Canon.reverseBraidedCategory` are the same braided
category, with the same braiding and the same inverse braiding.
-/

open CategoryTheory

namespace Published.Links.CategoryTheory

universe v u

/-- The reverse `Canon.reverseBraidedCategory C` of a braided category `C` is equal to
`CategoryTheory.reverseBraidedCategory C`, as a braided structure on the monoidal category `C`. -/
theorem reverseBraidedCategory_eq (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] :
    Canon.reverseBraidedCategory C = CategoryTheory.reverseBraidedCategory C :=
  rfl

end Published.Links.CategoryTheory
