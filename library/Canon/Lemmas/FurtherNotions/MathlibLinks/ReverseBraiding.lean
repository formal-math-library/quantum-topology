import Canon.CategoryTheory.Monoidal.Braided.ReverseCategory

/-!
# The reverse of a braided monoidal category is Mathlib's

`CategoryTheory.reverseBraidedCategory` is Mathlib's `CategoryTheory.reverseBraiding`.
-/

namespace CategoryTheory

universe v u

/-- Agreement with Mathlib. The reverse of a braided monoidal category is Mathlib's reverse
braiding. -/
theorem reverseBraidedCategory_eq_reverseBraiding (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] :
    reverseBraidedCategory C = reverseBraiding C :=
  rfl

end CategoryTheory
