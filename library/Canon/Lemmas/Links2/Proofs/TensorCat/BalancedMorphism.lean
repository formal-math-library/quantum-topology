/-
Balanced morphisms out of a tensor product of two modules.
-/
import Canon.Lemmas.TensorCat.Gauging.CrossedDescent
import Canon.Published2.RelativeTensor

/-!
# Balanced morphisms

In a braided monoidal category `TensorCat.Gauging.IsBalanced` says that a morphism out of `M ⊗ N`
does not distinguish two morphisms `M ⊗ A ⟶ M` and `N ⊗ A ⟶ N`.  Officially, in
`Published2.RelativeTensor.IsBalanced`, these are the actions of an algebra `A` on two right
modules.
-/

open CategoryTheory MonoidalCategory

namespace Published2.Links.TensorCat

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] {A : C} [MonObj A]

/-- **Balanced morphisms.**  For two right modules over an algebra, a morphism out of the product of
the underlying objects is balanced for the two actions exactly when it is officially balanced. -/
theorem isBalanced_iff (M N : _root_.TensorCat.RightMod A) {Z : C} (f : M.X ⊗ N.X ⟶ Z) :
    _root_.TensorCat.Gauging.IsBalanced M.act N.act f ↔ RelativeTensor.IsBalanced M N f :=
  Iff.rfl

end Published2.Links.TensorCat
