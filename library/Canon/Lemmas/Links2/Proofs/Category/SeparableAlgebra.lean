import Canon.CategoryTheory.Bicategory.Monad.SeparableMonad
import Canon.Other.Proofs.Category.SeparableAlgebra
import Canon.TensorCat.SeparableAlgebra

/-!
# Separable algebra objects: the proofs' version and the official ones

An algebra object of a monoidal category is separable if its multiplication has a section that is a
map of bimodules. The proofs and the official version write the two equations of a map of bimodules
in opposite directions. A monad in a bicategory is an algebra object in the endomorphisms of its
object, and it is separable exactly if that algebra object is.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace Published2.Links.Category

/-- An algebra object of a monoidal category is separable in the sense of the proofs exactly if it
is separable in the official sense. -/
theorem isSeparableAlgebraObject_iff {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C)
    [MonObj A] : Canon.IsSeparableAlgebraObject A ↔ TensorCat.IsSeparableAlgebra A :=
  exists_congr fun _ => and_congr_right fun _ => and_congr eq_comm eq_comm

/-- A monad in a bicategory is separable in the official sense exactly if it is separable in the
sense of the proofs as an algebra object in the endomorphisms of its object. -/
theorem isSeparableAlgebraObject_iff_isSeparableMonad {B : Type u} [Bicategory.{w, v} B] {a : B}
    (p : a ⟶ a) [MonObj p] : Canon.IsSeparableAlgebraObject p ↔ Bicategory.IsSeparableMonad p :=
  exists_congr fun _ => ⟨fun h => ⟨h.2.1, h.2.2, h.1⟩, fun h => ⟨h.2.2, h.1, h.2.1⟩⟩

end Published2.Links.Category
