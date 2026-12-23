import Canon.CategoryTheory.Monoidal.AlgebraObject.CoendAlgebra
import Canon.Other.Proofs.Category.CoendAlgebra

/-!
# The coend algebra: the proofs' version and the official one

Both versions describe the coend of the objects `Vᘁ ⊗ V` of a braided category, with the product
in which the dual of the second object crosses over the first pair. The proofs bundle the algebra
laws in a monoid object, the official version lists them. The two structures correspond one to one,
with the same object, the same maps `Vᘁ ⊗ V ⟶ F`, the same product and the same unit.
-/

open CategoryTheory MonoidalCategory

namespace Published2.Links.Category

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A coend algebra of the proofs is an official coend algebra, with the same object, maps, product
and unit. -/
def toCoendAlgebra (F : Canon.CoendAlgebra C) : BraidedCategory.CoendAlgebra C where
  X := F.pt
  ι := F.ι
  universal M g hg := F.isUniversal ⟨M, g, fun f => (hg _ _ f).symm⟩
  dinatural _ _ _ _ f := (F.dinatural f).symm
  mul := F.monObj.mul
  tensor_ext := F.tensor_hom_ext _ _
  mul_ι := F.mul_ι
  one := F.monObj.one
  one_eq := F.one_ι
  one_mul := F.monObj.one_mul
  mul_one := F.monObj.mul_one
  mul_assoc := F.monObj.mul_assoc

/-- The coend algebras of the proofs correspond one to one to the official ones, with the same
object, maps, product and unit. -/
def coendAlgebraEquiv : Canon.CoendAlgebra C ≃ BraidedCategory.CoendAlgebra C where
  toFun := toCoendAlgebra
  invFun F :=
    { pt := F.X
      ι := F.ι
      dinatural := fun f => (F.dinatural _ _ f).symm
      isUniversal := fun d => F.universal d.pt d.ι fun _ _ _ _ f => (d.dinatural f).symm
      tensor_hom_ext := fun _ _ => F.tensor_ext
      monObj :=
        { one := F.one
          mul := F.mul
          one_mul := F.one_mul
          mul_one := F.mul_one
          mul_assoc := F.mul_assoc }
      mul_ι := F.mul_ι
      one_ι := F.one_eq }

end Published2.Links.Category
