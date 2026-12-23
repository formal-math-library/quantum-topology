import Canon.CategoryTheory.Monoidal.AlgebraObject.CoendCrossing
import Canon.Lemmas.Links2.Proofs.Category.CoendAlgebra
import Canon.Other.Proofs.FactorizationHomology.GluingPattern

/-!
# The crossings of the coend algebra: the proofs' version and the official one

The proofs say of an automorphism of `F ⊗ F` that it is the nested, or the linked, crossing of the
coend algebra `F`: on the pairs of components it is a certain braid. The official version constructs
the automorphism with this property where tensoring with each object is a left adjoint. In every
such category the official crossing is the one and only crossing in the sense of the proofs.
-/

open CategoryTheory MonoidalCategory

namespace Published2.Links.Category

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] (F : Canon.CoendAlgebra C)

/-- An automorphism of the square of the coend algebra is a nested crossing in the sense of the
proofs exactly if it is the official nested crossing. -/
theorem isNestedCrossing_iff (N : F.pt ⊗ F.pt ≅ F.pt ⊗ F.pt) :
    Canon.IsNestedCrossing F N ↔ N = (toCoendAlgebra F).nestedCrossing := by
  have key : ∀ (V W : C) [HasRightDual V] [HasRightDual W],
      (F.ι W ⊗ₘ F.ι V) ≫ (toCoendAlgebra F).nestedCrossing.hom =
        (Canon.nestedComponent V W).hom ≫ (F.ι V ⊗ₘ F.ι W) := fun V W _ _ =>
    (toCoendAlgebra F).ι_descBraid _ BraidedCategory.isNaturalBraid_nestedBraid W V
  refine ⟨fun h => Iso.ext ((toCoendAlgebra F).tensor_hom_ext fun V W _ _ => ?_), ?_⟩
  · exact (h V W).trans (key V W).symm
  · rintro rfl
    exact fun V W _ _ => key V W

/-- An automorphism of the square of the coend algebra is a linked crossing in the sense of the
proofs exactly if it is the official linked crossing. -/
theorem isLinkedCrossing_iff (L : F.pt ⊗ F.pt ≅ F.pt ⊗ F.pt) :
    Canon.IsLinkedCrossing F L ↔ L = (toCoendAlgebra F).linkedCrossing := by
  have key : ∀ (V W : C) [HasRightDual V] [HasRightDual W],
      (F.ι W ⊗ₘ F.ι V) ≫ (toCoendAlgebra F).linkedCrossing.hom =
        (Canon.linkedComponent V W).hom ≫ (F.ι V ⊗ₘ F.ι W) := fun V W _ _ =>
    (toCoendAlgebra F).ι_descBraid _ BraidedCategory.isNaturalBraid_linkedBraid W V
  refine ⟨fun h => Iso.ext ((toCoendAlgebra F).tensor_hom_ext fun V W _ _ => ?_), ?_⟩
  · exact (h V W).trans (key V W).symm
  · rintro rfl
    exact fun V W _ _ => key V W

end Published2.Links.Category
