import Canon.HandleCalculus.CompletedTensor
import Canon.Lemmas.DeligneProduct.CauchyTensor

/-!
# The tensor of two Cauchy complete categories is the Cauchy completion of their linear tensor

Pure tensors for the tensor homomorphism of a monoidal structure on the Cauchy complete linear
categories make the tensor `C ⊗ D` the Cauchy completion of the linear tensor product of `C` and
`D`, whose objects are the pairs and whose spaces of morphisms are `Hom ⊗ₖ Hom`.
-/

universe u

open CategoryTheory Bicategory TensorProduct

namespace HandleCalculus.CompletedTensor

variable {k : Type u} [Field k] {S : TensorAssociator (TwoVect.{u, u, u + 1} k)}

/-- **The tensor `C ⊗ D` is the completion of the linear tensor product of `C` and `D`**: an
equivalence of linear categories takes the pair `(x, y)` to the pure tensor `x ⊠ y` and `f ⊗ g`
to `f ⊠ g`. -/
theorem CompletedBox.exists_isEquivalence_cauchyCompletion (B : CompletedBox S)
    (C D : TwoVect.{u, u, u + 1} k) :
    ∃ (F : cauchyCompletion k (LinearTensor k (Ob C) (Ob D)) ⥤ Ob (S.tensorObj C D))
      (α : ∀ x y, F.obj ((cauchyCompletion.incl k (LinearTensor k (Ob C) (Ob D))).obj ⟨x, y⟩) ≅
        B.pure x y),
      F.IsEquivalence ∧ F.Additive ∧ F.Linear k ∧
        ∀ {x x' : Ob C} {y y' : Ob D} (f : x ⟶ x') (g : y ⟶ y'),
          F.map ((cauchyCompletion.incl k (LinearTensor k (Ob C) (Ob D))).map
            (f ⊗ₜ[k] g : (⟨x, y⟩ : LinearTensor k (Ob C) (Ob D)) ⟶ ⟨x', y'⟩)) ≫ (α x' y').hom =
              (α x y).hom ≫ B.pureHom f g :=
  TensorCat.isKaroubiDeligneProduct_iff_cauchyCompletion.1 (B.isCompletedProduct C D)

end HandleCalculus.CompletedTensor
