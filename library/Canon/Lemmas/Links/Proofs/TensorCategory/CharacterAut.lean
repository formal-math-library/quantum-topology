import Canon.Lemmas.TensorCat.UniversalGrading.IdentityAut
import Canon.Published.TensorCategory.IdentityAut

/-!
# The automorphism of the identity functor that belongs to a character

Let `γ` be a grading of a linear monoidal category by a group and `χ` a character of the group. The
endomorphism `TensorCat.Grading.characterScalar` of an object multiplies the summands of degree `u`
by `χ u`. It is the component at this object of the tensor automorphism
`Published.TensorCategory.characterAut` of the identity functor.

## Main results

* `Published.Links.CharacterAut.identityAutApp_characterAut`: the components of the automorphism.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace Published.Links.CharacterAut

universe w w' v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {G : Type w'} [Group G] (γ : Grading G C) (χ : G →* kˣ)

/-- The endomorphisms `TensorCat.Grading.characterScalar` and
`Published.TensorCategory.characterEnd` of an object are equal. Here the tensor product need not be
bilinear. -/
theorem characterScalar_eq (X : C) :
    γ.characterScalar χ X = TensorCategory.characterEnd γ χ X :=
  TensorCategory.hom_ext_of_component γ fun a P p hP ↦ by
    rw [γ.comp_characterScalar χ hP, TensorCategory.comp_characterEnd γ χ p hP]

/-- **The automorphism of a character.** For each object `X` the component at `X` of the tensor
automorphism `Published.TensorCategory.characterAut γ χ` of the identity functor is the endomorphism
`TensorCat.Grading.characterScalar γ χ X`. -/
theorem identityAutApp_characterAut [MonoidalPreadditive C] [MonoidalLinear k C] (X : C) :
    (TensorCategory.identityAutApp (TensorCategory.characterAut γ χ) X).hom =
      γ.characterScalar χ X :=
  (characterScalar_eq γ χ X).symm

/-- The inverse component at `X` is the endomorphism of the inverse character. -/
theorem identityAutApp_characterAut_inv [MonoidalPreadditive C] [MonoidalLinear k C] (X : C) :
    (TensorCategory.identityAutApp (TensorCategory.characterAut γ χ) X).inv =
      γ.characterScalar χ⁻¹ X :=
  (characterScalar_eq γ χ⁻¹ X).symm

/-- A tensor automorphism of the identity functor with the components
`TensorCat.Grading.characterScalar` is `Published.TensorCategory.characterAut`. -/
theorem eq_characterAut_iff [MonoidalPreadditive C] [MonoidalLinear k C]
    (ψ : Aut (LaxMonoidalFunctor.of (𝟭 C))) :
    ψ = TensorCategory.characterAut γ χ ↔ ∀ X, ψ.hom.hom.app X = γ.characterScalar χ X := by
  refine ⟨?_, fun h ↦ TensorCategory.identityAut_ext fun X ↦ ?_⟩
  · rintro rfl X
    exact identityAutApp_characterAut γ χ X
  · exact (h X).trans (identityAutApp_characterAut γ χ X).symm

end Published.Links.CharacterAut
