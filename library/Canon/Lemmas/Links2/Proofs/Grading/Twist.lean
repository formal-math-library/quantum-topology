import Canon.Lemmas.GaloisPresentation.Character
import Canon.Published.TensorCategory.IdentityAut

/-!
# The twist of a graded category by a character

For a linear monoidal category graded by a finite group, `TensorCat.Grading.twistAt` multiplies the
homogeneous part of degree `a` of an object by the value at `a` of a character. It is the component
at this object of the tensor automorphism `Published.TensorCategory.characterAut` of the identity
functor.

## Main statements

* `Published2.Links.GradingTwist.twistAt_eq_characterAut`
-/

universe w v u t

open CategoryTheory Published.TensorCategory

namespace Published2.Links.GradingTwist

variable {k : Type w} [Field k] {Z : Type t} [Group Z] [Fintype Z] [DecidableEq Z] {E : Type u}
  [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]

/-- The endomorphisms `TensorCat.Grading.twistAt` and `Published.TensorCategory.characterEnd` of an
object are equal. Here the tensor product need not be bilinear. -/
theorem twistAt_eq_characterEnd (γ : TensorCat.Grading Z E) (χ : Z →* kˣ) (X : E) :
    γ.twistAt χ X = characterEnd γ χ X :=
  hom_ext_of_component γ fun a P p hP => by
    rw [comp_characterEnd γ χ p hP]
    refine (TensorCat.twist_comm (γ.twist χ) p).symm.trans ?_
    rw [γ.twist_app_of_mem χ hP, Linear.smul_comp]
    exact congrArg _ (Category.id_comp p)

/-- **The twist by a character.** For every grading `γ` by a finite group `Z`, every character `χ`
of `Z` and every object `X`, the endomorphism `γ.twistAt χ X` of `X` is the component at `X` of the
tensor automorphism of the identity functor which the official construction assigns to `χ`. -/
theorem twistAt_eq_characterAut [MonoidalPreadditive E] [MonoidalLinear k E]
    (γ : TensorCat.Grading Z E) (χ : Z →* kˣ) (X : E) :
    γ.twistAt χ X = (identityAutApp (characterAut γ χ) X).hom :=
  twistAt_eq_characterEnd γ χ X

end Published2.Links.GradingTwist
