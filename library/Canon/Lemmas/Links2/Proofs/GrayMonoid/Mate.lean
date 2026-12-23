import Canon.Lemmas.Bicategory.Semistrict.Word.Fold
import Canon.Published2.GrayMonoid.Mate

/-!
# The words of the mates in a pivotal 2-category

The words `leftMateWord f` and `rightMateWord f` of a 1-morphism `f` of a pivotal 2-category have
the left and the right mate of `f` as their 1-morphisms.

## Main results

* `Published2.Links.GrayMonoid.eval_leftMateWord`
* `Published2.Links.GrayMonoid.eval_rightMateWord`
-/

universe w v u

open CategoryTheory Bicategory SemistrictMonoidal

namespace Published2.Links.GrayMonoid

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (S : SemistrictMonoidal.Pivotal P) {A X : B}

/-- The 1-morphism of the word `SemistrictMonoidal.Pivotal.leftMateWord` of `f` is the left mate
`Published2.GrayMonoid.leftMate` of `f`. -/
theorem eval_leftMateWord (f : A ⟶ X) :
    (S.leftMateWord f).eval = (Published2.GrayMonoid.leftMate S A X).obj f :=
  S.eval_leftMateWord f

/-- The 1-morphism of the word `SemistrictMonoidal.Pivotal.rightMateWord` of `f` is the right mate
`Published2.GrayMonoid.rightMate` of `f`. -/
theorem eval_rightMateWord (f : A ⟶ X) :
    (S.rightMateWord f).eval = (Published2.GrayMonoid.rightMate S A X).obj f :=
  S.eval_rightMateWord f

end Published2.Links.GrayMonoid
