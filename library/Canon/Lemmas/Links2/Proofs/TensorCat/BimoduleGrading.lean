/-
The grading of the bimodules over an algebra of degree one.
-/
import Canon.Lemmas.Bimod.Grading
import Canon.Published2.BimoduleGrading

/-!
# The grading of the bimodules over an algebra of degree one

The proofs grade the category of bimodules over an algebra of degree one by the degrees of the
underlying objects. This is the official grading.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

namespace Published2.Links.BimoduleGrading

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The grading of the bimodules in the proofs is the official one, for every algebra of degree one
in a graded category. The proofs also ask that the idempotent maps of bimodules split, which they
do. -/
theorem grading_eq (γ : Grading G C) (A : Mon C) (hA : γ.component 1 A.X)
    [IsIdempotentComplete (BimodCatB A)] :
    BimodCatB.grading γ A hA = Published2.BimoduleGrading.grading γ A hA :=
  rfl

end Published2.Links.BimoduleGrading
