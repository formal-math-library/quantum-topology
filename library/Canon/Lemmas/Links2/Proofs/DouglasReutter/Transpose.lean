/-
Bends and transposes of 1-morphisms in the proofs about the Douglas–Reutter invariant.
-/
import Canon.Lemmas.DouglasReutter.Reorder.DualObject
import Canon.Published2.PivotalTwoCategory.Transpose

/-!
# Bends and transposes

The proofs that reorder the vertices of a triangulation bend words of 1-morphisms with the fold of a
dual object and pass to dual objects.  These are the official evaluation, bend and transposition in
a pivotal 2-category, for all objects.

## Main statements

* `Published2.Links.DouglasReutter.dualFold_eq`: the fold is the evaluation, as a word.
* `Published2.Links.DouglasReutter.bendRFunctor_eq`, `dualBendR_eq`: the bends to the right.
* `Published2.Links.DouglasReutter.dualHom_eq`: the transposition.
-/

noncomputable section

namespace Published2.Links.DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal _root_.DouglasReutter.Reorder
open Published2.PivotalTwoCategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (S : Pivotal P)

/-- **Evaluations.**  The fold of a dual object of the proofs is the word with the single letter
`X# ⊠ X ⟶ I`, the official evaluation of `X`, for every object `X`. -/
theorem dualFold_eq (X : B) :
    dualFold S X = Word.letter (a := [S.dualObj X, X]) (c := []) (evaluation S X) :=
  rfl

/-- The 1-morphism of that word is the official evaluation. -/
theorem eval_dualFold (X : B) : HEq (dualFold S X).eval (evaluation S X) :=
  eval_dualFold_heq S X

/-- **Bends to the right** of the 1-morphisms from a product of objects into a dual object are the
official ones, for all lists `l` of objects and all objects `X`. -/
theorem bendRFunctor_eq (l : List B) (X : B) :
    bendRFunctor S l X = bendRight S (M.tensorList l) X :=
  rfl

/-- **Bends to the right** of the 1-morphisms between two dual objects are the official ones. -/
theorem dualBendR_eq (A X : B) : dualBendR S A X = bendRight S (S.dualObj X) A :=
  rfl

/-- **Transposes.**  The equivalence of the proofs between the 1-morphisms `A ⟶ X` and `X# ⟶ A#` is
the official transposition, for all objects `A` and `X`. -/
theorem dualHom_eq (A X : B) : dualHom S A X = transpose S A X :=
  rfl

end Published2.Links.DouglasReutter
