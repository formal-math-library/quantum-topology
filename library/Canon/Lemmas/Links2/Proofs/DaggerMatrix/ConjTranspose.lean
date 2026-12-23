import Canon.Lemmas.CategoryTheory.MatMonoidal.Dagger
import Canon.Lemmas.CategoryTheory.MatShift
import Canon.Published3.TensorCat.MatDagger

/-!
# The conjugate transpose

The additive envelope of a complex linear category with a dagger has matrices of morphisms as
morphisms.  The proofs (`CategoryTheory.Mat_.daggerCategory`) and the official definition
(`Published3.matDagger`) give it the same dagger, the conjugate transpose.  Its linear structure, in
which a scalar multiplies every entry, has two names.

## Main results

* `Published2.Links.DaggerMatrix.matCompletionLinear_eq`: the linear structures are equal.
* `Published2.Links.DaggerMatrix.daggerCategory_eq`: the daggers are equal.
-/

open CategoryTheory TensorCat

namespace Published2.Links.DaggerMatrix

universe v u

/-- The two linear structures of the additive envelope are equal. -/
theorem matCompletionLinear_eq (k : Type*) [CommRing k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] : matCompletionLinear k C = Mat_.entrywiseLinear k :=
  rfl

/-- **The conjugate transpose.** The two daggers of the additive envelope are equal. -/
theorem daggerCategory_eq (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [DaggerCategory C] :
    (Mat_.daggerCategory : @DaggerCategory (Mat_ C) _ _ (matCompletionLinear ℂ C)) =
      Published3.matDagger C :=
  rfl

end Published2.Links.DaggerMatrix
