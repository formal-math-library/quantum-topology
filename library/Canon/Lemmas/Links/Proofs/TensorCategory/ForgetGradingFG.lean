import Canon.Lemmas.TensorCat.VecG.SVecBridge
import Canon.Published.TensorCategory.ForgetGrading

/-!
# The forgetful functor of super vector spaces

The functor that forgets the grading of a finite-dimensional graded vector space is written twice:
for every group and every cocycle as `Published.TensorCategory.forgetGrading`, and for `ℤ/2` and the
complex numbers, where graded vector spaces are super vector spaces, as
`TensorCat.VecG.toFGModuleCat`. The second one is the case `ℤ/2` of the first.
-/

open CategoryTheory groupCohomology

namespace Published.Links.ForgetGradingFG

/-- For the group `ℤ/2` and the complex numbers, the functor
`Published.TensorCategory.forgetGrading` that forgets the grading is
`TensorCat.VecG.toFGModuleCat`. -/
theorem toFGModuleCat_eq (ω : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ) :
    TensorCat.VecG.toFGModuleCat ω = TensorCategory.forgetGrading ℂ ω :=
  rfl

end Published.Links.ForgetGradingFG
