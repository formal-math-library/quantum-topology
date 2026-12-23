import Canon.Bridge.Proofs.TensorCat.Pivotal
import Canon.Other.Proofs.Lemmas.Category.FGModuleCat.Pivotal
import Canon.Published3.TensorCat.VectorSpacePivotal

/-!
# The pivotal structure of finite-dimensional vector spaces

Some proofs use the pivotal structure `Canon.FGModuleCatPivotal.pivotal` of the category of
finite-dimensional vector spaces over a field. It is the official one,
`Published3.vectorSpacePivotal`: both identify a space with its double dual by evaluation.

## Main results

* `Published3.Links.toOther_vectorSpacePivotal`: the two pivotal structures are equal.
-/

open CategoryTheory

namespace Published3.Links

universe u

/-- The pivotal structure of the finite-dimensional vector spaces that the proofs use is the
official one. -/
theorem toOther_vectorSpacePivotal (k : Type u) [Field k] :
    letI := vectorSpacePivotal k
    PivotalCategoryB.toOther (FGModuleCat.{u} k) = Canon.FGModuleCatPivotal.pivotal k :=
  PivotalCategoryB.other_ext fun _ => rfl

end Published3.Links
