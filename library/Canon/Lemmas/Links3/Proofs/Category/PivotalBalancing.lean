import Canon.Bridge.Proofs.TensorCat.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Pivotal.Balancing
import Canon.TensorCat.PivotalTwist

/-!
# The balancing of a braided pivotal category

In a braided category with a pivotal structure `ψ`, some proofs use the automorphisms
`Canon.pivotalBalancing X` of the objects `X`: the isomorphism `ψ_X` of `X` with its double dual,
followed by the inverse of the Drinfeld morphism. They are the components of the official twist
`TensorCat.pivotalTwist` of `ψ`.

## Main results

* `Published3.Links.pivotalTwist_app_eq_pivotalBalancing`: for the pivotal structures of the proofs.
* `Published3.Links.pivotalBalancing_toOther`: for the official pivotal structures.
-/

open CategoryTheory

namespace Published3.Links

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The balancing isomorphism at an object is the component of the official twist. -/
theorem pivotalTwist_app_eq_pivotalBalancing [Canon.PivotalCategory C] (X : C) :
    (TensorCat.pivotalTwist C Canon.PivotalCategory.pivotalIso
      Canon.PivotalCategory.pivotalIso_naturality).app X = Canon.pivotalBalancing X :=
  Iso.ext rfl

/-- For an official pivotal structure the balancing isomorphism at an object is the component of the
official twist. -/
theorem pivotalBalancing_toOther [PivotalCategoryB C] (X : C) :
    letI := PivotalCategoryB.toOther C
    Canon.pivotalBalancing X = (TensorCat.pivotalTwist C PivotalCategoryB.pivotalIso
      PivotalCategoryB.pivotalIso_naturality).app X :=
  Iso.ext rfl

end Published3.Links
