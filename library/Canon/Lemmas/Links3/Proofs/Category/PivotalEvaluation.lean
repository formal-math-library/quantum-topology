import Canon.Lemmas.SharedLemmasB.Proofs.Spherical
import Canon.Other.Proofs.Category.PartialTrace
import Canon.Published3.TensorCat.PivotalDuality

/-!
# The evaluation of a pivotal category on the other side

A pivotal structure turns the dual `Xᘁ` of an object into a dual on the other side. The evaluation
`X ⊗ Xᘁ ⟶ 𝟙` and the coevaluation `𝟙 ⟶ Xᘁ ⊗ X` of `Canon.PivotalCategory` are the official ones
for the corresponding pivotal structure.

## Main results

* `Published3.Links.PivotalEvaluation.pivotalEvaluation_eq`
* `Published3.Links.PivotalEvaluation.pivotalCoevaluation_eq`
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.PivotalEvaluation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (P : Canon.PivotalCategory C) (X : C)

/-- **The evaluations `X ⊗ Xᘁ ⟶ 𝟙` agree**, for pivotal structures with the same isomorphisms
`X ≅ Xᘁᘁ`. -/
theorem pivotalEvaluation_eq :
    letI := (SharedLemmasB.Spherical.pivotalEquiv C).symm P
    Canon.pivotalEvaluation X = rightEvaluation X :=
  rfl

/-- **The coevaluations `𝟙 ⟶ Xᘁ ⊗ X` agree**, for pivotal structures with the same isomorphisms
`X ≅ Xᘁᘁ`. -/
theorem pivotalCoevaluation_eq :
    letI := (SharedLemmasB.Spherical.pivotalEquiv C).symm P
    Canon.pivotalCoevaluation X = rightCoevaluation X :=
  rfl

end Published3.Links.PivotalEvaluation
