import Canon.Lemmas.Links2.Proofs.Category.PivotalStructure

/-!
# The dimensions of a pivotal category through right duals and through left duals

For corresponding pivotal structures on the right duals and on the left duals of a category, the
dimension `Canon.catDim` of an object, which closes its strand on the right, is the official right
dimension.  In a spherical category the side does not matter, so that `Canon.catTrace` and
`Canon.catDim` are also the official left trace and left dimension, the quantum dimension.

## Main results

* `Published2.Links.Category.catDim_eq_rightDim`: the dimensions agree.
* `Published2.Links.Category.catTrace_eq_leftTrace`, `Published2.Links.Category.catDim_eq_leftDim`:
  the traces and the dimensions of a spherical category.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published2.Links.Category

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [P : Canon.PivotalCategory C]

/-- The dimension `Canon.catDim` of an object is the trace `Canon.catTrace` of its identity. -/
theorem catDim_eq_catTrace_id (X : C) : Canon.catDim X = Canon.catTrace (𝟙 X) :=
  congrArg Canon.leftQuantumTrace (Category.id_comp _).symm

variable [LeftRigidCategory C]

/-- For corresponding pivotal structures, the dimension `Canon.catDim` of an object is its official
right dimension. -/
theorem catDim_eq_rightDim (X : C) :
    letI := pivotalEquiv C P
    Canon.catDim X = PivotalCategory.rightDim X :=
  (catDim_eq_catTrace_id X).trans (catTrace_eq_rightTrace (𝟙 X))

/-- In a spherical category, the trace `Canon.catTrace` of an endomorphism is its official left
trace. -/
theorem catTrace_eq_leftTrace [Canon.IsSpherical C] {X : C} (f : X ⟶ X) :
    letI := pivotalEquiv C P
    Canon.catTrace f = PivotalCategory.leftTrace f :=
  (Canon.IsSpherical.trace_eq f).trans (rightCatTrace_eq_leftTrace f)

/-- In a spherical category, the dimension `Canon.catDim` of an object is its official left
dimension, the quantum dimension. -/
theorem catDim_eq_leftDim [Canon.IsSpherical C] (X : C) :
    letI := pivotalEquiv C P
    Canon.catDim X = PivotalCategory.leftDim X :=
  (catDim_eq_catTrace_id X).trans (catTrace_eq_leftTrace (𝟙 X))

end Published2.Links.Category
