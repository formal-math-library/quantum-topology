import Canon.Other.Proofs.Lemmas.Algebra.LagrangianRelation
import Canon.Published3.LinearAlgebra.RelationForm

/-!
# The form of linear relations

`Canon.relationForm ω ω'` is the form `-ω ⊕ ω'` on the product of two real vector spaces. It is the
official form `Published3.relationForm`, which is defined over every commutative ring.
-/

namespace Published3.Links.RelationForm

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- **The form of linear relations.** The two forms on a product of real vector spaces are equal. -/
theorem relationForm_eq (ω : LinearMap.BilinForm ℝ V) (ω' : LinearMap.BilinForm ℝ W) :
    Canon.relationForm ω ω' = Published3.relationForm ω ω' := rfl

end Published3.Links.RelationForm
