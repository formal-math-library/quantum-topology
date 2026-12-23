import Canon.Bridge.Proofs.DrinfeldCategory.Functor
import Canon.Published2.DrinfeldCategory.ClassicalLimit

/-!
# The action on the constant terms of a formal representation

* `Published2.Links.FormalRep.classicalAction_eq_classicalLimit`: in the proofs on Drinfeld's
  category this action is the official classical limit.
-/

open LinearAlgebraicGroup

open scoped Matrix.Norms.L2Operator

namespace Published2.Links.FormalRep

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}

/-- **The action on the constant terms** of a topologically free module of the Lie algebra of a
matrix group is the official classical limit, for every matrix group and every module. -/
theorem classicalAction_eq_classicalLimit (X : TopologicallyFreeLieModule ℂ (lieAlgebra G)) :
    Bridge.FormalRep.classicalAction X = Published2.DrinfeldCategory.classicalLimit X :=
  rfl

end Published2.Links.FormalRep
