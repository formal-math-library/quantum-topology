/-
Steps whose duals are steps.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Delooping
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Steps with duals

The objects of a monoidal category are steps between the elements of a monoid. The delooping has
adjoints when the duals of steps are steps in the opposite direction.

* `FurtherProofs.EmergentFermions.StepRelation.HasDuals`: the condition.
-/

universe w v u

open CategoryTheory

namespace FurtherProofs.EmergentFermions

/-- Right duals of steps are steps back. -/
class StepRelation.HasDuals {E : Type u} [Category.{v} E] [MonoidalCategory E] {K : Type w}
    [Monoid K] (R : StepRelation E K) : Prop where
  isStep_dual {k l : K} {X Y : E} [ExactPairing X Y] : R.IsStep k l X → R.IsStep l k Y

end FurtherProofs.EmergentFermions
