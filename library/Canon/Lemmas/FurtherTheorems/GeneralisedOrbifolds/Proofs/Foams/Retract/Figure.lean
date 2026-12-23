/-
Figures coloured by pairs of an object and a retract of it.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Retract.Category

/-!
# Figures coloured by pairs of an object and a retract of it

A figure coloured by pairs of an object and a retract of it is two figures on the same ribbons and
coupons.  They have the same values when the small coupons are the big ones between the retracts,
and every ribbon with two different colours ends at a coupon whose big colour is the small one
extended by zero.  The second condition is stated for sets of points, which is how it passes to
glued and cut manifolds.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.RetractPair.differing`: the points of the ribbons with two
  different colours.
* `FurtherTheorems.GeneralisedOrbifolds.RetractPair.IsRecoloured`: the conditions.
-/

open CategoryTheory Set

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds.RetractPair

variable {C : Type u} [Category.{v} C] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- The points of the ribbons whose two colours differ. -/
def differing (F : RibbonGraphB.ManifoldFigure (RetractPair C) I M) : Set M :=
  {x | ∃ z ∈ F.1, z.1 = x ∧ ¬ IsIso z.2.2.2.retract.i}

/-- The small coupons are the big ones between the retracts, and every choice that does not jump
along the ribbons with two different colours is the chosen one when it is so at the coupons whose
big colour is the extended small one. -/
structure IsRecoloured (F : RibbonGraphB.ManifoldFigure (RetractPair C) I M) : Prop where
  isCut : ∀ w ∈ F.2, IsCut w.2.hom
  eq_true : ∀ b : M → Bool, ContinuousOn b (differing F) →
    (∀ w ∈ F.2, IsExtended w.2.hom → ∀ q, w.1 q ∈ differing F → b (w.1 q) = true) →
      ∀ x ∈ differing F, b x = true

end FurtherTheorems.GeneralisedOrbifolds.RetractPair

end
