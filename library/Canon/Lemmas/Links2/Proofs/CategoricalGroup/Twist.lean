/-
Twisting a lift into a categorical group by a cocycle is the official twist by its class.
-/
import Canon.Lemmas.CategoricalGroup.Lifts

/-!
# Twists of lifts into a categorical group

For a homomorphism `c` from a group `G` to the group of isomorphism classes of a categorical group
`C`, the proofs twist the classes of lifts of `c` by 2-cocycles of `G` with values in `Aut (𝟙_ C)`.
The official notion is the relation that one lift is the twist of another by a class of degree two.

## Main results

* `Published2.Links.CategoricalGroup.twistClass_mk_eq_mk_iff`
* `Published2.Links.CategoricalGroup.twistClass_eq_iff_exists_isTwist`
-/

universe u

open CategoryTheory CategoryTheory.IsCategoricalGroup MonoidalCategory groupCohomology

namespace Published2.Links.CategoricalGroup

attribute [local instance] commGroupAutUnit groupSkeleton

variable {C : Type u} [Category.{u} C] [MonoidalCategory C] [IsCategoricalGroup C]
  {G : Type u} [Group G] {c : G →* Skeleton C}

/-- **Twisting the class of a lift by a cocycle is the official twist by the class of the
cocycle**: the class of `F` twisted by the 2-cocycle `z` is the class of `F'` exactly when `F'` is
the twist of `F` by the class of `z` in `H²(G, Aut (𝟙_ C))`. This holds for all lifts and all
cocycles. -/
theorem twistClass_mk_eq_mk_iff (z : cocycles₂ (liftCoeff c)) (F F' : Lift c) :
    twistClass z (LiftClass.mk F) = LiftClass.mk F' ↔
      Lift.IsTwist (H2π (liftCoeff c) z) F F' := by
  rw [isTwist_iff, twistByClass_H2π]

/-- Twisting by cocycles, as a relation between classes of lifts, is the official relation of twist
between representatives. -/
theorem twistClass_eq_iff_exists_isTwist (z : cocycles₂ (liftCoeff c)) (q q' : LiftClass c) :
    twistClass z q = q' ↔
      ∃ F F' : Lift c, LiftClass.mk F = q ∧ LiftClass.mk F' = q' ∧
        Lift.IsTwist (H2π (liftCoeff c) z) F F' := by
  constructor
  · induction q using _root_.Quotient.inductionOn with
    | h F =>
      induction q' using _root_.Quotient.inductionOn with
      | h F' => exact fun h => ⟨F, F', rfl, rfl, (twistClass_mk_eq_mk_iff z F F').1 h⟩
  · rintro ⟨F, F', rfl, rfl, h⟩
    exact (twistClass_mk_eq_mk_iff z F F').2 h

end Published2.Links.CategoricalGroup
