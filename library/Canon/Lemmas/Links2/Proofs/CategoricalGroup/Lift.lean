import Canon.Lemmas.Links2.Proofs.CategoricalGroup.Twist

/-!
# Twisted lifts into a categorical group

Let `c` be a homomorphism from a group `G` to the group of isomorphism classes of a categorical
group `C`. The proofs twist a lift of `c` by multiplying its tensorators by a 2-cocycle of `G` with
values in the automorphisms of the unit, on which `G` acts through `c`. Officially one lift is the
twist of another by a class in `H²(G, Aut (𝟙_ C))`.

## Main results

* `Published2.Links.CategoricalGroup.liftCoeff_eq`: the coefficients agree.
* `Published2.Links.CategoricalGroup.isTwist_H2π_iff`: the official twists of `F` by the class of a
  cocycle are the lifts isomorphic to `F` twisted by the cocycle.
-/

universe u

open CategoryTheory CategoryTheory.IsCategoricalGroup MonoidalCategory groupCohomology

namespace Published2.Links.CategoricalGroup

attribute [local instance] commGroupAutUnit groupSkeleton

variable {C : Type u} [Category.{u} C] [MonoidalCategory C] [IsCategoricalGroup C]
  {G : Type u} [Group G] {c : G →* Skeleton C}

/-- The coefficients of the proofs are the official module of the categorical group, on which `G`
acts through `c`. The two are equal by definition. -/
theorem liftCoeff_eq (c : G →* Skeleton C) : liftCoeff c = Rep.res c (unitAutModule C) :=
  rfl

/-- **The official twists of a lift `F` by the class of the cocycle `z` are exactly the lifts that
are isomorphic to `F` twisted by `z`**, as monoidal functors. -/
theorem isTwist_H2π_iff (z : cocycles₂ (liftCoeff c)) (F F' : Lift c) :
    Lift.IsTwist (H2π (liftCoeff c) z) F F' ↔ Nonempty ((twistLift z F).1 ≅ F'.1) :=
  (twistClass_mk_eq_mk_iff z F F').symm.trans LiftClass.mk_eq_mk_iff

/-- A lift twisted by a cocycle is officially its twist by the class of the cocycle. -/
theorem isTwist_twistLift (z : cocycles₂ (liftCoeff c)) (F : Lift c) :
    Lift.IsTwist (H2π (liftCoeff c) z) F (twistLift z F) :=
  (isTwist_H2π_iff z F _).2 ⟨Iso.refl _⟩

end Published2.Links.CategoricalGroup
