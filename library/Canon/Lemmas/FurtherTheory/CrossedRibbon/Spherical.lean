import Canon.Lemmas.TensorCat.GCrossed.TwistDual

/-!
# Ribbon crossed categories are spherical

* `FurtherTheory.CrossedRibbon.coevaluation_braiding_dualTwist`: the crossed braiding and the
  twist carry one coevaluation of an object to the other.
* `FurtherTheory.CrossedRibbon.isSpherical`: the two traces of a ribbon crossed category agree.
-/

universe w w' v u

namespace FurtherTheory.CrossedRibbon

open CategoryTheory MonoidalCategory TensorCat

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]

attribute [local instance] PivotalCategoryB.leftDualPairing

/-- **The crossed braiding and the twist carry one coevaluation of an object to the other.** -/
theorem coevaluation_braiding_dualTwist (S : BraidedGCrossed k G C) (g : G)
    (hF : IsPivotalFunctor (S.action.F g)) {X : C} (hX : S.grading.component g X)
    (hY : S.grading.component g⁻¹ ((S.action.F g).obj (Xᘁ : C))) :
    η_ X (Xᘁ : C) ≫ (S.braiding g X hX (Xᘁ : C)).hom ≫ S.dualTwist g X hY ▷ X =
      η_ (Xᘁ : C) X :=
  coevaluation_braiding_twist S g hF hX hY

/-- **A ribbon crossed category is spherical.** -/
theorem isSpherical {S : BraidedGCrossed k G C} (hS : S.IsGRibbon) : IsSpherical C :=
  hS.isSpherical

end FurtherTheory.CrossedRibbon
