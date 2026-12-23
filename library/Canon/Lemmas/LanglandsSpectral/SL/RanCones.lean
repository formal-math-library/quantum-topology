import Canon.LanglandsStatement.SpectralLocalisation
import Canon.Lemmas.LanglandsSpectral.SL.ConeOfFamilies

/-!
# Cones of pullback over a model of the Ran space

Compatible maps of the `W_{X^I}` to a prestack `W₀`, and of the `Maps(X_dR, W) × (X^I)_dR` to a
prestack `Y₀`, give cones of pullbacks and so maps from the constant families to the two families.
They are compatible with evaluation and with forgetting the tuples.

## Main definitions

* `LanglandsSpectral.spreadCone`, `LanglandsSpectral.tuplesCone`: the maps of families.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite DerivedGeometry InfinityCat
open MonoidalCategory CartesianMonoidalCategory SSet LanglandsStatement

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k] (X : Over (Spec (CommRingCat.of k)))
  (W : Prestack k) {W₀ Y₀ : Prestack k}

/-- The pullbacks along compatible maps from the `W_{X^I}`, as a cone. -/
def spreadConeTransformation
    (s : ∀ I : SurjectionIndex.{u}, spreadPrestack X W (ULift.down I).carrier ⟶ W₀)
    (hs : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J),
      spreadDiagonal X W (ULift.down f).toFun ≫ s I = s J) :
    (Functor.const _).obj (Prestack.QCoh W₀ : SSet.{u + 1}) ⟶ spreadSheaves X W where
  app I := Prestack.underlyingPullback (s I)
  naturality I J f := by
    change 𝟙 _ ≫ _ = _ ≫ Prestack.underlyingPullback (spreadDiagonal X W (ULift.down f).toFun)
    rw [Category.id_comp, ← underlyingPullback_comp, hs f]

/-- The pullbacks along compatible maps from the prestacks with tuples, as a cone. -/
def tuplesConeTransformation
    (t : ∀ I : SurjectionIndex.{u}, localSystemsWithTuples X W (ULift.down I).carrier ⟶ Y₀)
    (ht : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J),
      tupleChange X W (ULift.down f).toFun ≫ t I = t J) :
    (Functor.const _).obj (Prestack.QCoh Y₀ : SSet.{u + 1}) ⟶ sheavesWithTuples X W where
  app I := Prestack.underlyingPullback (t I)
  naturality I J f := by
    change 𝟙 _ ≫ _ = _ ≫ Prestack.underlyingPullback (tupleChange X W (ULift.down f).toFun)
    rw [Category.id_comp, ← underlyingPullback_comp, ht f]

variable (s : ∀ I : SurjectionIndex.{u}, spreadPrestack X W (ULift.down I).carrier ⟶ W₀)
  (hs : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J),
    spreadDiagonal X W (ULift.down f).toFun ≫ s I = s J)
  (t : ∀ I : SurjectionIndex.{u}, localSystemsWithTuples X W (ULift.down I).carrier ⟶ Y₀)
  (ht : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J),
    tupleChange X W (ULift.down f).toFun ≫ t I = t J)

/-- The map from the constant family at `W₀` to the family of the `W_{X^I}`. -/
def spreadCone :
    (Prestack.QCoh W₀ : SSet.{u + 1}) ⊗ surjectionBase.{u} ⟶
      restrictionFamily (spreadSheaves X W) :=
  restrictionFamilyCone (spreadConeTransformation X W s hs)

/-- The map from the constant family at `Y₀` to the family of the prestacks with tuples. -/
def tuplesCone :
    (Prestack.QCoh Y₀ : SSet.{u + 1}) ⊗ surjectionBase.{u} ⟶
      restrictionFamily (sheavesWithTuples X W) :=
  restrictionFamilyCone (tuplesConeTransformation X W t ht)

/-- The cones commute with evaluation. -/
theorem spreadCone_evaluationPullback (ev₀ : Y₀ ⟶ W₀)
    (hsq : ∀ I : SurjectionIndex.{u},
      restrictToTuple X W (ULift.down I).carrier ≫ s I = t I ≫ ev₀) :
    spreadCone X W s hs ≫ evaluationPullback X W =
      Prestack.underlyingPullback ev₀ ▷ _ ≫ tuplesCone X W t ht := by
  refine (restrictionFamilyCone_map _ _).trans
    (Eq.trans ?_ (whiskerRight_restrictionFamilyCone _ _).symm)
  congr 1
  ext I : 2
  exact (underlyingPullback_comp _ _).symm.trans
    ((congrArg Prestack.underlyingPullback (hsq I)).trans (underlyingPullback_comp _ _))

/-- The cones commute with forgetting the tuples. -/
theorem tuplesCone_forgetPullback (p₀ : Y₀ ⟶ localSystems X W)
    (htp : ∀ I : SurjectionIndex.{u}, t I ≫ p₀ = forgetTuple X W (ULift.down I).carrier) :
    Prestack.underlyingPullback p₀ ▷ _ ≫ tuplesCone X W t ht = forgetPullback X W := by
  refine (whiskerRight_restrictionFamilyCone _ _).trans ?_
  refine congrArg restrictionFamilyCone ?_
  ext I : 2
  exact (underlyingPullback_comp _ _).symm.trans (congrArg Prestack.underlyingPullback (htp I))

end LanglandsSpectral

end
