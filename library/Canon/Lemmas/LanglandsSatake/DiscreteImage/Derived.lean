import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveDerivedExact
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.ExactTensor
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction
import Canon.Lemmas.LanglandsSatake.DiscreteImage.Pushforward
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# The direct image along a map of discrete sets of rational points

For a map `f : ∐_A Spec k ⟶ ∐_B Spec k` the direct image of D-modules is the pushforward, applied
termwise: it keeps a module in degree zero, with fibre at `b` the product of the fibres over `b`.

## Main results

* `LanglandsSatake.DiscreteImage.directImageDiscreteIso`
* `LanglandsSatake.DiscreteImage.directImageSingleIso`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
  ClassicalLanglands

namespace LanglandsSatake.DiscreteImage

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {A B : Type u}
  (f : discretePoints k A ⟶ discretePoints k B)
  [Smooth (discretePoints k A).hom] [Smooth (discretePoints k B).hom]

omit [CharZero k] [Smooth (discretePoints k A).hom] [Smooth (discretePoints k B).hom] in
/-- Modules over `f⁻¹D_B` and `D_A`-modules agree, so pushing either forward is exact. -/
theorem preservesFiniteColimits_pushforwardModules :
    PreservesFiniteColimits (pushforwardModules f) := by
  let a := pushforwardIsoAdjunction (discreteGermsIso f)
  let b := pushforwardIsoAdjunction (discreteGermsIso f).symm
  let R := SheafOfModules.pushforward.{u}
    (F := 𝟭 (Opens (discretePoints k A).left.toTopCat))
    (J := Opens.grothendieckTopology (discretePoints k A).left.toTopCat)
    (K := Opens.grothendieckTopology (discretePoints k A).left.toTopCat)
    (R := inverseImageRing f.left.base (differentialOperatorSheaf (discretePoints k B)).obj)
    (discreteGermsIso f).hom
  have : IsIso a.unit := isIso_unit_pushforwardIsoAdjunction _
  have : PreservesColimitsOfSize.{0, 0} R := a.leftAdjoint_preservesColimits
  have : PreservesFiniteColimits R := PreservesColimitsOfSize.preservesFiniteColimits _
  have := preservesFiniteColimits_discretePushforward f
  have := comp_preservesFiniteColimits R (discretePushforward f)
  exact preservesFiniteColimits_of_natIso
    (Functor.isoWhiskerLeft R (germPushforwardIso f).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (asIso a.unit).symm _ ≪≫ Functor.leftUnitor _)

omit [CharZero k] [Smooth (discretePoints k A).hom] [Smooth (discretePoints k B).hom] in
/-- The pushforward of modules over `f⁻¹D_B` keeps finite limits. -/
theorem preservesFiniteLimits_pushforwardModules :
    PreservesFiniteLimits (pushforwardModules f) :=
  have : (PresheafOfModules.pushforward.{u} (operatorsToPushforward f).hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top _)
  have : PreservesLimitsOfSize.{0, 0} (pushforwardModules f) :=
    (SheafOfModules.pullbackPushforwardAdjunction (operatorsToPushforward f)).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits _

/-- Tensoring with the transfer bimodule keeps finite limits. -/
theorem preservesFiniteLimits_sheafTensor :
    PreservesFiniteLimits (transferBimoduleLeft f).sheafTensorOnSheaves :=
  have : PreservesLimitsOfSize.{0, 0} (toDiscreteGermModules f) :=
    (pushforwardIsoAdjunction (discreteGermsIso f)).rightAdjoint_preservesLimits
  have : PreservesFiniteLimits (toDiscreteGermModules f) :=
    PreservesLimitsOfSize.preservesFiniteLimits _
  preservesFiniteLimits_of_natIso (discreteSheafTensorIso f).symm

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf (discretePoints k A)))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf (discretePoints k B)))]

/-- **The direct image along a map of discrete sets of rational points is the pushforward.** -/
def directImageDiscreteIso :
    directImage.{w, w', u} f ≅ (discretePushforward f).mapDerivedCategory :=
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (inverseImageRing f.left.base
      (differentialOperatorSheaf (discretePoints k B)).obj))
  haveI := isLeftAdjoint_Qh_sheafOfModules
    (inverseImageRing f.left.base (differentialOperatorSheaf (discretePoints k B)).obj)
  haveI := SheafOfModules.isGrothendieckAbelian
    (inverseImageRing f.left.base (differentialOperatorSheaf (discretePoints k B)).obj)
  haveI : (pushforwardModules f).Additive := ⟨rfl⟩
  haveI : ((transferBimoduleLeft f).sheafTensorOnSheaves ⋙ pushforwardModules f).Additive :=
    inferInstance
  haveI := preservesFiniteLimits_pushforwardModules f
  haveI := preservesFiniteColimits_pushforwardModules f
  haveI := preservesFiniteLimits_sheafTensor f
  haveI : PreservesColimitsOfSize.{0, 0} (transferBimoduleLeft f).sheafTensorOnSheaves :=
    (transferBimoduleLeft f).sheafTensorAdjunction.leftAdjoint_preservesColimits
  haveI : PreservesFiniteColimits (transferBimoduleLeft f).sheafTensorOnSheaves :=
    PreservesColimitsOfSize.preservesFiniteColimits _
  haveI : (discretePushforward f).Additive := ⟨rfl⟩
  haveI := preservesFiniteLimits_discretePushforward f
  haveI := preservesFiniteColimits_discretePushforward f
  let e := DerivedCategory.kInjectiveDerivedIsoOfExact (pushforwardModules f) fun K => by
    obtain ⟨I, η, h⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u}
      (SheafOfModules.{u} (inverseImageRing f.left.base
        (differentialOperatorSheaf (discretePoints k B)).obj))
    exact ⟨I.obj K, η.app K, (h K).2.2.1, (h K).2.1⟩
  Functor.isoWhiskerRight (RelativeBimodule.derivedTensorIsoOfExact (constantsHom _)
      (transferBimoduleLeft f)) _ ≪≫
    Functor.isoWhiskerLeft _ e.symm ≪≫ (Functor.mapDerivedComp _ _).symm ≪≫
      NatIso.mapDerived (tensorPushforwardIso f)

/-- **A module has its pushforward, in degree zero, as direct image.** -/
def directImageSingleIso :
    DerivedCategory.singleFunctor _ 0 ⋙ directImage.{w, w', u} f ≅
      discretePushforward f ⋙ DerivedCategory.singleFunctor _ 0 :=
  Functor.isoWhiskerLeft _ (directImageDiscreteIso f) ≪≫
    (discretePushforward f).mapDerivedCategorySingleFunctor 0

end LanglandsSatake.DiscreteImage
