/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Comparison
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Exact
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.ModuleEquivalence
import Canon.Lemmas.LanglandsSatake.DerivedCategory.RightAdjointDegreeZero
import Canon.Lemmas.LanglandsSatake.DerivedCategory.SingleIsoOfMinus

/-!
# The right adjoint of a closed pushforward on the parts of constant dimensions

The pushforward of D-modules along a closed immersion `s` is fully faithful, with right adjoint
`K ↦ Hom(D_{W←V}, s⁻¹K)`.  Where the dimensions of `V` and `W` are `a` and `b` this right adjoint
is the cohomology in degree `a - b` of the derived inverse image, naturally in all modules.

## Main definitions

* `LanglandsSatake.closedPushforwardAdjunction`

## Main results

* `LanglandsSatake.isIso_closedPushforwardAdjunction_counit_app`
* `LanglandsSatake.nonempty_restrict_embeddingRestriction_iso`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry ClassicalLanglands
  ClassicalLanglands.RelativeBimodule DerivedCategory

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {V W : Over (Spec (CommRingCat.of k))}
  [Smooth V.hom] [Smooth W.hom] (s : V ⟶ W) [IsClosedImmersion s.left]

/-- **The pushforward along a closed immersion and its right adjoint.** -/
def closedPushforwardAdjunction :
    pushforwardDModule s ⊣ (transferBimoduleLeft s).embeddingRestriction :=
  (transferBimoduleLeft s).embeddingAdjunction s.left.isClosedEmbedding
    (isAnnihilated_sheafTensor_transferBimoduleLeft s)

instance : (transferBimoduleLeft s).embeddingRestriction.Additive :=
  have : (pushforwardDModule s).Additive := inferInstance
  (closedPushforwardAdjunction s).right_adjoint_additive

/-- The pushforward along a closed immersion is full. -/
theorem full_pushforwardDModule : (pushforwardDModule s).Full :=
  ⟨fun f => (bijective_map_pushforwardDModule s _ _).2 f⟩

/-- The pushforward along a closed immersion is faithful. -/
theorem faithful_pushforwardDModule : (pushforwardDModule s).Faithful :=
  ⟨fun h => (bijective_map_pushforwardDModule s _ _).1 h⟩

/-- The unit of the adjunction is invertible. -/
theorem isIso_closedPushforwardAdjunction_unit : IsIso (closedPushforwardAdjunction s).unit :=
  have := full_pushforwardDModule s
  have := faithful_pushforwardDModule s
  inferInstance

/-- The counit is invertible at the direct images. -/
theorem isIso_closedPushforwardAdjunction_counit_app
    {K : SheafOfModules.{u} (differentialOperatorSheaf W)}
    {M : SheafOfModules.{u} (differentialOperatorSheaf V)}
    (e : (pushforwardDModule s).obj M ≅ K) :
    IsIso ((closedPushforwardAdjunction s).counit.app K) := by
  have := full_pushforwardDModule s
  have := faithful_pushforwardDModule s
  exact (closedPushforwardAdjunction s).isIso_counit_app_of_iso e.symm

variable [IsAlgClosed k] [QuasiCompact V.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf W))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf V))]

/-- **Where the dimensions are constant the right adjoint is a cohomology of the derived inverse
image**, naturally. -/
theorem nonempty_restrict_embeddingRestriction_iso (p : ℕ × ℕ) {D : V.left.Opens}
    (h : D ≤ dimensionPairLocus s p) :
    Nonempty ((transferBimoduleLeft s).embeddingRestriction ⋙
        restrictModules D (differentialOperatorSheaf V) ≅
      singleFunctor _ 0 ⋙ derivedInverseImage s ⋙ homologyFunctor _ ((p.1 : ℤ) - p.2) ⋙
        restrictModules D (differentialOperatorSheaf V)) := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf W)
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf W)
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion s
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion s
  have : CompactSpace V.left := compactSpace_of_quasiCompact V
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing D (differentialOperatorSheaf V)))
  obtain ⟨e⟩ := SixOperations.nonempty_minusEmbeddingRestrictionShriekIso s
    (functionSetting_isSheaf s) (isPresentedByPullbacks_transferBimoduleLeft s)
    fun p _ => nonempty_isoOn_topBimodule_of_isClosedImmersion s p
  let r := restrictModules D (differentialOperatorSheaf V)
  let d : ℤ := (p.1 : ℤ) - p.2
  let a : (transferBimoduleLeft s).embeddingRestriction ≅
      singleFunctor _ 0 ⋙ shriekPullback s ⋙ homologyFunctor _ 0 :=
    (closedPushforwardAdjunction s).homologyKInjectiveDerivedSingleIso ≪≫
      Functor.isoWhiskerRight (singleIsoOfMinus 0 e) (homologyFunctor _ 0)
  let c : componentShift (differentialOperatorSheaf V) (pairwise_disjoint_dimensionPairLocus s)
        (iSup_dimensionPairLocus s) (fun p => (p.1 : ℤ) - p.2) ⋙ homologyFunctor _ 0 ⋙ r ≅
      homologyFunctor _ d ⋙ r :=
    Functor.isoWhiskerLeft _ (r.mapDerivedHomologyIso 0).symm ≪≫
      Functor.isoWhiskerRight (componentShiftRestrictIso (pairwise_disjoint_dimensionPairLocus s)
        (iSup_dimensionPairLocus s) (fun p => (p.1 : ℤ) - p.2) p h) (homologyFunctor _ 0) ≪≫
      Functor.isoWhiskerLeft r.mapDerivedCategory
        ((homologyFunctor _ 0).shiftIso d 0 d (add_zero d)) ≪≫
      r.mapDerivedHomologyIso d
  exact ⟨Functor.isoWhiskerRight a r ≪≫
    Functor.isoWhiskerLeft (singleFunctor _ 0 ⋙ derivedInverseImage s) c⟩

end LanglandsSatake

end
