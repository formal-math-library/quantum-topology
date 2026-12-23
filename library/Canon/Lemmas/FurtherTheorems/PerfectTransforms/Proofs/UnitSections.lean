import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.Enveloping
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.LinearOutOfUnit
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.QCStable
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.QCFunctorFamily
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.SectionsOverMap
import Canon.Models.FurtherTheory.SimplicialModules.Pushforward
import Canon.Models.FurtherTheory.SimplicialModules.SheavesTensor

/-!
# Functors that are linear over all sheaves as sections

Functors from sheaves on `X` that are linear over sheaves on `X` preserve small colimits, so for
`t : T ⟶ X` those to sheaves on `T` are exactly the sections, over the simplicial points of `T`, of
the family of linear functors from sheaves on `X` to modules at the points of `X`.

## Main definitions and results

* `FurtherTheorems.PerfectTransforms.unitSections`, `isIso_unitSections`
* `FurtherTheorems.PerfectTransforms.comp_unitSections_of_pullback`
* `FurtherTheorems.PerfectTransforms.comp_sheafSections_of_unit`: such functors as functors that are
  linear over sheaves on a target `V` of `X`.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat InfinityCat.MarkedPair DerivedGeometry DerivedGeometry.Prestack IntegralKernel
open MonoidalClosed (curry uncurry)

noncomputable section

namespace FurtherTheorems.PerfectTransforms

variable {k : Type u} [CommRing k] {T X V : Prestack k}

/-- Sheaves on a prestack have small colimits. -/
theorem hasColimitsOfShape_deltaUnderlying_qc (T : Prestack k) {K : SSet.{u + 1}}
    (hK : ∀ n, Small.{u} (K.obj n)) :
    HasColimitsOfShape K (deltaUnderlying 1 (associativeMonoidal (qcProj T)) : SSet.{u + 1}) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have := isSymmetricMonoidal_qcProj hq T
  have := isIso_associativeUnderlying (qcProj T)
  have := FurtherTheory.SimplicialModules.quasicategory_qc T
  have := (qc_stable_cocomplete hq T).1.quasicategory
  exact (hasColimitsOfShape_of_isCocomplete (qc_stable_cocomplete hq T).2.1 hK).of_iso
    (asIso (associativeUnderlying (qcProj T))).symm

/-- **Functors out of sheaves on `X` that are linear over them preserve small colimits.** -/
theorem preservesSmallColimits_of_unit (t : T ⟶ X) {F}
    (hF : IsLinearFunctor (associativeMonoidal (qcProj X))
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback (𝟙 X)))
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj T)) (qcMonoidalPullback t)) F) :
    SSet.PreservesSmallColimits.{u} hF.underlying := by
  have := FurtherTheory.SimplicialModules.quasicategory_qc T
  obtain ⟨P, hP⟩ := (FurtherTheory.SimplicialModules.isDeltaMonoidal_qc T).exists_isMonoidalProduct
  have key : ∀ {g} (_ : g = 𝟙 (associativeMonoidalTotal (qcProj X))) {F}
      (hF : IsLinearFunctor (associativeMonoidal (qcProj X))
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) g)
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj T)) (qcMonoidalPullback t)) F),
      SSet.PreservesSmallColimits.{u} hF.underlying := by
    rintro _ rfl F hF
    exact IsMonoidalFunctor.preservesSmallColimits_underlying
      (FurtherTheory.SimplicialModules.isDeltaMonoidal_qc X)
      (FurtherTheory.SimplicialModules.isDeltaMonoidal_qc T)
      (isMonoidalFunctor_qcMonoidalPullback (isCoCartesianFamily_simplicialModuleFamilyProj k) t)
      (fun _ hK => hasColimitsOfShape_deltaUnderlying_qc T hK)
      (FurtherTheory.SimplicialModules.preservesSmallColimits_kernelPullback t) hP
      (FurtherTheory.SimplicialModules.preservesColimitsInEachVariable_associativeMonoidal_qc T hP)
      hF
  exact key (qcMonoidalPullback_self X) hF

variable (X) in
/-- The linear functors among those from sheaves on `X` to modules at the points of `X`. -/
abbrev unitFunctors : Set (functorFamily (simplicialModuleFamilyProj k)
    (simplicialPointsOf.algebra X) (sheafAction (𝟙 X)) _⦋0⦌) :=
  linearObjects _ _ _

variable (X) in
/-- The family of linear functors from sheaves on `X` to modules at the points of `X`. -/
abbrev unitFunctorsProj :
    (InfinityCat.fullSubcomplex _ (unitFunctors X) : SSet.{u + 1}) ⟶ simplicialPointsOf X :=
  (InfinityCat.fullSubcomplex _ (unitFunctors X)).ι ≫ sheafFunctorsProj (𝟙 X)

variable (X) in
/-- The linear functors are a coCartesian fibration over the points. -/
theorem isCoCartesianFibration_unitFunctorsProj :
    IsCoCartesianFibration (unitFunctorsProj X) := by
  have := quasicategory_familyBase k
  have := DerivedGeometry.FurtherTheory.quasicategory_simplicialPointsOf X
  exact isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_sheafFunctorsProj _)
    (isPushforwardClosed_linearObjects _ _ (isCoCartesianFamily_simplicialModuleFamilyProj k).1)

/-- Functors that are linear over all sheaves are the sections of their family. -/
theorem exists_unitSections (t : T ⟶ X) :
    ∃ Θ : (linearQC (𝟙 X) t : SSet.{u + 1}) ⟶
        sectionsOver (unitFunctorsProj X) (simplicialPointsMap t),
      IsIso Θ ∧ ((simplicialPointsOf T : SSet.{u + 1}) ◁ Θ ≫
          MarkedPair.sectionFamily _ (fst _ Δ[0] ≫ simplicialPointsMap t)
            (stdSimplex.obj₀Equiv.symm 0)) ≫
          (InfinityCat.fullSubcomplex _ (unitFunctors X)).ι =
        (simplicialPointsOf T : SSet.{u + 1}) ◁ sheafSections (𝟙 X) t (Category.comp_id t) ≫
          MarkedPair.sectionFamily _ (fst _ Δ[0] ≫ simplicialPointsMap t)
            (stdSimplex.obj₀Equiv.symm 0) := by
  have := quasicategory_familyBase k
  have := DerivedGeometry.FurtherTheory.quasicategory_simplicialPointsOf X
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hX := (FurtherTheory.SimplicialModules.isDeltaMonoidal_qc X).isCoCartesianFibration
  exact exists_isIso_linearSections (isRestrictedAction_qc (Category.comp_id t))
    (associativeMonoidal (qcProj X))
    (fun F => ∃ h : IsLinearFunctor _ _ _ F, SSet.PreservesSmallColimits.{u} h.underlying) hq.1 hX
    (isMonoidalFunctor_qcMonoidalPullback hq t)
    (fun e he => (((isMonoidalFunctor_qcMonoidalPullback hq
      (𝟙 X)).isCoCartesianEdge_module_iff hX hX e).1 he).1)
    fun F hF => ⟨hF, preservesSmallColimits_of_unit t hF⟩

/-- **Functors from sheaves on `X` to sheaves on `T` that are linear over sheaves on `X`, as
sections over the points of `T`.** -/
def unitSections (t : T ⟶ X) : (linearQC (𝟙 X) t : SSet.{u + 1}) ⟶
    sectionsOver (unitFunctorsProj X) (simplicialPointsMap t) :=
  (exists_unitSections t).choose

/-- All sections over the points of `T` come from exactly one family of linear functors. -/
theorem isIso_unitSections (t : T ⟶ X) : IsIso (unitSections t) :=
  (exists_unitSections t).choose_spec.1

/-- The families of these sections. -/
theorem unitSections_family (t : T ⟶ X) : ((simplicialPointsOf T : SSet.{u + 1}) ◁ unitSections t ≫
      MarkedPair.sectionFamily _ (fst _ Δ[0] ≫ simplicialPointsMap t)
        (stdSimplex.obj₀Equiv.symm 0)) ≫ (InfinityCat.fullSubcomplex _ (unitFunctors X)).ι =
    (simplicialPointsOf T : SSet.{u + 1}) ◁ sheafSections (𝟙 X) t (Category.comp_id t) ≫
      MarkedPair.sectionFamily _ (fst _ Δ[0] ≫ simplicialPointsMap t)
        (stdSimplex.obj₀Equiv.symm 0) :=
  (exists_unitSections t).choose_spec.2

/-- **Composition with pullback to `T'`** is restriction of sections. -/
theorem comp_unitSections_of_pullback {T' : Prestack k} {t : T ⟶ X} (σ : T' ⟶ T) {t' : T' ⟶ X}
    (ht : σ ≫ t = t') {S}
    (hS : IsInducedModuleMap (associativeMonoidal (qcProj T)) (associativeMonoidal (qcProj T'))
      (qcMonoidalPullback t) (qcMonoidalPullback t') (qcMonoidalPullback σ) S)
    {Z : SSet.{u + 1}} {s : Z ⟶ (linearQC (𝟙 X) t : SSet.{u + 1})}
    {s' : Z ⟶ (linearQC (𝟙 X) t' : SSet.{u + 1})}
    (hs : s' ≫ (linearQC (𝟙 X) t').ι = s ≫ (linearQC (𝟙 X) t).ι ≫ (ihom _).map S) :
    s' ≫ unitSections t' = s ≫ unitSections t ≫ restriction _ (simplicialPointsMap σ)
      (by rw [← simplicialPointsMap_comp, ht]) :=
  comp_eq_comp_restriction (unitSections_family t) _ (unitSections_family t')
    (comp_sheafSections_of_pullback (𝟙 X) (Category.comp_id t) σ ht (Category.comp_id t') hS hs)

section Restriction

variable {f : X ⟶ V}
  {φ : leftModuleOfFunctor (associativeMonoidal (qcProj X)) (qcMonoidalPullback f) ⟶
    leftModuleOfFunctor (associativeMonoidal (qcProj X)) (qcMonoidalPullback (𝟙 X))}
  (hφ : φ ≫ leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X))
      (qcMonoidalPullback (𝟙 X)) =
    leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f) ≫
      qcMonoidalPullback f)

/-- Linear functors over sheaves on `X` are functors over sheaves on `V`. -/
def unitRestriction : (InfinityCat.fullSubcomplex _ (unitFunctors X) : SSet.{u + 1}) ⟶
    functorFamily (simplicialModuleFamilyProj k) (simplicialPointsOf.algebra X) (sheafAction f) :=
  (InfinityCat.fullSubcomplex _ (unitFunctors X)).ι ≫
    restrictFunctors (simplicialPointsOf.algebra X) φ (comp_sheafAction (Category.id_comp f) hφ)

/-- Restriction of the action keeps the points. -/
theorem unitRestriction_proj : unitRestriction hφ ≫ sheafFunctorsProj f = unitFunctorsProj X := by
  rw [unitRestriction, Category.assoc, restrictFunctors_proj]

/-- Restriction of the action preserves coCartesian edges. -/
theorem isCoCartesianEdge_unitRestriction :
    MapsCoCartesianEdges (unitFunctorsProj X) (sheafFunctorsProj f) (unitRestriction hφ) := by
  have := quasicategory_familyBase k
  have := DerivedGeometry.FurtherTheory.quasicategory_simplicialPointsOf X
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  exact fun e he => isCoCartesianEdge_restrictFunctors _ φ _ hq.1 _
    (isCoCartesianEdge_of_fullSubfamily (isCoCartesianFibration_sheafFunctorsProj _)
      (isPushforwardClosed_linearObjects _ _ hq.1) he)

/-- **A functor that is linear over sheaves on `X` as one that is linear over sheaves on `V`**, on
sections. -/
theorem comp_sheafSections_of_unit {t : T ⟶ X} {g : T ⟶ V} (hg : t ≫ f = g)
    {ψ : leftModuleOfFunctor (associativeMonoidal (qcProj T)) (qcMonoidalPullback g) ⟶
      leftModuleOfFunctor (associativeMonoidal (qcProj T)) (qcMonoidalPullback t)}
    (hψ : ψ ≫ leftModuleOfFunctor.arrow (associativeMonoidal (qcProj T)) (qcMonoidalPullback t) =
      leftModuleOfFunctor.arrow (associativeMonoidal (qcProj T)) (qcMonoidalPullback g))
    {J : (linearQC (𝟙 X) t : SSet.{u + 1}) ⟶ linearQC f g}
    (hJ : J ≫ (linearQC f g).ι ≫ (ihom _).map ψ =
      (linearQC (𝟙 X) t).ι ≫ (MonoidalClosed.pre φ).app _) :
    J ≫ sheafSections f t hg = unitSections t ≫
      sectionsOverMap (unitRestriction_proj hφ) (isCoCartesianEdge_unitRestriction hφ) _ := by
  have := quasicategory_familyBase k
  have := DerivedGeometry.FurtherTheory.quasicategory_simplicialPointsOf X
  have hw := comp_sheafAction (Category.id_comp f) hφ
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  exact comp_eq_comp_of_family (unitSections_family t)
    (whiskerLeft_sectionsOverMap (restrictFunctors_proj _ φ hw)
      (fun e he => isCoCartesianEdge_restrictFunctors _ φ _ hq.1 _ he) _)
    (comp_sheafSections_of_restricted (Category.id_comp f) hφ (Category.comp_id t) hg hψ hJ
      (whiskerLeft_sectionsOverMap _ _ _)) (whiskerLeft_sectionsOverMap _ _ _)

end Restriction

end FurtherTheorems.PerfectTransforms

end
