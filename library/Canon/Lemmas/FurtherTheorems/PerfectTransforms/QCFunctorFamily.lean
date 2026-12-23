import Canon.DerivedGeometry.IntegralTransforms
import Canon.InfinityCat.InducedModuleMap
import Canon.Lemmas.DerivedGeometry.SimplicialModules.MonoidalPullback
import Canon.Lemmas.DerivedGeometry.SimplicialModules.StableVertical
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.PointwisePerfect
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.LinearSectionsMaps

/-!
# Linear functors between sheaves as sections over points

Sheaves on a prestack `X` over `V` are tensored over sheaves on `V`.  For `t : T ⟶ X`, the linear
functors from sheaves on `X` to sheaves on `T` that preserve small colimits are sections, over the
simplicial points of `T`, of the family of functors from sheaves on `X` to modules at the points of
`X`.  Composition with pullback along `T' ⟶ T` is restriction of sections.

## Main definitions and results

* `FurtherTheorems.PerfectTransforms.sheafSections`, `isFullInclusion_sheafSections`
* `FurtherTheorems.PerfectTransforms.comp_sheafSections_of_pullback`
* `FurtherTheorems.PerfectTransforms.comp_sheafSections_of_restricted`
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat InfinityCat.MarkedPair DerivedGeometry DerivedGeometry.Prestack IntegralKernel
open MonoidalClosed (curry uncurry)

noncomputable section

namespace FurtherTheorems.PerfectTransforms

/-- Values that restrict along `τ` do so after every map. -/
theorem whiskerLeft_comp_of_eq {A B C E K T : SSet.{u}} {τ : T ⟶ K} {c : B ⟶ C} {Φ : K ⊗ B ⟶ E}
    {Φ' : T ⊗ C ⟶ E} (x : A ⟶ B) (h : T ◁ c ≫ Φ' = τ ▷ B ≫ Φ) :
    T ◁ (x ≫ c) ≫ Φ' = τ ▷ A ≫ K ◁ x ≫ Φ := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, h, whisker_exchange_assoc]

variable {k : Type u} [CommRing k] {T X V : Prestack k}

/-- The values of sheaves on a prestack at its simplicial points. -/
abbrev qcValues (X : Prestack k) :
    (simplicialPointsOf X : SSet.{u + 1}) ⊗ associativeMonoidalTotal (qcProj X) ⟶
      simplicialModuleFamily k :=
  sheafValues (simplicialModuleFamilyProj k) (simplicialPointsOf.algebra X)

/-- The values of a pullback. -/
theorem whiskerLeft_qcMonoidalPullback_qcValues (t : T ⟶ X) :
    (simplicialPointsOf T : SSet.{u + 1}) ◁ qcMonoidalPullback t ≫ qcValues T =
      simplicialPointsMap t ▷ _ ≫ qcValues X := by
  have h₁ : qcMonoidalPullback t ≫ pullback.fst (qcProj T) (NDelta.cut 1) =
      pullback.fst (qcProj X) (NDelta.cut 1) ≫ qcPullback t := pullback.lift_fst _ _ _
  have h₂ : (simplicialPointsOf T : SSet.{u + 1}) ◁ qcPullback t ≫
      uncurry ((QCTensor T).ι ≫ fst _ _) =
        simplicialPointsMap t ▷ _ ≫ uncurry ((QCTensor X).ι ≫ fst _ _) := by
    rw [← MonoidalClosed.uncurry_natural_left, reassoc_of% (qcPullback_ι t), whiskerRight_fst,
      ← Category.assoc, MonoidalClosed.uncurry_pre_app]
  have h₃ (Y : Prestack k) : qcValues Y = (simplicialPointsOf Y : SSet.{u + 1}) ◁
      pullback.fst (qcProj Y) (NDelta.cut 1) ≫ uncurry ((QCTensor Y).ι ≫ fst _ _) := rfl
  rw [h₃, h₃, ← MonoidalCategory.whiskerLeft_comp_assoc, h₁,
    MonoidalCategory.whiskerLeft_comp_assoc, h₂, whisker_exchange_assoc]

/-- The sheaves on `X` by which sheaves on `V` act. -/
abbrev sheafAction (f : X ⟶ V) :
    leftModuleOfFunctor (associativeMonoidal (qcProj X)) (qcMonoidalPullback f) ⟶
      sheaves (simplicialModuleFamilyProj k) (simplicialPointsOf.algebra X) :=
  leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f) ≫
    qcMonoidalPullback f

/-- The action of sheaves on `V` on sheaves on `T` is the restriction of that on sheaves on `X`. -/
theorem isRestrictedAction_qc {f : X ⟶ V} {t : T ⟶ X} {g : T ⟶ V} (hg : t ≫ f = g) :
    IsRestrictedAction (q := simplicialModuleFamilyProj k) (v := simplicialPointsOf.algebra X)
      (w := simplicialPointsOf.algebra T) (simplicialPointsMap t) (sheafAction f)
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f))
      (qcMonoidalPullback g) where
  base := simplicialPointsMap_algebra t
  shape := (congrArg (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X))
    (qcMonoidalPullback f) ≫ ·) ((qcMonoidalPullback_proj g).trans
      (qcMonoidalPullback_proj f).symm)).trans (Category.assoc _ _ _).symm
  values := by
    subst hg
    have e := whiskerLeft_comp_of_eq (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X))
      (qcMonoidalPullback f) ≫ qcMonoidalPullback f) (whiskerLeft_qcMonoidalPullback_qcValues t)
    rw [Category.assoc, ← qcMonoidalPullback_comp] at e
    exact e

/-- The functors from sheaves on `X` to modules at the simplicial points of `X` that start from the
action of sheaves on `V`. -/
abbrev sheafFunctorsProj (f : X ⟶ V) :
    functorFamily (simplicialModuleFamilyProj k) (simplicialPointsOf.algebra X) (sheafAction f) ⟶
      simplicialPointsOf X :=
  functorFamilyProj _ _ _

variable (k) in
/-- Simplicial algebras with pointed finite sets form a quasicategory. -/
theorem quasicategory_familyBase :
    Quasicategory ((nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗ NFin.{u + 1}) :=
  quasicategory_tensorObj _ _

/-- The functors are a coCartesian fibration over the points. -/
theorem isCoCartesianFibration_sheafFunctorsProj (f : X ⟶ V) :
    IsCoCartesianFibration (sheafFunctorsProj f) :=
  have := quasicategory_familyBase k
  isCoCartesianFibration_functorFamilyProj _ _ (isCoCartesianFamily_simplicialModuleFamilyProj k).1

/-- **Linear functors from sheaves on `X` to sheaves on `T` as sections over the points of `T`.** -/
def sheafSections (f : X ⟶ V) (t : T ⟶ X) {g : T ⟶ V} (hg : t ≫ f = g) :
    (linearQC f g : SSet.{u + 1}) ⟶ sectionsOver (sheafFunctorsProj f) (simplicialPointsMap t) :=
  have := quasicategory_familyBase k
  have := DerivedGeometry.FurtherTheory.quasicategory_simplicialPointsOf X
  linearSections (isRestrictedAction_qc hg) (associativeMonoidal (qcProj V))
    (fun F => ∃ h : IsLinearFunctor _ _ _ F, SSet.PreservesSmallColimits.{u} h.underlying)
    (isCoCartesianFamily_simplicialModuleFamilyProj k).1

/-- They are a full part of the sections. -/
theorem isFullInclusion_sheafSections (f : X ⟶ V) (t : T ⟶ X) {g : T ⟶ V} (hg : t ≫ f = g) :
    IsFullInclusion (sheafSections f t hg) :=
  have := quasicategory_familyBase k
  have := DerivedGeometry.FurtherTheory.quasicategory_simplicialPointsOf X
  isFullInclusion_linearSections (isRestrictedAction_qc hg) (associativeMonoidal (qcProj V)) _
    (isCoCartesianFamily_simplicialModuleFamilyProj k).1

/-- **Composition with pullback to `T'`** is restriction of sections. -/
theorem comp_sheafSections_of_pullback {T' : Prestack k} (f : X ⟶ V) {t : T ⟶ X} {g : T ⟶ V}
    (hg : t ≫ f = g) (σ : T' ⟶ T) {t' : T' ⟶ X} (ht : σ ≫ t = t') {g' : T' ⟶ V}
    (hg' : t' ≫ f = g') {S}
    (hS : IsInducedModuleMap (associativeMonoidal (qcProj T)) (associativeMonoidal (qcProj T'))
      (qcMonoidalPullback g) (qcMonoidalPullback g') (qcMonoidalPullback σ) S)
    {Z : SSet.{u + 1}} {s : Z ⟶ (linearQC f g : SSet.{u + 1})}
    {s' : Z ⟶ (linearQC f g' : SSet.{u + 1})}
    (hs : s' ≫ (linearQC f g').ι = s ≫ (linearQC f g).ι ≫ (ihom _).map S) :
    s' ≫ sheafSections f t' hg' = s ≫ sheafSections f t hg ≫ restriction _ (simplicialPointsMap σ)
      (by rw [← simplicialPointsMap_comp, ht]) := by
  have := quasicategory_familyBase k
  have := DerivedGeometry.FurtherTheory.quasicategory_simplicialPointsOf X
  exact comp_linearSections_of_pullback (isRestrictedAction_qc hg)
    (isCoCartesianFamily_simplicialModuleFamilyProj k).1 (isRestrictedAction_qc hg')
    (pA := associativeMonoidal (qcProj V))
    (P := fun F => ∃ h : IsLinearFunctor _ _ _ F, SSet.PreservesSmallColimits.{u} h.underlying)
    (P' := fun F => ∃ h : IsLinearFunctor _ _ _ F, SSet.PreservesSmallColimits.{u} h.underlying)
    (by rw [← simplicialPointsMap_comp, ht])
    (whiskerLeft_moduleValues (q := simplicialModuleFamilyProj k)
      (w := simplicialPointsOf.algebra T) (w' := simplicialPointsOf.algebra T')
      (c := qcMonoidalPullback σ)
      (whiskerLeft_qcMonoidalPullback_qcValues σ) hS.2) hs

section Restriction

variable {V₁ : Prestack k} {f₁ : X ⟶ V₁} {f : X ⟶ V} {w : V₁ ⟶ V} (hw : f₁ ≫ w = f)
  {φ : leftModuleOfFunctor (associativeMonoidal (qcProj X)) (qcMonoidalPullback f) ⟶
    leftModuleOfFunctor (associativeMonoidal (qcProj X)) (qcMonoidalPullback f₁)}
  (hφ : φ ≫ leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f₁) =
    leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f) ≫
      qcMonoidalPullback w)

include hw hφ

/-- Restriction of the action keeps the sheaves on `X` that act. -/
theorem comp_sheafAction : φ ≫ sheafAction f₁ = sheafAction f := by
  subst hw
  have e := congrArg (· ≫ qcMonoidalPullback f₁) hφ
  rw [Category.assoc, Category.assoc, ← qcMonoidalPullback_comp] at e
  exact e

/-- **Restriction of linear functors** along `w` is restriction in the family, on sections. -/
theorem comp_sheafSections_of_restricted {t : T ⟶ X} {g₁ : T ⟶ V₁} (hg₁ : t ≫ f₁ = g₁) {g : T ⟶ V}
    (hg : t ≫ f = g)
    {ψ : leftModuleOfFunctor (associativeMonoidal (qcProj T)) (qcMonoidalPullback g) ⟶
      leftModuleOfFunctor (associativeMonoidal (qcProj T)) (qcMonoidalPullback g₁)}
    (hψ : ψ ≫ leftModuleOfFunctor.arrow (associativeMonoidal (qcProj T)) (qcMonoidalPullback g₁) =
      leftModuleOfFunctor.arrow (associativeMonoidal (qcProj T)) (qcMonoidalPullback g))
    {J : (linearQC f₁ g₁ : SSet.{u + 1}) ⟶ linearQC f g}
    (hJ : J ≫ (linearQC f g).ι ≫ (ihom _).map ψ =
      (linearQC f₁ g₁).ι ≫ (MonoidalClosed.pre φ).app _)
    {R : sectionsOver (sheafFunctorsProj f₁) (simplicialPointsMap t) ⟶
      sectionsOver (sheafFunctorsProj f) (simplicialPointsMap t)}
    (hR : (simplicialPointsOf T : SSet.{u + 1}) ◁ R ≫
        MarkedPair.sectionFamily _ (fst _ Δ[0] ≫ simplicialPointsMap t)
          (stdSimplex.obj₀Equiv.symm 0) =
      MarkedPair.sectionFamily _ (fst _ Δ[0] ≫ simplicialPointsMap t)
          (stdSimplex.obj₀Equiv.symm 0) ≫
        restrictFunctors (simplicialPointsOf.algebra X) φ (comp_sheafAction hw hφ)) :
    J ≫ sheafSections f t hg = sheafSections f₁ t hg₁ ≫ R := by
  have := quasicategory_familyBase k
  have := DerivedGeometry.FurtherTheory.quasicategory_simplicialPointsOf X
  exact comp_linearSections_of_restricted (isRestrictedAction_qc hg₁)
    (isCoCartesianFamily_simplicialModuleFamilyProj k).1 (pA := associativeMonoidal (qcProj V₁))
    (P := fun F => ∃ h : IsLinearFunctor _ _ _ F, SSet.PreservesSmallColimits.{u} h.underlying)
    (isRestrictedAction_qc hg) (pA' := associativeMonoidal (qcProj V))
    (P' := fun F => ∃ h : IsLinearFunctor _ _ _ F, SSet.PreservesSmallColimits.{u} h.underlying)
    (comp_sheafAction hw hφ) hψ hJ hR

end Restriction

end FurtherTheorems.PerfectTransforms

end
