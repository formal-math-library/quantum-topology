import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.Proofs.CurveRowLoops
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.FieldPointLift
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.TangentOfLegs
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Pullback.Proofs.SquareAssembly
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.Cover

/-!
# The tangent complex of the stack of local systems at its points over fields

The deformations of the point of a bundle with connection over a field form a linear deformation
functor whose tangent cohomology is the de Rham cohomology of the adjoint bundle shifted by one:
on two coordinate charts they are the rows of the adjoint bundle modulo derivatives, with the
horizontal rows as loops.

## Main results

* `LanglandsSpectral.exists_linear_pointLift`
* `LanglandsSpectral.IsComparedFieldPoints.exists_linear`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands.Picard DerivedGeometry InfinityCat DeRhamCrystal
open ClassicalLanglands hiding associatedBundle
open InfinityCat.mappingFibration LanglandsStatement
open InfinityCat.LeftLocalization SSet.ArrowRetraction
open ClassicalLanglands.LocalSystemPoint (restrictObj)
open HopfAlgebra (adjointComodule antipode)

noncomputable section

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule

namespace LanglandsSpectral

open Internal

attribute [local instance] isSeparated_specHom

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]

section PointLift

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {BG : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj}
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  {ρX : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
  {hρX : ρX ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
  (hρXc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρX =
    pullback.fst (schemeDeRham X).obj.hom (𝟙 _))
  (S : PointLift A BG ψ hρX)

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 100000 in
include hρXc in
/-- **The deformations on a cover by coordinate charts.** -/
theorem exists_linear_pointLift_of_cover (hη : IsClassifyingStack k H η)
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (hA : IsField A.toBunPoint.algebra) (C : TwoChartCover X.hom)
    [Algebra (Polynomial k) C.toTwoChartCurve.A₀]
    [IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₀]
    [Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₀]
    [Algebra (Polynomial k) C.toTwoChartCurve.A₁]
    [IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₁]
    [Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₁]
    [Algebra (Polynomial k) C.toTwoChartCurve.A]
    [IsScalarTower k (Polynomial k) C.toTwoChartCurve.A]
    [Algebra.Etale (Polynomial k) C.toTwoChartCurve.A]
    (hc₀ : IsCoordinateChart C.ι₀) (hc₁ : IsCoordinateChart C.ι₁)
    (hc₀₁ : IsCoordinateChart (chartInter C)) :
    ∃ Lm L₀ L₁ : ModuleCat.{u} A.toBunPoint.algebra,
      IsLinearDeformationFunctor
          (deformationsOver A.toBunPoint.algebra (localSystems X BG) S.point) Lm L₀ L₁ ∧
        Nonempty (L₁ ≅ ModuleCat.of A.toBunPoint.algebra (Module.Dual A.toBunPoint.algebra
          (A.deRhamCohomology (adjointComodule k H) 2))) ∧
        Prestack.IsTangentCohomology (localSystems X BG) S.point A.toBunPoint.algebra
          (fun i => A.deRhamCohomology (adjointComodule k H) (i + 1)) := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  let b := Module.finBasis k (adjointComodule k H)
  refine (exists_isPointFamily hρXc S C.ι₀).elim fun g₀ hg₀ => ?_
  refine (exists_isPointFamily hρXc S C.ι₁).elim fun g₁ hg₁ => ?_
  refine (exists_isPointFamily hρXc S (chartInter C)).elim fun g hg => ?_
  refine (exists_curveRowCharts hρXc S C hg₀ hg₁ hg).elim fun P _ => ?_
  refine (P.exists_components b hψ).elim fun φ₀ h => h.elim fun φ₁ h => h.elim fun φ hφ => ?_
  refine (P.exists_loops b hA hψ).elim fun ψ₀ h => h.elim fun ψ₁ h => h.elim fun ψ₂ hψ₂ => ?_
  have := locallyOfFiniteType_of_isCoordinateChart hc₀
  have := locallyOfFiniteType_of_isCoordinateChart hc₁
  have := locallyOfFiniteType_of_isCoordinateChart hc₀₁
  have hloc₀ := isLocalOverModules_deformationsOver_localSystems (K := A.toBunPoint.algebra) hA hη
    _ (S.proj_restrictPoints C.ι₀)
  have hloc₁ := isLocalOverModules_deformationsOver_localSystems (K := A.toBunPoint.algebra) hA hη
    _ (S.proj_restrictPoints C.ι₁)
  have hloc := isLocalOverModules_deformationsOver_localSystems (K := A.toBunPoint.algebra) hA hη
    _ (S.proj_restrictPoints (chartInter C))
  exact exists_linear_localSystems_of_legs (A := A) (V := adjointComodule k H) C hη hc₀ hc₁ hc₀₁
    hA S.proj_point (σ₀ := (restrictPoints BG C.ι₀).app _ S.point)
    (σ₁ := (restrictPoints BG C.ι₁).app _ S.point)
    (σ₀₁ := (restrictPoints BG (chartInter C)).app _ S.point) rfl rfl
    (S.restrictPoints_app_of_eq (chartInl C) rfl)
    (S.restrictPoints_app_of_eq (chartInr C) C.isPullback_ι.w.symm)
    (isLocalOverModules_deformationsOver_localSystems hA hη X S.proj_point) hloc₀ hloc₁ hloc
    (M₀ := P.classes₀ (FDComod.coeff (adjointComodule k H) b))
    (M₁ := P.classes₁ (FDComod.coeff (adjointComodule k H) b))
    (M := P.classes (FDComod.coeff (adjointComodule k H) b))
    (N₀ := P.horizontal₀ (FDComod.coeff (adjointComodule k H) b))
    (N₁ := P.horizontal₁ (FDComod.coeff (adjointComodule k H) b))
    (N := P.horizontal (FDComod.coeff (adjointComodule k H) b))
    (ι₀ := horizontalSections P.rX₀ (coe_U₀_eq_range C) b P.hδ₀)
    (ι₁ := horizontalSections P.rX₁ (coe_U₁_eq_range C) b P.hδ₁)
    (ι := horizontalSections P.rX (coe_inter_eq_range C) b P.hδ)
    (π₀ := formClasses P.rX₀ (coe_U₀_eq_range C) b P.hD₀ P.hδ₀)
    (π₁ := formClasses P.rX₁ (coe_U₁_eq_range C) b P.hD₁ P.hδ₁)
    (π := formClasses P.rX (coe_inter_eq_range C) b P.hD P.hδ)
    (q₀ := ModuleCat.ofHom (horizontalRowsMap P.F₀ _ P.hδ₀ P.hδ P.hF₀r))
    (q₁ := ModuleCat.ofHom (horizontalRowsMap P.F₁ _ P.hδ₁ P.hδ P.hF₁r))
    (r₀ := ModuleCat.ofHom (rowClassesMap P.F₀ _ P.hδ₀ P.hδ P.hF₀r))
    (r₁ := ModuleCat.ofHom (rowClassesMap P.F₁ _ P.hδ₁ P.hδ P.hF₁r))
    (horizontalSections_injective P.rX₀ (coe_U₀_eq_range C) b P.hδ₀)
    (range_horizontalSections P.rX₀ (coe_U₀_eq_range C) b P.hD₀ P.hδ₀ P.hasDerivation_rX₀)
    (horizontalSections_injective P.rX₁ (coe_U₁_eq_range C) b P.hδ₁)
    (range_horizontalSections P.rX₁ (coe_U₁_eq_range C) b P.hD₁ P.hδ₁ P.hasDerivation_rX₁)
    (horizontalSections_injective P.rX (coe_inter_eq_range C) b P.hδ)
    (range_horizontalSections P.rX (coe_inter_eq_range C) b P.hD P.hδ P.hasDerivation_rX)
    (formClasses_surjective P.rX₀ (coe_U₀_eq_range C) b P.hD₀ P.hδ₀)
    (ker_formClasses P.rX₀ (coe_U₀_eq_range C) b P.hD₀ P.hδ₀ P.hasDerivation_rX₀)
    (formClasses_surjective P.rX₁ (coe_U₁_eq_range C) b P.hD₁ P.hδ₁)
    (ker_formClasses P.rX₁ (coe_U₁_eq_range C) b P.hD₁ P.hδ₁ P.hasDerivation_rX₁)
    (formClasses_surjective P.rX (coe_inter_eq_range C) b P.hD P.hδ)
    (ker_formClasses P.rX (coe_inter_eq_range C) b P.hD P.hδ P.hasDerivation_rX)
    (map_horizontalSections P.rX₀ (coe_U₀_eq_range C) b P.hδ₀ P.rX (coe_inter_eq_range C)
      inf_le_left P.hF₀X P.hδ P.hF₀r)
    (map_horizontalSections P.rX₁ (coe_U₁_eq_range C) b P.hδ₁ P.rX (coe_inter_eq_range C)
      inf_le_right P.hF₁X P.hδ P.hF₁r)
    (formClasses_map P.rX₀ (coe_U₀_eq_range C) b P.hD₀ P.hδ₀ P.rX (coe_inter_eq_range C)
      inf_le_left P.hF₀X P.hD P.hδ P.hF₀r P.he₀
      ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.id_comp _).symm))
    (formClasses_map P.rX₁ (coe_U₁_eq_range C) b P.hD₁ P.hδ₁ P.rX (coe_inter_eq_range C)
      inf_le_right P.hF₁X P.hD P.hδ P.hF₁r P.he₁
      ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
        (C.isPullback_ι.w.symm.trans (Category.id_comp _).symm)))
    hφ.1 hφ.2.1 hφ.2.2.1 hφ.2.2.2.2.2.2.1 hφ.2.2.2.2.2.2.2
    hψ₂.1 hψ₂.2.1 hψ₂.2.2.1 hψ₂.2.2.2.1 hψ₂.2.2.2.2
    (fun t E y => isWeakEquivalence_toUnit_loops_of_classified P.hg₀.classify
      (ObjectDeformation.classify_comp A.toBunPoint.algebra (bundleAlgebras _ H) _ P.hg₀.proj
        P.hg₀.app_point rfl)
      (leftFibrations_nerveMap_forget_bundles rfl)
      (leftFibrations_deformationsOver (S.proj_restrictPoints C.ι₀))
      (P.hg₀.isWeakEquivalence_classify hψ) t E y)
    (fun t E y => isWeakEquivalence_toUnit_loops_of_classified P.hg₁.classify
      (ObjectDeformation.classify_comp A.toBunPoint.algebra (bundleAlgebras _ H) _ P.hg₁.proj
        P.hg₁.app_point rfl)
      (leftFibrations_nerveMap_forget_bundles rfl)
      (leftFibrations_deformationsOver (S.proj_restrictPoints C.ι₁))
      (P.hg₁.isWeakEquivalence_classify hψ) t E y)
    (fun t E y => isWeakEquivalence_toUnit_loops_of_classified P.hg.classify
      (ObjectDeformation.classify_comp A.toBunPoint.algebra (bundleAlgebras _ H) _ P.hg.proj
        P.hg.app_point rfl)
      (leftFibrations_nerveMap_forget_bundles rfl)
      (leftFibrations_deformationsOver (S.proj_restrictPoints (chartInter C)))
      (P.hg.isWeakEquivalence_classify hψ) t E y)

include hρXc in
/-- **The deformations of the point of a bundle with connection are linear**, with the shifted de
Rham cohomology of the adjoint bundle as tangent cohomology. -/
theorem exists_linear_pointLift (hη : IsClassifyingStack k H η)
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (hA : IsField A.toBunPoint.algebra) :
    ∃ Lm L₀ L₁ : ModuleCat.{u} A.toBunPoint.algebra,
      IsLinearDeformationFunctor
          (deformationsOver A.toBunPoint.algebra (localSystems X BG) S.point) Lm L₀ L₁ ∧
        Nonempty (L₁ ≅ ModuleCat.of A.toBunPoint.algebra (Module.Dual A.toBunPoint.algebra
          (A.deRhamCohomology (adjointComodule k H) 2))) ∧
        Prestack.IsTangentCohomology (localSystems X BG) S.point A.toBunPoint.algebra
          (fun i => A.deRhamCohomology (adjointComodule k H) (i + 1)) := by
  obtain ⟨C, hc₀, hc₁, hc₀₁⟩ := exists_coordinateChartCover (X := X)
  obtain ⟨φ₀, hφ₀⟩ := hc₀.2
  obtain ⟨φ₁, hφ₁⟩ := hc₁.2
  obtain ⟨φ, hφ⟩ := hc₀₁.2
  let := φ₀.toRingHom.toAlgebra
  let := φ₁.toRingHom.toAlgebra
  let := φ.toRingHom.toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := Polynomial k)
    (A := C.toTwoChartCurve.A₀) fun x => (φ₀.commutes x).symm
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := Polynomial k)
    (A := C.toTwoChartCurve.A₁) fun x => (φ₁.commutes x).symm
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := Polynomial k)
    (A := C.toTwoChartCurve.A) fun x => (φ.commutes x).symm
  have : Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₀ := hφ₀
  have : Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₁ := hφ₁
  have : Algebra.Etale (Polynomial k) C.toTwoChartCurve.A := hφ
  exact exists_linear_pointLift_of_cover hρXc S hη hψ hA C hc₀ hc₁ hc₀₁

end PointLift

section FieldPoint

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj}
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  {ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
  {hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
  {f : Over.mk (nerveMap (propertyAlgebras (fieldBundles X H)) ≫
      animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj}
  {e : (nerve (fieldBundles X H).FullSubcategory : SSet.{u + 1}) ⟶
    pullback (localSystems X BG).proj (fieldConstants k)}

/-- **The tangent complex at the point of a bundle over a field.** -/
theorem IsComparedFieldPoints.exists_linear (h : IsComparedFieldPoints ψ f e)
    (hρc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
      pullback.fst (schemeDeRham X).obj.hom (𝟙 _))
    (hf : IsClassifyingFamily (propertyAlgebras (fieldBundles X H)) (ReductionPoint.forget X) ψ ρ
      hρ (LanglandsStatement.classicalPointsMap X) (propertyTorsors (fieldBundles X H)) f)
    (hη : IsClassifyingStack k H η) (A : (fieldBundles X H).FullSubcategory) :
    ∃ Lm L₀ L₁ : ModuleCat.{u} A.1.toBunPoint.algebra,
      IsLinearDeformationFunctor (deformationsOver A.1.toBunPoint.algebra (localSystems X BG)
          ((e ≫ pullback.fst _ _).app (op ⦋0⦌) (ComposableArrows.mk₀ A))) Lm L₀ L₁ ∧
        Nonempty (L₁ ≅ ModuleCat.of A.1.toBunPoint.algebra (Module.Dual A.1.toBunPoint.algebra
          (A.1.deRhamCohomology (adjointComodule k H) 2))) ∧
        Prestack.IsTangentCohomology (localSystems X BG)
          ((e ≫ pullback.fst _ _).app (op ⦋0⦌) (ComposableArrows.mk₀ A)) A.1.toBunPoint.algebra
          (fun i => A.1.deRhamCohomology (adjointComodule k H) (i + 1)) := by
  obtain ⟨S, hS⟩ := h.exists_pointLift hf A
  rw [← hS]
  exact exists_linear_pointLift hρc S hη h.1 A.2

end FieldPoint

end LanglandsSpectral

end
