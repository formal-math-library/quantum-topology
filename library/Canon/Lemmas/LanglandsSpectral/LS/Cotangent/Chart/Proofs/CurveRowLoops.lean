import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.ChartLoops
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.ChartLoopsRestriction
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.ClassifiedLoops
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.Proofs.CurveRowComponents

/-!
# Loops of the deformations on two charts through a point

On two coordinate charts and their intersection the loops at every section of the deformations of
the restricted point have as components the horizontal rows of the adjoint bundle tensored with
the vector space, restriction acts on them by restriction of rows, and their loops are
contractible.

## Main results

* `LanglandsSpectral.Internal.CurveRowCharts.exists_loops`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands.Picard DerivedGeometry InfinityCat DeRhamCrystal
open AlgebraicGeometry.SchemeTorsor (AffineRestriction)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open ClassicalLanglands hiding associatedBundle
open InfinityCat.mappingFibration LanglandsStatement
open InfinityCat.LeftLocalization SSet.ArrowRetraction
open ClassicalLanglands.LocalSystemPoint (restrict restrictObj restrictMap)
open HopfAlgebra (AffineTorsor adjointComodule antipode)
open scoped TensorProduct

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule

noncomputable section

namespace LanglandsSpectral.Internal

section Restriction

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]
  {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {BG : Prestack k}
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  {ρX : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
  {hρX : ρX ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
  {hρXc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρX =
    pullback.fst (schemeDeRham X).obj.hom (𝟙 _)}
  {S : PointLift A BG ψ hρX}
  {U U' : Over (Spec (CommRingCat.of k))} [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom]
  [IsSeparated U'.hom] [SmoothOfRelativeDimension 1 U'.hom]
  {i : U ⟶ X} [IsOpenImmersion i.left] {i' : U' ⟶ X} [IsOpenImmersion i'.left]
  {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
  [Algebra (Polynomial k) B] [IsScalarTower k (Polynomial k) B]
  [Algebra.FormallyEtale (Polynomial k) B]
  {j : (Spec (.of B)).asOver (Spec (.of k)) ⟶ U} [IsIso j]
  {j' : (Spec (.of B')).asOver (Spec (.of k)) ⟶ U'}
  {γ : B →ₐ[k] B'} {D : Derivation k B B} {D' : Derivation k B' B'} {e : B'}
  {r : AffineRestriction (restrictObj i A).toBunPoint.torsor (prodChart j A.toBunPoint.algebra)}
  {δ : Derivation k r.torsor.A r.torsor.A}
  {r' : AffineRestriction (restrictObj i' A).toBunPoint.torsor
    (prodChart j' A.toBunPoint.algebra)}
  {δ' : Derivation k r'.torsor.A r'.torsor.A}
  {g : (nerve (LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))) : SSet.{u + 1}) ⟶
    (localSystems U BG).points}
  {g' : (nerve (LocalSystemPoint U' ((Spec (.of H)).asOver (Spec (.of k)))) : SSet.{u + 1}) ⟶
    (localSystems U' BG).points}
  {n : ℕ} {d : Fin n → Fin n → H} {b : Module.Basis (Fin n) k (HopfAlgebra.PointDerivation k H)}
  {F : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k A.toBunPoint.algebra) γ)
    r.torsor r'.torsor}

set_option maxHeartbeats 800000 in
/-- **Restriction to an open inside another acts on loops by restriction of horizontal rows.** -/
theorem isTensorComponentsMap_loops_of_restriction [Algebra.FinitePresentation k H] (jU : U' ⟶ U)
    (h : jU ≫ i = i') (hg : IsPointFamily hρXc S i g) (hg' : IsPointFamily hρXc S i' g')
    (w : algHomEquivSpec γ ≫ j = j' ≫ jU) (hD : D (algebraMap (Polynomial k) B Polynomial.X) = 1)
    (he : ∀ a, D' (γ a) = e * γ (D a))
    (hδ : r.torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D) δ)
    (hA : (restrictObj i A).connection.HasDerivation r δ)
    (hδ' : r'.torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D') δ')
    (hFr : F.IsRestriction ((1 : A.toBunPoint.algebra) ⊗ₜ e) δ δ')
    (hb : ∀ j, HopfAlgebra.adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
    (hd : FDComod.IsComatrix (k := k) d)
    (hres : IsRestrictionDatum jU h hg hg' F)
    (t : ModuleSection (deformationsOver A.toBunPoint.algebra (localSystems U BG)
      ((restrictPoints BG i).app _ S.point))) (t' : ModuleSection (deformationsOver
        A.toBunPoint.algebra (localSystems U' BG) ((restrictPoints BG i').app _ S.point)))
    (ht : t ≫ deformationsMap (Y := localSystems U BG) (Y' := localSystems U' BG)
      (mappingFibration.precomp (chartDeRhamMap jU) BG.obj)
      (S.restrictPoints_app_of_eq jU h) = t')
    {φ : LoopComponents (deformationsOver A.toBunPoint.algebra (localSystems U BG)
        ((restrictPoints BG i).app _ S.point)) (constModules A.toBunPoint.algebra)
      (ModuleCat.of A.toBunPoint.algebra (LinearMap.ker (rowsDerivativeLinear
        (R := A.toBunPoint.algebra) (m := fun i l => antipode k (d l i)) hδ)))}
    {φ' : LoopComponents (deformationsOver A.toBunPoint.algebra (localSystems U' BG)
        ((restrictPoints BG i').app _ S.point)) (constModules A.toBunPoint.algebra)
      (ModuleCat.of A.toBunPoint.algebra (LinearMap.ker (rowsDerivativeLinear
        (R := A.toBunPoint.algebra) (m := fun i l => antipode k (d l i)) hδ')))}
    (hφ : IsRowLoops (A := restrictObj i A) hb hδ hg.classify
      (ObjectDeformation.classify_comp A.toBunPoint.algebra (bundleAlgebras U H) _ hg.proj
        hg.app_point rfl) t (φ t))
    (hφ' : IsRowLoops (A := restrictObj i' A) hb hδ' hg'.classify
      (ObjectDeformation.classify_comp A.toBunPoint.algebra (bundleAlgebras U' H) _ hg'.proj
        hg'.app_point rfl) t' (φ' t')) :
    IsTensorComponentsMap (loopsMap (deformationsMap (Y := localSystems U BG)
        (Y' := localSystems U' BG) (mappingFibration.precomp (chartDeRhamMap jU) BG.obj)
        (S.restrictPoints_app_of_eq jU h)) ht)
      (ModuleCat.ofHom (horizontalRowsMap F (fun i l => antipode k (d l i)) hδ hδ' hFr))
      (φ t) (φ' t') := by
  refine hres.elim fun L p => p.elim fun θ p => p.elim fun hL p => p.elim fun hr p =>
    p.2.2.elim fun h₀ h₀' => ?_
  exact isTensorComponentsMap_rowLoops (A := restrictObj i A) hD hδ hA hb hd hg.classify _
    (leftFibrations_nerveMap_forget_bundles rfl) hδ' L hr hL hg'.classify _
    (leftFibrations_deformationsOver (S.proj_restrictPoints i')) _ h₀ h₀'.1 h₀'.2.1 h₀'.2.2 w he
    p.1 p.2.1 hFr t t' ht hφ hφ'

end Restriction

attribute [local instance] isSeparated_specHom

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {BG : Prestack k}
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  {ρX : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
  {hρX : ρX ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
  {hρXc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρX =
    pullback.fst (schemeDeRham X).obj.hom (𝟙 _)}
  {S : PointLift A BG ψ hρX} {C : TwoChartCover X.hom}
  [Algebra (Polynomial k) C.toTwoChartCurve.A₀]
  [IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₀]
  [Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₀]
  [Algebra (Polynomial k) C.toTwoChartCurve.A₁]
  [IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₁]
  [Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₁]
  [Algebra (Polynomial k) C.toTwoChartCurve.A]
  [IsScalarTower k (Polynomial k) C.toTwoChartCurve.A]
  [Algebra.Etale (Polynomial k) C.toTwoChartCurve.A]

namespace CurveRowCharts

variable (P : CurveRowCharts hρXc S C) {n : ℕ} (d : Fin n → Fin n → H)

/-- The horizontal rows on the first chart. -/
abbrev horizontal₀ : ModuleCat.{u} A.toBunPoint.algebra :=
  ModuleCat.of A.toBunPoint.algebra
    (LinearMap.ker (rowsDerivativeLinear (m := fun i l => antipode k (d l i)) P.hδ₀))

/-- The horizontal rows on the second chart. -/
abbrev horizontal₁ : ModuleCat.{u} A.toBunPoint.algebra :=
  ModuleCat.of A.toBunPoint.algebra
    (LinearMap.ker (rowsDerivativeLinear (m := fun i l => antipode k (d l i)) P.hδ₁))

/-- The horizontal rows on the intersection. -/
abbrev horizontal : ModuleCat.{u} A.toBunPoint.algebra :=
  ModuleCat.of A.toBunPoint.algebra
    (LinearMap.ker (rowsDerivativeLinear (m := fun i l => antipode k (d l i)) P.hδ))

end CurveRowCharts

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- **Loops on the charts**, compatible with restriction, with contractible loops. -/
theorem CurveRowCharts.exists_loops (P : CurveRowCharts hρXc S C) {n : ℕ}
    (b : Module.Basis (Fin n) k (adjointComodule k H)) (hK : IsField A.toBunPoint.algebra)
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm))) :
    let d := FDComod.coeff (adjointComodule k H) b
    ∃ (ψ₀ : LoopComponents (deformationsFst S C) (constModules A.toBunPoint.algebra)
        (P.horizontal₀ d))
      (ψ₁ : LoopComponents (deformationsSnd S C) (constModules A.toBunPoint.algebra)
        (P.horizontal₁ d))
      (ψ₂ : LoopComponents (deformationsInter S C) (constModules A.toBunPoint.algebra)
        (P.horizontal d)),
      (∀ t, IsTensorComponents (constModules A.toBunPoint.algebra) (P.horizontal₀ d) (ψ₀ t)) ∧
      (∀ t, IsTensorComponents (constModules A.toBunPoint.algebra) (P.horizontal₁ d) (ψ₁ t)) ∧
      (∀ t, IsTensorComponents (constModules A.toBunPoint.algebra) (P.horizontal d) (ψ₂ t)) ∧
      (∀ t t' (e : t ≫ deformationsInl S C = t'), IsTensorComponentsMap
        (loopsMap (deformationsInl S C) e) (ModuleCat.ofHom
          (horizontalRowsMap P.F₀ (fun i l => antipode k (d l i)) P.hδ₀ P.hδ P.hF₀r))
        (ψ₀ t) (ψ₂ t')) ∧
      ∀ t t' (e : t ≫ deformationsInr S C = t'), IsTensorComponentsMap
        (loopsMap (deformationsInr S C) e) (ModuleCat.ofHom
          (horizontalRowsMap P.F₁ (fun i l => antipode k (d l i)) P.hδ₁ P.hδ P.hF₁r))
        (ψ₁ t) (ψ₂ t') := by
  intro d
  let K := A.toBunPoint.algebra
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_charZero
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have hd : FDComod.IsComatrix (k := k) d := FDComod.isComatrix_coeff _ b
  have hb := FDComod.coact_basis (adjointComodule k H) b
  have hP₀ := leftFibrations_deformationsOver (K := K) (S.proj_restrictPoints C.ι₀)
  have hP₁ := leftFibrations_deformationsOver (K := K) (S.proj_restrictPoints C.ι₁)
  have hP := leftFibrations_deformationsOver (K := K) (S.proj_restrictPoints (chartInter C))
  have e₀ := fun t => exists_isRowLoops (A := restrictObj C.ι₀ A) hb P.hD₀ P.hδ₀ P.hg₀.classify
    (ObjectDeformation.classify_comp K (bundleAlgebras _ H) _ P.hg₀.proj P.hg₀.app_point rfl)
    P.hA₀ hd hK (leftFibrations_nerveMap_forget_bundles rfl) hP₀
    (P.hg₀.isWeakEquivalence_classify hψ) t
  have e₁ := fun t => exists_isRowLoops (A := restrictObj C.ι₁ A) hb P.hD₁ P.hδ₁ P.hg₁.classify
    (ObjectDeformation.classify_comp K (bundleAlgebras _ H) _ P.hg₁.proj P.hg₁.app_point rfl)
    P.hA₁ hd hK (leftFibrations_nerveMap_forget_bundles rfl) hP₁
    (P.hg₁.isWeakEquivalence_classify hψ) t
  have e := fun t => exists_isRowLoops (A := restrictObj (chartInter C) A) hb P.hD P.hδ
    P.hg.classify
    (ObjectDeformation.classify_comp K (bundleAlgebras _ H) _ P.hg.proj P.hg.app_point rfl)
    P.hA hd hK (leftFibrations_nerveMap_forget_bundles rfl) hP
    (P.hg.isWeakEquivalence_classify hψ) t
  refine (Classical.axiomOfChoice e₀).elim fun ψ₀ h₀ => ?_
  refine (Classical.axiomOfChoice e₁).elim fun ψ₁ h₁ => ?_
  refine (Classical.axiomOfChoice e).elim fun ψ₂ h₂ => ?_
  exact ⟨ψ₀, ψ₁, ψ₂, fun t => (h₀ t).1, fun t => (h₁ t).1, fun t => (h₂ t).1,
    fun t t' e => isTensorComponentsMap_loops_of_restriction (chartInl C) (i' := chartInter C) rfl
      P.hg₀ P.hg (j := 𝟙 _) (j' := 𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
      P.hD₀ P.he₀ P.hδ₀ P.hA₀ P.hδ P.hF₀r hb hd P.restriction₀ t t' e (h₀ t).2 (h₂ t').2,
    fun t t' e => isTensorComponentsMap_loops_of_restriction (chartInr C) (i' := chartInter C)
      C.isPullback_ι.w.symm P.hg₁ P.hg (j := 𝟙 _) (j' := 𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) P.hD₁ P.he₁ P.hδ₁ P.hA₁ P.hδ P.hF₁r
      hb hd P.restriction₁ t t' e (h₁ t).2 (h₂ t').2⟩

end LanglandsSpectral.Internal

end
