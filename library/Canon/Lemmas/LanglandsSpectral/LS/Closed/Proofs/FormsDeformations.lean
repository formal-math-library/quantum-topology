import Canon.Lemmas.LanglandsSpectral.LS.BetaPairing
import Canon.Lemmas.LanglandsSpectral.LS.Bridge.ShiftComponents
import Canon.Lemmas.LanglandsSpectral.LS.Closed.ClosedFromDeformations
import Canon.Lemmas.LanglandsSpectral.LS.Closed.FormDeformations
import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.BundlePoints
import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.DeformationFromForms
import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.DeformationTransport
import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.GluingOverAlgebra
import Canon.Lemmas.LanglandsSpectral.LS.Closed.StepVertex
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.DeformationsAlong
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.Proofs.CurveRowCharts
import Canon.Lemmas.LanglandsSpectral.LS.Proofs.BetaBundles
import Canon.Lemmas.LanglandsSpectral.LS.SingularityFibreDual

/-!
# Deformations glued from forms, with their pushforwards

A component of deformations at the apex of a square of points over an algebra is glued into a
deformation over `T ⊕ V[1]`.  Along every map of algebras and every square of points at the apex
over it, all pushforwards of this deformation are glued from the end of the square.

## Main results

* `LanglandsSpectral.exists_deformation_glued`
* `LanglandsSpectral.exists_deformation_classifiedGlued`: at a bundle with connection.
* `LanglandsSpectral.exists_deformation_class_eq`: forms over algebras as classes.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat MonoidalCategory
open CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack CommDGAlgCat
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open SSet (mapπ₀ π₀ hoObj ι₀ ι₁ overFibreMap)
open AlgebraicGeometry LanglandsStatement DeRhamCrystal ClassicalLanglands.Picard
open ClassicalLanglands hiding associatedBundle
open InfinityCat.mappingFibration (precomp)
open InfinityCat.LeftLocalization SSet.ArrowRetraction

noncomputable section

namespace LanglandsSpectral

open Internal

attribute [local instance] rightModule isCentralScalar_rightModule squareZeroAlgebra

section Glued

variable {k : Type u} [Field k] [CharZero k] {T : CommAlgCat.{u} k} {V : Type u} [AddCommGroup V]
  [Module k V] [Module T V] [Module Tᵐᵒᵖ V] [IsCentralScalar T V] [IsScalarTower k T V]
  {Y X U W : Prestack k} {a : Y.obj ⟶ X.obj} {c : Y.obj ⟶ U.obj} {f : X.obj ⟶ W.obj}
  {g : U.obj ⟶ W.obj} (h : a ≫ f = c ≫ g)
  (hlift : ∀ s, HigherCat.IsWeakEquivalence (overFibreMap (pathFibreProduct.lift a c h) s))
  {σY : Y.points _⦋0⦌} {σX : X.points _⦋0⦌} {σU : U.points _⦋0⦌} {σW : W.points _⦋0⦌}
  (ha : a.left.app _ σY = σX) (hc : c.left.app _ σY = σU) (hf : f.left.app _ σX = σW)
  (hg : g.left.app _ σU = σW) (hσY : Y.proj.app _ σY = pointVertex T)

include hlift hσY in
/-- **A component at the apex gives a deformation with glued pushforwards**: along every map of
algebras and square of points at the apex over it, every pushforward of the deformation has the
component of a point glued from the end of the square. -/
theorem exists_deformation_glued (vt : (Δ[0] : SSet.{u + 1}) _⦋0⦌)
    (x : (((deformationsSquare T h ha hc hf hg ⋙ squareSpaces (moduleDiagram
      (constantSquare T V))).obj overlapCorner).obj (op apexShape)) _⦋0⦌) :
    ∃ d : ShiftDeformation T V σY, ∀ {K : CommAlgCat.{u} k} {γ : T ⟶ K} {V' : Type u}
      [AddCommGroup V'] [Module k V'] [Module K V'] [Module Kᵐᵒᵖ V'] [IsCentralScalar K V']
      [IsScalarTower k K V'] {ψ : V →+ V'} (hψ : ∀ (t : T) (v : V), ψ (t • v) = γ.hom t • ψ v)
      {τY : Y.points _⦋0⦌} {τX : X.points _⦋0⦌} {τU : U.points _⦋0⦌} {τW : W.points _⦋0⦌}
      (ha' : a.left.app _ τY = τX) (hc' : c.left.app _ τY = τU) (hf' : f.left.app _ τX = τW)
      (hg' : g.left.app _ τU = τW) (hτY : Y.proj.app _ τY = pointVertex K)
      (ε : SSet.Edge σY τY)
      (_ : Y.proj.app _ ε.edge = ((nerve.edgeMk ((Functor.const SimplexCategoryᵒᵖ).map γ)).map
        (animatedAlgebras.ofSimplicialAlgebraFunctor k)).edge)
      {x' : (((deformationsSquare K h ha' hc' hf' hg' ⋙ squareSpaces (moduleDiagram
        (constantSquare K V'))).obj overlapCorner).obj (op apexShape)) _⦋0⦌}
      (P : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ W.points)
      {φ : constantSquare T V ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj
          (squareZeroOfModule T) ⟶
        constantSquare K V' ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj
          (squareZeroOfModule K)}
      (hφ : ∀ c, φ.app c ≫ (simplicialAugmentation K).app _ =
        (simplicialAugmentation T).app _ ≫ (Functor.const _).map γ)
      {β : (suspendedModules T).obj (ModuleCat.of T V) ⟶
        (suspendedModules K).obj (ModuleCat.of K V') ⋙ scalarsAlong γ}
      (_ : suspendedGenerator (ModuleCat.of T V) ≫ β.app _ =
        coefficientHom hψ ≫ (scalarsAlong γ).map (suspendedGenerator (ModuleCat.of K V')))
      (_ : φ.app (WithInitial.of WalkingCospan.one) ≫ Functor.whiskerRight
          ((deloopedConstIso K).hom.app (ModuleCat.of K V')) (squareZeroOfModule K) =
        Functor.whiskerRight ((deloopedConstIso T).hom.app (ModuleCat.of T V))
          (squareZeroOfModule T) ≫ semilinearExtensions β)
      (_ : P ≫ W.proj = lift (snd _ _) (lift (fst _ _) (SSet.const squareApex)) ≫
        algebraCylinder γ φ hφ)
      (_ : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 _) ≫ P =
        SSet.yonedaEquiv.symm ε.edge ≫ a.left ≫ f.left)
      (_ : ι₀ ≫ P = deformationPath ((mapOver.evalTo (deformationsOver T W σW).hom
        (shapeVertex_moduleDiagram (j := WithInitial.star) rfl (constantSquare T V) vt)).app _ x))
      (_ : ι₁ ≫ P = deformationPath ((mapOver.evalTo (deformationsOver K W τW).hom
        (shapeVertex_moduleDiagram (j := WithInitial.star) rfl (constantSquare K V') vt)).app _
          x'))
      {d' : ShiftDeformation K V' τY}
      (_ : d'.IsPushforward (x := resolvedDGPoint d.point) (d.map ≫ SSet.edgeClass ε)
        (resolutionProj _ ≫ shiftNat γ.hom ψ hψ 1)),
      ∃ z', IsGluedFrom (deformationsSquare K h ha' hc' hf' hg' ⋙ squareSpaces (moduleDiagram
          (constantSquare K V'))) (π₀.mk x') z' ∧
        (componentsFunctor (leftFibrations_deformationsOver hτY)).map
            ((deloopedConstIso K).hom.app (ModuleCat.of K V'))
            (mapπ₀ (mapOver.evalTo (deformationsOver K Y τY).hom
              (shapeVertex_moduleDiagram (j := WithInitial.of WalkingCospan.one)
                (ComposableArrows.ext₀ rfl) (constantSquare K V') vt)) z') =
          bridgeComponent hτY d' := by
  have hσX := proj_app_map ha hσY
  have hσU := proj_app_map hc hσY
  have hσW := proj_app_map hf hσX
  obtain ⟨z, hz⟩ := exists_isGluedFrom_deformationsSquare h hlift ha hc hf hg hσY
    ((Functor.const SimplexCategoryᵒᵖ).obj (ModuleCat.of T V)) (π₀.mk x)
  obtain ⟨w, hw⟩ := π₀.mk_surjective ((componentsFunctor (leftFibrations_deformationsOver hσY)).map
    ((deloopedConstIso T).hom.app (ModuleCat.of T V))
    (mapπ₀ (mapOver.evalTo (deformationsOver T Y σY).hom
      (shapeVertex_moduleDiagram (j := WithInitial.of WalkingCospan.one)
        (ComposableArrows.ext₀ rfl) (constantSquare T V) vt)) z))
  obtain ⟨d, hd⟩ := exists_corresponds_deformation hσY w
  refine ⟨d, ?_⟩
  intro K γ V' _ _ _ _ _ _ ψ hψ τY τX τU τW ha' hc' hf' hg' hτY ε hε x' P φ hφ β hβ hend hP hPε
    hP₀ hP₁ d' hd'
  have hτX := proj_app_map ha' hτY
  obtain ⟨z', e, w', hz', he, hw', hp⟩ := exists_isPushforward_of_gluedSquare hψ h ha hc hf hg hσY
    hσX hσU hσW ha' hc' hf' hg' hτY hτX (proj_app_map hc' hτY) (proj_app_map hf' hτX) ε hε P hφ
    hβ hend hP hPε hP₀ hP₁ hz (leftFibrations_deformationsOver hσY)
    (leftFibrations_deformationsOver hτY) hd hw.symm
  exact ⟨z', hz', hw'.trans ((bridgeComponent_eq hτY he).symm.trans
    ((bridgeComponent_eq_iff hτY).2 (rel_of_isPushforward hp hd')))⟩

end Glued

/-- The arrow of a deformation over a module lies over the augmentation of its extension. -/
theorem ObjectDeformation.isHomLift_fiber {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}
    {B : Type (u + 1)} [Category.{u} B] {r : B ⥤ CommAlgCat.{u} k} {A : B}
    {V : ModuleCat.{u} K} (x : (ObjectDeformation.forget K r A).Fiber V) :
    r.IsHomLift ((squareZeroFst K).app V) x.1.hom := by
  obtain ⟨x, rfl⟩ := x
  exact x.isHomLift

section Bundles

attribute [local instance] isSeparated_specHom

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  {ρX : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
  {hρX : ρX ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
  {P : ObjectProperty (LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))}
  {f : Over.mk (nerveMap (propertyAlgebras P) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj}
  {G : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k}
  {L : (nerve P.FullSubcategory : SSet.{u + 1}) ⊗ Δ[1] ⟶ (localSystems X BG).points}
  {cls : FamilyClass ψ hρX f}
  {hρXc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρX =
    pullback.fst (schemeDeRham X).obj.hom (𝟙 _)}
  {C : TwoChartCover X.hom}

/-- The end of the homotopy at a bundle is its point under uniform lifts. -/
theorem IsUniformLift.point_eq {A : P.FullSubcategory} {S : PointLift A.1 BG ψ hρX}
    (hS : IsUniformLift G L cls A S) :
    S.point = (ι₁ ≫ L).app (op ⦋0⦌) (ComposableArrows.mk₀ A) := by
  refine (congrArg (fun p : (Δ[1] : SSet.{u + 1}) ⟶ _ =>
    p.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)) hS.path_eq).trans ?_
  exact congrArg (L.app _) (Prod.ext rfl rfl)

set_option maxHeartbeats 1600000 in
/-- **A deformation on the overlap gives one at the point of the bundle with glued
pushforwards**: along a morphism of bundles and a map of deformations on the overlap over the map
of coefficients, every pushforward has the component of a point glued from the target. -/
theorem exists_deformation_classifiedGlued (hη : IsClassifyingStack k H η)
    (hG₀ : ι₀ ≫ G = animatedAlgebras.ofAlgebraFunctor k)
    (hG₁ : ι₁ ≫ G = nerveMap (Functor.const SimplexCategoryᵒᵖ : CommAlgCat.{u} k ⥤ _) ≫
      animatedAlgebras.ofSimplicialAlgebraFunctor k)
    (hL : L ≫ (localSystems X BG).proj = nerveMap (propertyAlgebras P) ▷ Δ[1] ≫ G)
    (hL₀ : ι₀ ≫ L = f.left) {A : P.FullSubcategory} {S : PointLift A.1 BG ψ hρX}
    (hS : IsUniformLift G L cls A S)
    {g₀₁ : (nerve (LocalSystemPoint ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k)))
        ((Spec (.of H)).asOver (Spec (.of k)))) : SSet.{u + 1}) ⟶
      (localSystems ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))) BG).points}
    (hg : IsPointFamily hρXc S (chartInter C) g₀₁)
    (ξ : (ObjectDeformation.forget A.1.toBunPoint.algebra
      (bundleAlgebras ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))) H)
      (LocalSystemPoint.restrictObj (chartInter C) A.1)).Fiber
        (ModuleCat.of A.1.toBunPoint.algebra (Fin 1 → A.1.toBunPoint.algebra))) :
    ∃ d : ShiftDeformation A.1.toBunPoint.algebra (Fin 1 → A.1.toBunPoint.algebra)
        ((ι₁ ≫ L).app (op ⦋0⦌) (ComposableArrows.mk₀ A)),
      ∀ {A' : P.FullSubcategory} (m : A ⟶ A') {S' : PointLift A'.1 BG ψ hρX}
        (_ : IsUniformLift G L cls A' S')
        {g' : (nerve (LocalSystemPoint ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k)))
            ((Spec (.of H)).asOver (Spec (.of k)))) : SSet.{u + 1}) ⟶
          (localSystems ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))) BG).points}
        (hg' : IsPointFamily hρXc S' (chartInter C) g')
        (ξ' : (ObjectDeformation.forget A'.1.toBunPoint.algebra
          (bundleAlgebras ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))) H)
          (LocalSystemPoint.restrictObj (chartInter C) A'.1)).Fiber
            (ModuleCat.of A'.1.toBunPoint.algebra (Fin 1 → A'.1.toBunPoint.algebra)))
        (t : ξ.1.obj ⟶ ξ'.1.obj)
        (_ : t ≫ ξ'.1.hom = ξ.1.hom ≫ (propertyRestrict P (chartInter C)).map m)
        (_ : (bundleAlgebras ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))) H).IsHomLift
          (semilinearExtension (coefficientHom (γ := m.hom.toBunHom.map)
            (coordinatewiseMap_smul m.hom.toBunHom.map.hom))) t)
        {τ₀ : (localSystems ((Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k)))
          BG).points _⦋0⦌}
        {τ₁ : (localSystems ((Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k)))
          BG).points _⦋0⦌}
        {τ : (localSystems X BG).points _⦋0⦌} (_ : S'.point = τ)
        (hτ : (localSystems X BG).proj.app _ τ = pointVertex A'.1.toBunPoint.algebra)
        (hσ₀ : (restrictPoints BG C.ι₀).app _ τ = τ₀)
        (hσ₁ : (restrictPoints BG C.ι₁).app _ τ = τ₁)
        (ha : (restrictPoints BG (chartInl C)).app _ τ₀ =
          (restrictPoints BG (chartInter C)).app _ S'.point)
        (hb : (restrictPoints BG (chartInr C)).app _ τ₁ =
          (restrictPoints BG (chartInter C)).app _ S'.point)
        (vt : (Δ[0] : SSet.{u + 1}) _⦋0⦌)
        {d' : ShiftDeformation A'.1.toBunPoint.algebra (Fin 1 → A'.1.toBunPoint.algebra) τ}
        {ε : SSet.Edge ((ι₁ ≫ L).app (op ⦋0⦌) (ComposableArrows.mk₀ A)) τ}
        (_ : ε.edge = ((nerve.edgeMk m).map (ι₁ ≫ L)).edge)
        (_ : d'.IsPushforward (x := resolvedDGPoint d.point) (d.map ≫ SSet.edgeClass ε)
          (resolutionProj _ ≫ shiftNat m.hom.toBunHom.map.hom
            (coordinatewiseMap m.hom.toBunHom.map.hom)
            (coordinatewiseMap_smul m.hom.toBunHom.map.hom) 1)),
        ∃ x' z', (mapOver.evalTo (deformationsOver A'.1.toBunPoint.algebra
            (localSystems ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))) BG)
            ((restrictPoints BG (chartInter C)).app _ S'.point)).hom
              (shapeVertex_moduleDiagram (j := WithInitial.star) rfl
                (constantSquare A'.1.toBunPoint.algebra (Fin 1 → A'.1.toBunPoint.algebra))
                vt)).app _ x' =
            classifiedPoint (p := ObjectDeformation.forget A'.1.toBunPoint.algebra _
                (LocalSystemPoint.restrictObj (chartInter C) A'.1))
              (T := constModules A'.1.toBunPoint.algebra) hg'.classify
              (ObjectDeformation.classify_comp _ _ _ hg'.proj hg'.app_point rfl) ξ' ∧
          IsGluedFrom (chartsDeformationsSquare C A'.1.toBunPoint.algebra hσ₀ hσ₁ ha hb ⋙
            squareSpaces (moduleDiagram (constantSquare A'.1.toBunPoint.algebra
              (Fin 1 → A'.1.toBunPoint.algebra)))) (π₀.mk x') z' ∧
          (componentsFunctor (leftFibrations_deformationsOver hτ)).map
              ((deloopedConstIso A'.1.toBunPoint.algebra).hom.app
                (ModuleCat.of A'.1.toBunPoint.algebra (Fin 1 → A'.1.toBunPoint.algebra)))
              (mapπ₀ (mapOver.evalTo (deformationsOver A'.1.toBunPoint.algebra
                (localSystems X BG) τ).hom
                (shapeVertex_moduleDiagram (j := WithInitial.of WalkingCospan.one)
                  (ComposableArrows.ext₀ rfl) (constantSquare A'.1.toBunPoint.algebra
                    (Fin 1 → A'.1.toBunPoint.algebra)) vt)) z') =
            bridgeComponent hτ d' := by
  rw [← hS.point_eq]
  let U := (Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))
  let T := A.1.toBunPoint.algebra
  let vt₀ : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  obtain ⟨x, hx⟩ := exists_evalTo_eq (Y := localSystems U BG)
    (σ := (restrictPoints BG (chartInter C)).app _ S.point)
    (shapeVertex_moduleDiagram (j := WithInitial.star) rfl (constantSquare T (Fin 1 → T)) vt₀)
    (classifiedPoint (p := ObjectDeformation.forget T _
        (LocalSystemPoint.restrictObj (chartInter C) A.1))
      (T := constModules T) hg.classify
      (ObjectDeformation.classify_comp _ _ _ hg.proj hg.app_point rfl) ξ)
  obtain ⟨d, hd⟩ := exists_deformation_glued (Y := localSystems X BG)
    (X := localSystems ((Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k))) BG)
    (U := localSystems ((Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k))) BG)
    (W := localSystems U BG) (V := Fin 1 → T)
    (a := precomp (chartDeRhamMap C.ι₀) BG.obj) (c := precomp (chartDeRhamMap C.ι₁) BG.obj)
    (f := precomp (chartDeRhamMap (chartInl C)) BG.obj)
    (g := precomp (chartDeRhamMap (chartInr C)) BG.obj)
    (precomp_chartDeRhamMap_comm C.isPullback_ι)
    (isWeakEquivalence_overFibreMap_chartGluing C.isPullback_ι C.range_ι_union hη)
    rfl rfl (S.restrictPoints_app_of_eq (chartInl C) rfl)
    (S.restrictPoints_app_of_eq (chartInr C) C.isPullback_ι.w.symm) S.proj_point vt₀ x
  refine ⟨d, ?_⟩
  intro A' m S' hS' g' hg' ξ' t w ht τ₀ τ₁ τ hpt hτ hσ₀ hσ₁ ha hb vt d' ε hε hd'
  subst hpt
  obtain rfl : vt = vt₀ := SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  let T' := A'.1.toBunPoint.algebra
  obtain ⟨x', hx'⟩ := exists_evalTo_eq (Y := localSystems U BG)
    (σ := (restrictPoints BG (chartInter C)).app _ S'.point)
    (shapeVertex_moduleDiagram (j := WithInitial.star) rfl (constantSquare T' (Fin 1 → T')) vt₀)
    (classifiedPoint (p := ObjectDeformation.forget T' _
        (LocalSystemPoint.restrictObj (chartInter C) A'.1))
      (T := constModules T') hg'.classify
      (ObjectDeformation.classify_comp _ _ _ hg'.proj hg'.app_point rfl) ξ')
  obtain ⟨sq, hsq, h₀, h₁, hend⟩ :=
    exists_classified_square hG₀ hG₁ hL hL₀ hS hS' hg hg' m ξ ξ' t w
  obtain ⟨φ, hφ, hφstar, β, hβ, hφend⟩ := exists_semilinearSquares
    (coefficientHom (γ := m.hom.toBunHom.map) (coordinatewiseMap_smul m.hom.toBunHom.map.hom))
  have hεproj : (localSystems X BG).proj.app _ ε.edge =
      ((nerve.edgeMk ((Functor.const SimplexCategoryᵒᵖ).map m.hom.toBunHom.map)).map
        (animatedAlgebras.ofSimplicialAlgebraFunctor k)).edge := by
    have hgp : (ι₁ ≫ L) ≫ (localSystems X BG).proj = nerveMap (propertyAlgebras P) ≫
        nerveMap (Functor.const SimplexCategoryᵒᵖ : CommAlgCat.{u} k ⥤ _) ≫
          animatedAlgebras.ofSimplicialAlgebraFunctor k := by
      rw [Category.assoc, hL, SSet.ι₁_comp_assoc, hG₁]
    rw [hε]
    refine (congrArg (fun q => q.app (op ⦋1⦌) (nerve.edgeMk m).edge) hgp).trans
      (congrArg ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋1⦌)) ?_)
    exact (congrArg _ (CategoryTheory.nerveMap_app_mk₁ _ m)).trans
      (CategoryTheory.nerveMap_app_mk₁ _ _)
  have hP : sq ≫ (localSystems U BG).proj =
      lift (snd _ _) (lift (fst _ _) (SSet.const squareApex)) ≫
        algebraCylinder m.hom.toBunHom.map φ hφ := by
    rw [algebraCylinder, ← Category.assoc, hsq]
    have hm : (bundleAlgebras U H).IsHomLift m.hom.toBunHom.map
        ((propertyRestrict P (chartInter C)).map m) :=
      IsHomLift.map (bundleAlgebras U H) ((propertyRestrict P (chartInter C)).map m)
    exact ((congrArg (· ≫ animatedAlgebras.ofSimplicialAlgebraFunctor k)
      (stepCylinder_of_isHomLift (bundleAlgebras U H)
        (coefficientHom (γ := m.hom.toBunHom.map) (coordinatewiseMap_smul m.hom.toBunHom.map.hom))
        hφstar (NatTrans.ext (funext hφ)) w (ObjectDeformation.isHomLift_fiber ξ)
        (ObjectDeformation.isHomLift_fiber ξ') ht hm)).trans
          (by simp only [Category.assoc]; rfl)).symm
  have hPε : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 _) ≫ sq =
      SSet.yonedaEquiv.symm ε.edge ≫ restrictPoints BG C.ι₀ ≫ restrictPoints BG (chartInl C) := by
    rw [hend, restrictPoints_comp]
    refine (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ restrictPoints BG (chartInter C)) ?_)
    rw [hε]
    exact SSet.yonedaEquiv_symm_comp _ _
  obtain ⟨z', hz', hz⟩ := hd (coordinatewiseMap_smul m.hom.toBunHom.map.hom) hσ₀ hσ₁ ha hb
    S'.proj_point ε hεproj sq (x' := x') (φ := φ) hφ (β := β) hβ hφend
    hP hPε (h₀.trans (congrArg deformationPath hx.symm))
    (h₁.trans (congrArg deformationPath hx'.symm)) hd'
  exact ⟨x', z', hx', hz', hz⟩

end Bundles

section Forms

open HopfAlgebra (AffineTorsor adjointComodule antipode)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open scoped TensorProduct

attribute [local instance] isSeparated_specHom AffineTorsor.rowsModule

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  {ρX : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
  {hρX : ρX ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
  {f : Over.mk (nerveMap (propertyAlgebras (allBundles X H)) ≫
      animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj}
  {g : (nerve (allBundles X H).FullSubcategory : SSet.{u + 1}) ⟶ (localSystems X BG).points}
  {G : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k}
  {L : (nerve (allBundles X H).FullSubcategory : SSet.{u + 1}) ⊗ Δ[1] ⟶
    (localSystems X BG).points}
  {famCls : FamilyClass ψ hρX f}
  {hρXc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρX =
    pullback.fst (schemeDeRham X).obj.hom (𝟙 _)}
  {C : TwoChartCover X.hom}
  [Algebra (Polynomial k) C.toTwoChartCurve.A₀]
  [IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₀]
  [Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₀]
  [Algebra (Polynomial k) C.toTwoChartCurve.A₁]
  [IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₁]
  [Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₁]
  [Algebra (Polynomial k) C.toTwoChartCurve.A]
  [IsScalarTower k (Polynomial k) C.toTwoChartCurve.A]
  [Algebra.Etale (Polynomial k) C.toTwoChartCurve.A]

/-- A composite of equal morphisms in an equal category. -/
private theorem comp_heq_comp {C C' : Type (u + 1)} {i : Category.{u} C} {i' : Category.{u} C'}
    {X Y Z : C} {X' Y' Z' : C'} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (hC : C = C') (hi : i ≍ i') (hX : X ≍ X') (hY : Y ≍ Y') (hZ : Z ≍ Z') (hf : f ≍ f')
    (hg : g ≍ g') : f ≫ g ≍ f' ≫ g' := by
  subst hC hi hX hY hZ hf hg
  rfl

set_option maxHeartbeats 1600000 in
/-- **A form over an algebra gives a deformation with the classes of its inverse images at fields**,
when the classes at fields are given by gluing on charts through uniform lifts. -/
theorem exists_deformation_class_eq [Algebra.FinitePresentation k H]
    (hη : IsClassifyingStack k H η)
    (hg : IsComparedBundlePoints ψ ρX hρX f g)
    (hG₀ : ι₀ ≫ G = animatedAlgebras.ofAlgebraFunctor k)
    (hG₁ : ι₁ ≫ G = nerveMap (Functor.const SimplexCategoryᵒᵖ : CommAlgCat.{u} k ⥤ _) ≫
      animatedAlgebras.ofSimplicialAlgebraFunctor k)
    (hL : L ≫ (localSystems X BG).proj = nerveMap (propertyAlgebras (allBundles X H)) ▷ Δ[1] ≫ G)
    (hL₀ : ι₀ ≫ L = f.left) (hL₁ : ι₁ ≫ L = g)
    (hS : ∀ A : BundlePoint H X, ∃ S : PointLift A BG ψ hρX,
      IsUniformLift G L famCls (allBundlesObj A) S ∧ S.point = bundlePoint g A)
    {n : ℕ} (b : Module.Basis (Fin n) k (adjointComodule k H))
    (cls : ∀ A : BundlePoint H X, IsField A.toBunPoint.algebra → ∀ n : ℕ,
      ShiftDeformation A.toBunPoint.algebra (Fin n → A.toBunPoint.algebra) (bundlePoint g A) →
        (overlapForms C (adjointComodule k H) A ⧸ overlapRelations C (adjointComodule k H) A)
          ⊗[A.toBunPoint.algebra] (Fin n → A.toBunPoint.algebra))
    (hglued : ∀ (A : BundlePoint H X) (hA : IsField A.toBunPoint.algebra),
      ∃ (S : PointLift A BG ψ hρX) (_ : IsUniformLift G L famCls (allBundlesObj A) S)
        (hσ : S.point = bundlePoint g A) (P : CurveRowCharts hρXc S C)
        (φ : ∀ V : ModuleCat.{u} A.toBunPoint.algebra,
          P.classes (FDComod.coeff (adjointComodule k H) b) ⊗[A.toBunPoint.algebra] V ≃
            π₀ (objectFibre (deformationsInter S C)
              ((constModules A.toBunPoint.algebra).obj V))),
        IsTensorComponents (constModules A.toBunPoint.algebra)
            (P.classes (FDComod.coeff (adjointComodule k H) b)) φ ∧
          IsRowComponents (A := LocalSystemPoint.restrictObj (chartInter C) A) P.D P.δ
            (FDComod.coact_basis (adjointComodule k H) b) P.hδ P.hg.classify
            (ObjectDeformation.classify_comp A.toBunPoint.algebra (bundleAlgebras _ H) _
              P.hg.proj P.hg.app_point rfl) φ ∧
          P.HasGluedClasses b hσ φ (cls A hA))
    (A : BundlePoint H X) (x : overlapForms C (adjointComodule k H) A) :
    ∃ d : ShiftDeformation A.toBunPoint.algebra (Fin 1 → A.toBunPoint.algebra) (bundlePoint g A),
      ∀ {A' : BundlePoint H X} (m : A ⟶ A') (hA' : IsField A'.toBunPoint.algebra)
        (d' : ShiftDeformation A'.toBunPoint.algebra (Fin 1 → A'.toBunPoint.algebra)
          (bundlePoint g A')),
        d'.IsPushforward (x := resolvedDGPoint d.point) (d.map ≫ bundleMorphismClass g m)
          (resolutionProj _ ≫ shiftNat m.toBunHom.map.hom
            (coordinatewiseMap m.toBunHom.map.hom)
            (coordinatewiseMap_smul m.toBunHom.map.hom) 1) →
        ∀ x', IsInverseImageForm C (adjointComodule k H) m x x' →
          classCoordinate 0 (cls A' hA' 1 d') = Submodule.Quotient.mk x' := by
  subst hL₁
  obtain ⟨S, hSA, -⟩ := hS A
  obtain ⟨g₀, hg₀⟩ := exists_isPointFamily hρXc S C.ι₀
  obtain ⟨g₁, hg₁⟩ := exists_isPointFamily hρXc S C.ι₁
  obtain ⟨g', hg'⟩ := exists_isPointFamily hρXc S (chartInter C)
  obtain ⟨P, -, -, -⟩ := exists_curveRowCharts hρXc S C hg₀ hg₁ hg'
  let R := (LocalSystemPoint.restrictObj (chartInter C) A).toBunPoint.algebra
  let M := ModuleCat.of R (Fin 1 → R)
  let a : M := (1 : Fin 1 → R)
  let v := overlapRow (coe_inter_eq_range C) b P.hD P.rX x
  obtain ⟨Y, h, hl, hy⟩ := exists_deformation_of_row (FDComod.coact_basis (adjointComodule k H) b)
    P.hδ P.hA P.hD M (v ⊗ₜ a)
  obtain ⟨d, hd⟩ := exists_deformation_classifiedGlued hη hG₀ hG₁ hL hL₀
    (A := allBundlesObj A) hSA P.hg
    (Functor.Fiber.mk (a := (⟨M, Y, h, hl⟩ : ObjectDeformation _ _ _)) rfl)
  refine ⟨d, ?_⟩
  intro A' m hA' d' hd' x' hx'
  obtain ⟨S', hS', hpt, P', φ, -, hrowc, hglue⟩ := hglued A' hA'
  let R' := (LocalSystemPoint.restrictObj (chartInter C) A').toBunPoint.algebra
  let M' := ModuleCat.of R' (Fin 1 → R')
  let v' := overlapRow (coe_inter_eq_range C) b P'.hD P'.rX x'
  obtain ⟨Y', h', hl', hy'⟩ := exists_deformation_of_row
    (FDComod.coact_basis (adjointComodule k H) b) P'.hδ P'.hA P'.hD M'
    (v' ⊗ₜ (1 : Fin 1 → R'))
  let β : ModuleCat.of A.toBunPoint.algebra (Fin 1 → A.toBunPoint.algebra) ⟶
      (scalarsAlong m.toBunHom.map).obj
        (ModuleCat.of A'.toBunPoint.algebra (Fin 1 → A'.toBunPoint.algebra)) :=
    coefficientHom (γ := m.toBunHom.map) (coordinatewiseMap_smul m.toBunHom.map.hom)
  have hDD : P'.D = P.D := (DerivedGeometry.DeRhamLine.existsUnique_derivation_coordinate (k := k)
    (B := C.toTwoChartCurve.A)).unique P'.hD P.hD
  have hδ' : P'.r.torsor.IsConnectionOver (baseDerivation A'.toBunPoint.algebra P.D) P'.δ :=
    hDD ▸ P'.hδ
  obtain ⟨F, hF, hFr⟩ := LocalSystemPoint.exists_hom_isRestriction
    ((LocalSystemPoint.restrict _ X (chartInter C) _).map m) P.hδ P.hA hδ' P'.hA
  let F₀ : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k A.toBunPoint.algebra)
      (AlgHom.id k C.toTwoChartCurve.A)) P.rX.torsor P.r.torsor :=
    { toAlgHom := AlgHom.id k P.r.torsor.A
      isEquivariant := (AffineTorsor.Hom.id P.r.torsor).isEquivariant
      map_algebraMap := fun c => by
        rw [Algebra.TensorProduct.map_id]
        rfl }
  let F₀' : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k A'.toBunPoint.algebra)
      (AlgHom.id k C.toTwoChartCurve.A)) P'.rX.torsor P'.r.torsor :=
    { toAlgHom := AlgHom.id k P'.r.torsor.A
      isEquivariant := (AffineTorsor.Hom.id P'.r.torsor).isEquivariant
      map_algebraMap := fun c => by
        rw [Algebra.TensorProduct.map_id]
        rfl }
  have hD : ∀ (D : Derivation k C.toTwoChartCurve.A C.toTwoChartCurve.A)
      (hD : D (algebraMap (Polynomial k) C.toTwoChartCurve.A Polynomial.X) = 1), D = P.D →
      overlapRow (coe_inter_eq_range C) b hD P'.rX x' =
        overlapRow (coe_inter_eq_range C) b P.hD P'.rX x' := by
    intro D hD e
    subst e
    rfl
  have hrow : F.mapRows v = v' := by
    refine Eq.trans ?_ ((mapRows_overlapRow m (coe_inter_eq_range C) b P.hD P.rX P'.rX
      (F₀ := F₀) (F₀' := F₀')
      (((congrArg (· ≫ _) algHomEquivSpec_id).trans (Category.id_comp _)).trans
        (chartAlongMap_point _ P.r))
      (((congrArg (· ≫ _) algHomEquivSpec_id).trans (Category.id_comp _)).trans
        (chartAlongMap_point _ P'.r))
      (hF.trans (eq_of_heq (comp_heq_comp rfl .rfl .rfl .rfl .rfl .rfl .rfl))) hx').trans
        (hD _ P'.hD hDD).symm)
    rfl
  have ha' : β.hom (1 : Fin 1 → A.toBunPoint.algebra) = (1 : Fin 1 → A'.toBunPoint.algebra) :=
    funext fun _ => map_one m.toBunHom.map.hom
  have key : ∀ u (w : M'), u = v' → w = (1 : Fin 1 → R') →
      IsRowDeformation (A := LocalSystemPoint.restrictObj (chartInter C) A') P.D P'.r P'.δ
        (FDComod.coact_basis (adjointComodule k H) b) ⟨M', Y', h', hl'⟩ (u ⊗ₜ w) := by
    rintro u w rfl rfl
    exact hDD ▸ hy'
  obtain ⟨t, ht, ht'⟩ := IsRowDeformation.exists_hom_semilinearExtension P.hD
    (FDComod.coact_basis (adjointComodule k H) b)
    ((LocalSystemPoint.restrict _ X (chartInter C) _).map m)
    (x := ⟨M, Y, h, hl⟩) (x' := ⟨M', Y', h', hl'⟩) β F
    (hF.trans (eq_of_heq (comp_heq_comp rfl .rfl .rfl .rfl .rfl .rfl .rfl))) hFr hy
    (key _ _ hrow ha')
  obtain ⟨xp, z, hxp, hz, hb⟩ := hd (A' := allBundlesObj A') (ObjectProperty.homMk m) hS' P'.hg
    (Functor.Fiber.mk (a := (⟨M', Y', h', hl'⟩ : ObjectDeformation _ _ _)) rfl) t ht' ht
    hpt (hg.proj_bundlePoint A') (congrArg ((restrictPoints BG C.ι₀).app _) hpt.symm)
    (congrArg ((restrictPoints BG C.ι₁).app _) hpt.symm)
    (S'.restrictPoints_app_of_eq (chartInl C) rfl)
    (S'.restrictPoints_app_of_eq (chartInr C) C.isPullback_ι.w.symm)
    (SSet.stdSimplex.obj₀Equiv.symm 0)
    (ε := (nerve.edgeMk (ObjectProperty.homMk m : allBundlesObj A ⟶ allBundlesObj A')).map
      (ι₁ ≫ L)) rfl hd'
  rw [hglue.apply_rows hrowc (m := 1) d' (y := π₀.mk xp) (z := z) hz
    (va := SSet.stdSimplex.obj₀Equiv.symm 0)
    (ve := SSet.stdSimplex.obj₀Equiv.symm 0) _ _ x' (1 : Fin 1 → A'.toBunPoint.algebra) rfl hy' hb
    ((SSet.mapπ₀_mk _ xp).trans (congrArg π₀.mk hxp)), classCoordinate_tmul, Pi.one_apply,
    one_smul]

end Forms

end LanglandsSpectral

end
