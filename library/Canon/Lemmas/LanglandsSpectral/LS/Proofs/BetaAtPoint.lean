import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.ChartInclusions
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeRhamLegs
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.LegsClasses
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.CurveChartConnectivity
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.LocalSystemsDeformations
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Pullback.Proofs.SquareAssembly
import Canon.Lemmas.LanglandsSpectral.LS.Proofs.BetaGlued

/-!
# Classes of the deformations of a local system on a curve

Let a point of the stack of local systems on a curve over a field be given with its two coordinate
charts, the components of the deformations over vector spaces on the charts and on the overlap
being the cokernels of the covariant derivative.  Then its deformations over `K ⊕ Kᵐ[1]` have
classes in the forms on the overlap modulo relations, and a deformation glued from the one of a
form on the overlap has the class of this form.

## Main results

* `LanglandsSpectral.chartsDeformationsSquare`: the square of deformations on the two charts.
* `LanglandsSpectral.exists_shiftClass_localSystems_of_legs`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.Prestack AlgebraicGeometry TensorProduct
open InfinityCat.mappingFibration (precomp)
open LanglandsStatement ClassicalLanglands.Picard DeRhamCrystal
open ClassicalLanglands hiding associatedBundle
open AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open SSet (mapπ₀)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
  {V : FDComod.{u, u} k H} {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}
  {C : TwoChartCover X.hom} {σ : (localSystems X Z).points _⦋0⦌}
  {σ₀ : (localSystems ((Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k))) Z).points _⦋0⦌}
  {σ₁ : (localSystems ((Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k))) Z).points _⦋0⦌}
  {σ₀₁ : (localSystems ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))) Z).points _⦋0⦌}
  {M₀ M₁ M : ModuleCat.{u} A.toBunPoint.algebra} {r₀ : M₀ ⟶ M} {r₁ : M₁ ⟶ M}
  {π₀' : (formsTerm A V).obj.obj (op (chartPreimage A C.U₀)) →ₗ[A.toBunPoint.algebra] M₀}
  {π₁' : (formsTerm A V).obj.obj (op (chartPreimage A C.U₁)) →ₗ[A.toBunPoint.algebra] M₁}
  {π : (formsTerm A V).obj.obj (op (chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁))
    →ₗ[A.toBunPoint.algebra] M}

/-- The square of deformations of a local system on a curve on the two charts. -/
abbrev chartsDeformationsSquare (C : TwoChartCover X.hom) (K : CommAlgCat.{u} k)
    {σ : (localSystems X Z).points _⦋0⦌}
    {σ₀ : (localSystems ((Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k))) Z).points _⦋0⦌}
    {σ₁ : (localSystems ((Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k))) Z).points _⦋0⦌}
    {σ₀₁ : (localSystems ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))) Z).points _⦋0⦌}
    (hσ₀ : (precomp (chartDeRhamMap C.ι₀) Z.obj).left.app _ σ = σ₀)
    (hσ₁ : (precomp (chartDeRhamMap C.ι₁) Z.obj).left.app _ σ = σ₁)
    (ha : (precomp (chartDeRhamMap (chartInl C)) Z.obj).left.app _ σ₀ = σ₀₁)
    (hb : (precomp (chartDeRhamMap (chartInr C)) Z.obj).left.app _ σ₁ = σ₀₁) :
    WithInitial WalkingCospan ⥤
      Over (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}) :=
  deformationsSquare K (Y := localSystems X Z)
    (X := localSystems ((Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k))) Z)
    (U := localSystems ((Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k))) Z)
    (W := localSystems ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))) Z)
    (precomp_chartDeRhamMap_comm C.isPullback_ι) hσ₀ hσ₁ ha hb

/-- **Classes of deformations at a point with legs on the charts**: forms on the overlap modulo
relations, the class of a deformation glued from a form being that of the form. -/
theorem exists_shiftClass_localSystems_of_legs
    (hη : IsClassifyingStack k H η) (h₀ : IsCoordinateChart C.ι₀) (h₁ : IsCoordinateChart C.ι₁)
    (h₀₁ : IsCoordinateChart (chartInl C ≫ C.ι₀))
    (hA : IsField A.toBunPoint.algebra)
    (hσ : (localSystems X Z).proj.app _ σ = pointVertex A.toBunPoint.algebra)
    (hσ₀ : (precomp (chartDeRhamMap C.ι₀) Z.obj).left.app _ σ = σ₀)
    (hσ₁ : (precomp (chartDeRhamMap C.ι₁) Z.obj).left.app _ σ = σ₁)
    (ha : (precomp (chartDeRhamMap (chartInl C)) Z.obj).left.app _ σ₀ = σ₀₁)
    (hb : (precomp (chartDeRhamMap (chartInr C)) Z.obj).left.app _ σ₁ = σ₀₁)
    (hπ₀ : Function.Surjective π₀') (hπ₁ : Function.Surjective π₁') (hπ : Function.Surjective π)
    (hπk : LinearMap.ker π = LinearMap.range ((A.covariantDerivative V).hom.app
      (op (chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁))).hom)
    (hπr₀ : ∀ y, π ((formsTerm A V).obj.map
      (homOfLE (inf_le_left : chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁ ≤ _)).op y) =
        r₀ (π₀' y))
    (hπr₁ : ∀ y, π ((formsTerm A V).obj.map
      (homOfLE (inf_le_right : chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁ ≤ _)).op y) =
        r₁ (π₁' y))
    {φ₀ : ∀ E : ModuleCat.{u} A.toBunPoint.algebra, M₀ ⊗[A.toBunPoint.algebra] E ≃
      π₀ (objectFibre (deformationsOver A.toBunPoint.algebra
        (localSystems ((Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k))) Z) σ₀)
          ((constModules A.toBunPoint.algebra).obj E))}
    {φ₁ : ∀ E : ModuleCat.{u} A.toBunPoint.algebra, M₁ ⊗[A.toBunPoint.algebra] E ≃
      π₀ (objectFibre (deformationsOver A.toBunPoint.algebra
        (localSystems ((Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k))) Z) σ₁)
          ((constModules A.toBunPoint.algebra).obj E))}
    {φ : ∀ E : ModuleCat.{u} A.toBunPoint.algebra, M ⊗[A.toBunPoint.algebra] E ≃
      π₀ (objectFibre (deformationsOver A.toBunPoint.algebra
        (localSystems ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))) Z) σ₀₁)
          ((constModules A.toBunPoint.algebra).obj E))}
    (hφ : IsTensorComponents (constModules A.toBunPoint.algebra) M φ)
    (hr₀ : IsTensorComponentsMap (deformationsMap _ ha) r₀ φ₀ φ)
    (hr₁ : IsTensorComponentsMap (deformationsMap _ hb) r₁ φ₁ φ) :
    ∃ cls : ∀ m : ℕ, ShiftDeformation A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra) σ →
        (overlapForms C V A ⧸ overlapRelations C V A) ⊗[A.toBunPoint.algebra]
          (Fin m → A.toBunPoint.algebra),
      IsShiftClass (Q := overlapForms C V A ⧸ overlapRelations C V A) cls ∧
      ∀ (m : ℕ) (d : ShiftDeformation A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra) σ)
        {y : π₀ (((chartsDeformationsSquare C A.toBunPoint.algebra
          hσ₀ hσ₁ ha hb ⋙ squareSpaces (moduleDiagram
            ((moduleSquares A.toBunPoint.algebra).flip.obj ((constModules A.toBunPoint.algebra).obj
              (ModuleCat.of A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra)))))).obj
                overlapCorner).obj (op apexShape))}
        {z : π₀ (((chartsDeformationsSquare C A.toBunPoint.algebra
          hσ₀ hσ₁ ha hb ⋙ squareSpaces (moduleDiagram
            ((moduleSquares A.toBunPoint.algebra).flip.obj ((constModules A.toBunPoint.algebra).obj
              (ModuleCat.of A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra)))))).obj
                gluedCorner).obj (op endShape))}
        (_ : IsGluedFrom (chartsDeformationsSquare C A.toBunPoint.algebra
          hσ₀ hσ₁ ha hb ⋙ squareSpaces (moduleDiagram
            ((moduleSquares A.toBunPoint.algebra).flip.obj ((constModules A.toBunPoint.algebra).obj
              (ModuleCat.of A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra)))))) y z)
        {va ve : (Δ[0] : SSet.{u + 1}) _⦋0⦌}
        (hva : (apexShape.{u}.hom ≫ moduleDiagram ((moduleSquares A.toBunPoint.algebra).flip.obj
          ((constModules A.toBunPoint.algebra).obj
            (ModuleCat.of A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra))))).app _ va =
          objectVertex ((constModules A.toBunPoint.algebra).obj
            (ModuleCat.of A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra))))
        (hve : (endShape.{u}.hom ≫ moduleDiagram ((moduleSquares A.toBunPoint.algebra).flip.obj
          ((constModules A.toBunPoint.algebra).obj
            (ModuleCat.of A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra))))).app _ ve =
          objectVertex ((deloopingFunctor A.toBunPoint.algebra).obj
            ((constModules A.toBunPoint.algebra).obj
              (ModuleCat.of A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra)))))
        (x : overlapForms C V A) (v : Fin m → A.toBunPoint.algebra),
        (componentsFunctor (leftFibrations_deformationsOver hσ)).map
            ((deloopedConstIso A.toBunPoint.algebra).hom.app
              (ModuleCat.of A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra)))
            (mapπ₀ (mapOver.evalTo
              (deformationsOver A.toBunPoint.algebra (localSystems X Z) σ).hom hve) z) =
          bridgeComponent hσ d →
        mapπ₀ (mapOver.evalTo (deformationsOver A.toBunPoint.algebra
            (localSystems ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))) Z) σ₀₁).hom
              hva) y =
          φ (ModuleCat.of A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra))
            (π ((formsIso A.toBunPoint.torsor (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _)
              V).hom.hom.app (op (chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁)) x) ⊗ₜ v) →
        cls m d = (Submodule.Quotient.mk x : overlapForms C V A ⧸ overlapRelations C V A) ⊗ₜ v := by
  have := h₀.1
  have := h₁.1
  have (R : Type u) [CommRing R] [Algebra k R] :
      IsSeparated ((Spec (.of R)).asOver (Spec (.of k))).hom :=
    inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k R))))
  have := locallyOfFiniteType_of_isCoordinateChart h₀
  have := locallyOfFiniteType_of_isCoordinateChart h₁
  have := locallyOfFiniteType_of_isCoordinateChart h₀₁
  have hproj₀ : (localSystems ((Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k))) Z).proj.app
      _ σ₀ = pointVertex A.toBunPoint.algebra := proj_app_map hσ₀ hσ
  have hproj₁ : (localSystems ((Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k))) Z).proj.app
      _ σ₁ = pointVertex A.toBunPoint.algebra := proj_app_map hσ₁ hσ
  obtain ⟨e, -, he⟩ := exists_classesEquiv_of_legs C A V hπ₀ hπ₁ hπ hπk hπr₀ hπr₁
  obtain ⟨cls, hcls, hval⟩ := exists_shiftClass_of_gluing (Y := localSystems X Z)
    (X := localSystems ((Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k))) Z)
    (U := localSystems ((Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k))) Z)
    (W := localSystems ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))) Z)
    (σX := σ₀) (σU := σ₁) (σW := σ₀₁) (M₁ := M₀) (M₂ := M₁) (M := M) (σ₁ := r₀) (σ₂ := r₁)
    (precomp_chartDeRhamMap_comm C.isPullback_ι)
    (isWeakEquivalence_overFibreMap_chartGluing C.isPullback_ι C.range_ι_union hη) hσ₀ hσ₁ ha hb
    hσ (isLocalOverModules_deformationsOver_localSystems hA hη _ hproj₀)
    (isLocalOverModules_deformationsOver_localSystems hA hη _ hproj₁)
    (isLocalOverModules_deformationsOver_localSystems hA hη _ (proj_app_map ha hproj₀))
    (subsingleton_π₀_deformations_suspendedModules (isPostnikovLocal_localSystems _ hη)
      (fun n => injectiveOnShift_localSystems_of_isCoordinateChart hη h₀ (by omega)) hproj₀)
    (subsingleton_π₀_deformations_suspendedModules (isPostnikovLocal_localSystems _ hη)
      (fun n => injectiveOnShift_localSystems_of_isCoordinateChart hη h₁ (by omega)) hproj₁)
    hφ hr₀ hr₁ e
  refine ⟨cls, hcls, fun m d y z hz va ve hva hve x v hd hy => ?_⟩
  refine (hval m d hz hva hve _ hd hy).trans ((LinearMap.rTensor_tmul _ _ _ _).trans ?_)
  exact congrArg (· ⊗ₜ v) (he x)

end LanglandsSpectral

end
