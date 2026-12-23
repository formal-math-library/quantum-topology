import Canon.Lemmas.LanglandsSpectral.LS.Closed.ClosedFromDeformations
import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.BundlePoints
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.Proofs.CurveRowComponents
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.Proofs.UniformLifts
import Canon.Lemmas.LanglandsSpectral.LS.Proofs.BetaAtPoint

/-!
# Classes of the deformations at the bundles with connection

On two charts with coordinates the deformations at the point of every bundle with connection over
a field have classes in the forms on the overlap modulo relations.  They are taken through lifts
of one family: the component of a form on the overlap is that of a deformation of the bundle with
the row of the form, and a deformation glued from it has the class of the form.

## Main definitions

* `LanglandsSpectral.Internal.CurveRowCharts.HasGluedClasses`: classes given by gluing.

## Main results

* `LanglandsSpectral.Internal.CurveRowCharts.exists_gluedClasses`
* `LanglandsSpectral.Internal.exists_bundleClasses`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands.Picard DerivedGeometry InfinityCat DeRhamCrystal
open DerivedGeometry.Prestack
open ClassicalLanglands hiding associatedBundle
open InfinityCat.mappingFibration LanglandsStatement
open InfinityCat.LeftLocalization SSet.ArrowRetraction
open AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst (formsIso)
open ClassicalLanglands.LocalSystemPoint (restrictObj toAlgebra)
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open HopfAlgebra (adjointComodule antipode)
open SSet (mapπ₀ π₀)
open scoped TensorProduct

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule DerivedGeometry.rightModule
  DerivedGeometry.isCentralScalar_rightModule DerivedGeometry.squareZeroAlgebra

noncomputable section

namespace LanglandsSpectral.Internal

attribute [local instance] isSeparated_specHom

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  {ρX : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
  {hρX : ρX ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
  {hρXc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρX =
    pullback.fst (schemeDeRham X).obj.hom (𝟙 _)}
  {C : TwoChartCover X.hom}
  [Algebra (Polynomial k) C.toTwoChartCurve.A₀]
  [Algebra (Polynomial k) C.toTwoChartCurve.A₁]
  [Algebra (Polynomial k) C.toTwoChartCurve.A]
  [IsScalarTower k (Polynomial k) C.toTwoChartCurve.A]
  [Algebra.Etale (Polynomial k) C.toTwoChartCurve.A]

section Lift

variable {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
  {S : PointLift A BG ψ hρX} {n : ℕ}

/-- The squares of spaces of the deformations of a lifted point over the paths of `Kᵐ`. -/
abbrev liftSquareSpaces (S : PointLift A BG ψ hρX) (C : TwoChartCover X.hom)
    {σ : (localSystems X BG).points _⦋0⦌} (hσ : S.point = σ) (m : ℕ) :=
  chartsDeformationsSquare C A.toBunPoint.algebra
      (congrArg ((restrictPoints BG C.ι₀).app _) hσ.symm)
      (congrArg ((restrictPoints BG C.ι₁).app _) hσ.symm)
      (S.restrictPoints_app_of_eq (chartInl C) rfl)
      (S.restrictPoints_app_of_eq (chartInr C) C.isPullback_ι.w.symm) ⋙
    squareSpaces (moduleDiagram ((moduleSquares A.toBunPoint.algebra).flip.obj
      ((constModules A.toBunPoint.algebra).obj
        (ModuleCat.of A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra)))))

/-- **Classes given by gluing**: a deformation glued from the component of the class of the row of
a form on the overlap has the class of this form. -/
structure CurveRowCharts.HasGluedClasses (P : CurveRowCharts hρXc S C)
    (b : Module.Basis (Fin n) k (adjointComodule k H))
    {σ : (localSystems X BG).points _⦋0⦌} (hσ : S.point = σ)
    (φ : ∀ V : ModuleCat.{u} A.toBunPoint.algebra,
      P.classes (FDComod.coeff (adjointComodule k H) b) ⊗[A.toBunPoint.algebra] V ≃
        π₀ (objectFibre (deformationsInter S C) ((constModules A.toBunPoint.algebra).obj V)))
    (cls : ∀ m : ℕ, ShiftDeformation A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra) σ →
      (overlapForms C (adjointComodule k H) A ⧸ overlapRelations C (adjointComodule k H) A)
        ⊗[A.toBunPoint.algebra] (Fin m → A.toBunPoint.algebra)) : Prop where
  /-- A deformation glued from the component of a form tensor a vector has the class of this
  form tensor the vector. -/
  cls_eq : ∀ (m : ℕ) (d : ShiftDeformation A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra) σ)
    {y : π₀ (((liftSquareSpaces S C hσ m).obj overlapCorner).obj (op apexShape))}
    {z : π₀ (((liftSquareSpaces S C hσ m).obj gluedCorner).obj (op endShape))}
    (_ : IsGluedFrom (liftSquareSpaces S C hσ m) y z)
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
    (x : overlapForms C (adjointComodule k H) A) (v : Fin m → A.toBunPoint.algebra),
    (componentsFunctor (leftFibrations_deformationsOver (hσ ▸ S.proj_point :
        (localSystems X BG).proj.app _ σ = pointVertex A.toBunPoint.algebra))).map
      ((deloopedConstIso A.toBunPoint.algebra).hom.app
        (ModuleCat.of A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra)))
      (mapπ₀ (mapOver.evalTo
        (deformationsOver A.toBunPoint.algebra (localSystems X BG) σ).hom hve) z) =
      bridgeComponent (hσ ▸ S.proj_point :
        (localSystems X BG).proj.app _ σ = pointVertex A.toBunPoint.algebra) d →
    mapπ₀ (mapOver.evalTo (deformationsInter S C).hom hva) y =
      φ (ModuleCat.of A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra))
        (formClasses (V := adjointComodule k H) P.rX (coe_inter_eq_range C) b P.hD P.hδ
          ((formsIso A.toBunPoint.torsor (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _)
            (adjointComodule k H)).hom.hom.app
              (op (chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁)) x) ⊗ₜ v) →
    cls m d = (Submodule.Quotient.mk x :
      overlapForms C (adjointComodule k H) A ⧸ overlapRelations C (adjointComodule k H) A) ⊗ₜ v

set_option maxHeartbeats 1600000 in
/-- A deformation glued from the point of one with the row of a form tensor a vector has the class
of the form tensor the vector. -/
theorem CurveRowCharts.HasGluedClasses.apply_rows {P : CurveRowCharts hρXc S C}
    {b : Module.Basis (Fin n) k (adjointComodule k H)}
    {σ : (localSystems X BG).points _⦋0⦌} {hσ : S.point = σ}
    {φ : ∀ V : ModuleCat.{u} A.toBunPoint.algebra,
      P.classes (FDComod.coeff (adjointComodule k H) b) ⊗[A.toBunPoint.algebra] V ≃
        π₀ (objectFibre (deformationsInter S C) ((constModules A.toBunPoint.algebra).obj V))}
    (hφ : IsRowComponents (A := restrictObj (chartInter C) A) P.D P.δ
      (FDComod.coact_basis (adjointComodule k H) b) P.hδ P.hg.classify
      (ObjectDeformation.classify_comp A.toBunPoint.algebra (bundleAlgebras _ H) _ P.hg.proj
        P.hg.app_point rfl) φ)
    {cls : ∀ m : ℕ, ShiftDeformation A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra) σ →
      (overlapForms C (adjointComodule k H) A ⧸ overlapRelations C (adjointComodule k H) A)
        ⊗[A.toBunPoint.algebra] (Fin m → A.toBunPoint.algebra)}
    (h : P.HasGluedClasses b hσ φ cls) {m : ℕ}
    (d : ShiftDeformation A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra) σ)
    {y : π₀ (((liftSquareSpaces S C hσ m).obj overlapCorner).obj (op apexShape))}
    {z : π₀ (((liftSquareSpaces S C hσ m).obj gluedCorner).obj (op endShape))}
    (hz : IsGluedFrom (liftSquareSpaces S C hσ m) y z)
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
    (x : overlapForms C (adjointComodule k H) A) (v : Fin m → A.toBunPoint.algebra)
    {B : LocalSystemPoint ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k)))
      ((Spec (.of H)).asOver (Spec (.of k)))}
    {i : B ⟶ restrictObj (chartInter C) A}
    {hl : (toAlgebra _ _).IsHomLift ((squareZeroFst A.toBunPoint.algebra).app
      (ModuleCat.of A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra))) i}
    {t : (P.r.torsor.rows fun i l => antipode k (FDComod.coeff (adjointComodule k H) b l i))
      ⊗[A.toBunPoint.algebra] ↥(ModuleCat.of A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra))}
    (ht : t = (chartFormsEquiv (V := adjointComodule k H) P.rX (coe_inter_eq_range C) b P.D
      P.hD).symm ((formsIso A.toBunPoint.torsor (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _)
        (adjointComodule k H)).hom.hom.app
          (op (chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁)) x) ⊗ₜ v)
    (hB : IsRowDeformation P.D P.r P.δ (fun j => FDComod.coact_basis (adjointComodule k H) b j)
      ⟨ModuleCat.of A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra), B, i, hl⟩ t)
    (hd : (componentsFunctor (leftFibrations_deformationsOver (hσ ▸ S.proj_point :
        (localSystems X BG).proj.app _ σ = pointVertex A.toBunPoint.algebra))).map
      ((deloopedConstIso A.toBunPoint.algebra).hom.app
        (ModuleCat.of A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra)))
      (mapπ₀ (mapOver.evalTo
        (deformationsOver A.toBunPoint.algebra (localSystems X BG) σ).hom hve) z) =
      bridgeComponent (hσ ▸ S.proj_point :
        (localSystems X BG).proj.app _ σ = pointVertex A.toBunPoint.algebra) d)
    (hy : mapπ₀ (mapOver.evalTo (deformationsInter S C).hom hva) y =
      π₀.mk (classifiedPoint P.hg.classify
        (ObjectDeformation.classify_comp A.toBunPoint.algebra (bundleAlgebras _ H) _ P.hg.proj
          P.hg.app_point rfl)
        (Functor.Fiber.mk (rfl : (ObjectDeformation.forget A.toBunPoint.algebra
          (bundleAlgebras _ H) (restrictObj (chartInter C) A)).obj
            ⟨ModuleCat.of A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra), B, i, hl⟩ =
              ModuleCat.of A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra))))) :
    cls m d = (Submodule.Quotient.mk x :
      overlapForms C (adjointComodule k H) A ⧸ overlapRelations C (adjointComodule k H) A) ⊗ₜ v :=
  h.cls_eq m d hz hva hve x v hd (by subst ht; exact hy.trans (hφ _ _ hB).symm)

set_option maxHeartbeats 1600000 in
/-- **Classes given by gluing exist** at a lift over a field. -/
theorem CurveRowCharts.exists_gluedClasses
    [IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₀]
    [Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₀]
    [IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₁]
    [Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₁] (P : CurveRowCharts hρXc S C)
    (b : Module.Basis (Fin n) k (adjointComodule k H)) (hη : IsClassifyingStack k H η)
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (h₀ : IsCoordinateChart C.ι₀) (h₁ : IsCoordinateChart C.ι₁)
    (h₀₁ : IsCoordinateChart (chartInter C)) (hA : IsField A.toBunPoint.algebra)
    {σ : (localSystems X BG).points _⦋0⦌} (hσ : S.point = σ) :
    ∃ (φ : ∀ V : ModuleCat.{u} A.toBunPoint.algebra,
        P.classes (FDComod.coeff (adjointComodule k H) b) ⊗[A.toBunPoint.algebra] V ≃
          π₀ (objectFibre (deformationsInter S C) ((constModules A.toBunPoint.algebra).obj V)))
      (cls : ∀ m : ℕ, ShiftDeformation A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra) σ →
        (overlapForms C (adjointComodule k H) A ⧸ overlapRelations C (adjointComodule k H) A)
          ⊗[A.toBunPoint.algebra] (Fin m → A.toBunPoint.algebra)),
      IsTensorComponents (constModules A.toBunPoint.algebra)
          (P.classes (FDComod.coeff (adjointComodule k H) b)) φ ∧
        IsRowComponents (A := restrictObj (chartInter C) A) P.D P.δ
          (FDComod.coact_basis (adjointComodule k H) b) P.hδ P.hg.classify
          (ObjectDeformation.classify_comp A.toBunPoint.algebra (bundleAlgebras _ H) _ P.hg.proj
            P.hg.app_point rfl) φ ∧
        IsShiftClass
          (Q := overlapForms C (adjointComodule k H) A ⧸ overlapRelations C (adjointComodule k H) A)
          cls ∧
        P.HasGluedClasses b hσ φ cls := by
  subst hσ
  refine (P.exists_components b hψ).elim fun φ₀ p => p.elim fun φ₁ p => p.elim fun φ p => ?_
  let V := adjointComodule k H
  let π₀' : (formsTerm A V).obj.obj (op (chartPreimage A C.U₀)) →ₗ[A.toBunPoint.algebra]
      P.classes₀ (FDComod.coeff V b) :=
    formClasses (V := V) P.rX₀ (coe_U₀_eq_range C) b P.hD₀ P.hδ₀
  let π₁' : (formsTerm A V).obj.obj (op (chartPreimage A C.U₁)) →ₗ[A.toBunPoint.algebra]
      P.classes₁ (FDComod.coeff V b) :=
    formClasses (V := V) P.rX₁ (coe_U₁_eq_range C) b P.hD₁ P.hδ₁
  let π' : (formsTerm A V).obj.obj (op (chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁))
      →ₗ[A.toBunPoint.algebra] P.classes (FDComod.coeff V b) :=
    formClasses (V := V) P.rX (coe_inter_eq_range C) b P.hD P.hδ
  refine (exists_shiftClass_localSystems_of_legs (C := C) (V := V) (π₀' := π₀') (π₁' := π₁')
    (π := π') hη h₀ h₁ h₀₁ hA S.proj_point rfl rfl
    (S.restrictPoints_app_of_eq (chartInl C) rfl)
    (S.restrictPoints_app_of_eq (chartInr C) C.isPullback_ι.w.symm)
    (formClasses_surjective (V := V) P.rX₀ (coe_U₀_eq_range C) b P.hD₀ P.hδ₀)
    (formClasses_surjective (V := V) P.rX₁ (coe_U₁_eq_range C) b P.hD₁ P.hδ₁)
    (formClasses_surjective (V := V) P.rX (coe_inter_eq_range C) b P.hD P.hδ)
    (ker_formClasses (V := V) P.rX (coe_inter_eq_range C) b P.hD P.hδ P.hasDerivation_rX)
    ?_ ?_ p.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2).elim
    fun cls h => ⟨φ, cls, p.2.2.1, p.2.2.2.2.2.1, h.1, ⟨fun m d y z hz va ve hva hve x v hd hy =>
      h.2 m d hz hva hve x v hd hy⟩⟩
  · exact fun y => formClasses_map (V := V) P.rX₀ (coe_U₀_eq_range C) b P.hD₀ P.hδ₀ P.rX
      (coe_inter_eq_range C) inf_le_left P.hF₀X P.hD P.hδ P.hF₀r P.he₀
      (by rw [Category.id_comp, Category.id_comp]) y
  · exact fun y => formClasses_map (V := V) P.rX₁ (coe_U₁_eq_range C) b P.hD₁ P.hδ₁ P.rX
      (coe_inter_eq_range C) inf_le_right P.hF₁X P.hD P.hδ P.hF₁r P.he₁
      (by rw [Category.id_comp, Category.id_comp]; exact C.isPullback_ι.w.symm) y

end Lift

variable {f : Over.mk (nerveMap (propertyAlgebras (allBundles X H)) ≫
    animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj}
  {g : (nerve (allBundles X H).FullSubcategory : SSet.{u + 1}) ⟶ (localSystems X BG).points}
  {G : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k}
  {L : (nerve (allBundles X H).FullSubcategory : SSet.{u + 1}) ⊗ Δ[1] ⟶
    (localSystems X BG).points}

set_option maxHeartbeats 1600000 in
/-- **Classes at the bundles over fields**, through lifts of one family that end at the points of
the bundles: every bundle has such a lift, and over a field one with charts on which the classes
are given by gluing. -/
theorem exists_bundleClasses
    [IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₀]
    [Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₀]
    [IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₁]
    [Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₁] (hη : IsClassifyingStack k H η)
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (hρXc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρX =
      pullback.fst (schemeDeRham X).obj.hom (𝟙 _))
    (hg : IsComparedBundlePoints ψ ρX hρX f g)
    (hG₀ : SSet.ι₀ ≫ G = animatedAlgebras.ofAlgebraFunctor k)
    (hG₁ : SSet.ι₁ ≫ G = constantPoints k) (hGi : IsInvertibleTransformation G)
    (hL : L ≫ (localSystems X BG).proj = nerveMap (propertyAlgebras (allBundles X H)) ▷ Δ[1] ≫ G)
    (hL₀ : SSet.ι₀ ≫ L = f.left) (hL₁ : SSet.ι₁ ≫ L = g)
    (h₀ : IsCoordinateChart C.ι₀) (h₁ : IsCoordinateChart C.ι₁)
    (h₀₁ : IsCoordinateChart (chartInter C)) {n : ℕ}
    (b : Module.Basis (Fin n) k (adjointComodule k H)) :
    ∃ (fcls : FamilyClass ψ hρX f)
      (cls : ∀ A : BundlePoint H X, IsField A.toBunPoint.algebra → ∀ m : ℕ,
        ShiftDeformation A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra) (bundlePoint g A) →
          (overlapForms C (adjointComodule k H) A ⧸ overlapRelations C (adjointComodule k H) A)
            ⊗[A.toBunPoint.algebra] (Fin m → A.toBunPoint.algebra)),
      (∀ A : BundlePoint H X, ∃ S : PointLift A BG ψ hρX,
        IsUniformLift G L fcls (allBundlesObj A) S ∧ S.point = bundlePoint g A) ∧
      (∀ A hA, IsShiftClass
        (Q := overlapForms C (adjointComodule k H) A ⧸ overlapRelations C (adjointComodule k H) A)
        (cls A hA)) ∧
      ∀ (A : BundlePoint H X) (hA : IsField A.toBunPoint.algebra),
        ∃ (S : PointLift A BG ψ hρX) (_ : IsUniformLift G L fcls (allBundlesObj A) S)
          (hσ : S.point = bundlePoint g A) (P : CurveRowCharts hρXc S C)
          (φ : ∀ V : ModuleCat.{u} A.toBunPoint.algebra,
            P.classes (FDComod.coeff (adjointComodule k H) b) ⊗[A.toBunPoint.algebra] V ≃
              π₀ (objectFibre (deformationsInter S C)
                ((constModules A.toBunPoint.algebra).obj V))),
          IsTensorComponents (constModules A.toBunPoint.algebra)
              (P.classes (FDComod.coeff (adjointComodule k H) b)) φ ∧
            IsRowComponents (A := restrictObj (chartInter C) A) P.D P.δ
              (FDComod.coact_basis (adjointComodule k H) b) P.hδ P.hg.classify
              (ObjectDeformation.classify_comp A.toBunPoint.algebra (bundleAlgebras _ H) _
                P.hg.proj P.hg.app_point rfl) φ ∧
            P.HasGluedClasses b hσ φ (cls A hA) := by
  refine (exists_isUniformLift hg.classifying hG₀ hG₁ hGi hL hL₀).elim fun fcls hS => ?_
  have hpt : ∀ A : BundlePoint H X, ∃ S : PointLift A BG ψ hρX,
      IsUniformLift G L fcls (allBundlesObj A) S ∧ S.point = bundlePoint g A := fun A => by
    obtain ⟨S, hu, hp⟩ := hS (allBundlesObj A)
    exact ⟨S, hu, hp.trans (congrArg₂ (fun φ a => φ.app (op ⦋0⦌) a) hL₁
      (ComposableArrows.ext₀ rfl))⟩
  choose S hu hσ using hpt
  choose g₀ hg₀ using fun A => exists_isPointFamily hρXc (S A) C.ι₀
  choose g₁ hg₁ using fun A => exists_isPointFamily hρXc (S A) C.ι₁
  choose g₂ hg₂ using fun A => exists_isPointFamily hρXc (S A) (chartInter C)
  choose P hP using fun A => exists_curveRowCharts hρXc (S A) C (hg₀ A) (hg₁ A) (hg₂ A)
  choose φ cls hφ hrow hcls hglue using fun A hA =>
    (P A).exists_gluedClasses b hη hψ h₀ h₁ h₀₁ hA (hσ A)
  exact ⟨fcls, cls, fun A => ⟨S A, hu A, hσ A⟩, hcls, fun A hA =>
    ⟨S A, hu A, hσ A, P A, φ A hA, hφ A hA, hrow A hA, hglue A hA⟩⟩

end LanglandsSpectral.Internal

end
