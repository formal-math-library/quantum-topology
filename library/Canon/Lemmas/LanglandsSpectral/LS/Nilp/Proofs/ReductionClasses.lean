import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.ImageClasses
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.CompatibleDerivations
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.Proofs.InducedBundleEdges
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.Proofs.InducedClassPairings
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.Proofs.ReductionSquares
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionRestriction
import Canon.Lemmas.LanglandsSpectral.LS.Proofs.BetaBundles

/-!
# Classes of images of deformations along reductions

At a reduction of a bundle with connection over a field, let the classes of deformations of both
bundles be given by gluing on two charts, and let a homotopy of families on the overlap restrict
at the reduction to a path between the points.  Then the class of an image along the path is the
push of the class along the differential.

## Main results

* `LanglandsSpectral.Internal.class_eq_classesPush_of_isImage`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands.Picard DerivedGeometry InfinityCat DeRhamCrystal
open DerivedGeometry.Prestack CommDGAlgCat
open ClassicalLanglands hiding associatedBundle
open InfinityCat.mappingFibration LanglandsStatement
open InfinityCat.LeftLocalization hiding edgeClass
open SSet.ArrowRetraction
open AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst
open ClassicalLanglands.LocalSystemPoint (restrictObj restrictMap toAlgebra)
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open HopfAlgebra (adjointComodule antipode)
open SSet (edgeClass hoObj mapπ₀ π₀)
open scoped TensorProduct

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule DerivedGeometry.rightModule
  DerivedGeometry.isCentralScalar_rightModule DerivedGeometry.squareZeroAlgebra

noncomputable section

namespace LanglandsSpectral.Internal

attribute [local instance] isSeparated_specHom

/-- Restriction commutes with the map of local systems of a map of prestacks. -/
theorem precomp_localSystemsMap {k : Type u} [Field k] {X U : Over (Spec (CommRingCat.of k))}
    (i : U ⟶ X) {Z BG : Prestack k} (f : Z ⟶ BG) :
    mappingFibration.precomp (chartDeRhamMap i) Z.obj ≫ (localSystemsMap U f).hom =
      (localSystemsMap X f).hom ≫ mappingFibration.precomp (chartDeRhamMap i) BG.obj :=
  Over.OverMorphism.ext (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    congrArg (MappingSimplex.mk _) (Category.assoc _ _ _)))

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H H' : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H'] [Algebra.FinitePresentation k H']
  {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {BG Z : Prestack k} {η' : classifyingPoints k H' ⟶ Z.obj}
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  {ψ' : (ClassicalPrestack.torsors k H').animatedPoints ⟶ Z.obj}
  {ρX : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
  {hρX : ρX ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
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

set_option maxHeartbeats 800000 in
omit [IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₀]
  [Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₀]
  [IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₁]
  [Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₁] in
/-- Gluing clauses at a vector field equal to the chosen one. -/
theorem CurveRowCharts.HasGluedClasses.apply_of_eq
    {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {S : PointLift A BG ψ hρX}
    {P : CurveRowCharts hρXc S C} {n : ℕ} {b : Module.Basis (Fin n) k (adjointComodule k H)}
    {σ : (localSystems X BG).points _⦋0⦌} {hσ : S.point = σ}
    {φ : ∀ V : ModuleCat.{u} A.toBunPoint.algebra,
      P.classes (FDComod.coeff (adjointComodule k H) b) ⊗[A.toBunPoint.algebra] V ≃
        π₀ (objectFibre (deformationsInter S C) ((constModules A.toBunPoint.algebra).obj V))}
    {cls : ∀ m : ℕ, ShiftDeformation A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra) σ →
      (overlapForms C (adjointComodule k H) A ⧸ overlapRelations C (adjointComodule k H) A)
        ⊗[A.toBunPoint.algebra] (Fin m → A.toBunPoint.algebra)}
    (h : P.HasGluedClasses b hσ φ cls)
    {D : Derivation k C.toTwoChartCurve.A C.toTwoChartCurve.A} (hPD : P.D = D)
    (hD : D (algebraMap (Polynomial k) C.toTwoChartCurve.A Polynomial.X) = 1)
    (hδ : P.r.torsor.IsConnectionOver
      (LanglandsStatement.ProjectiveLine.baseDerivation A.toBunPoint.algebra D) P.δ)
    {m : ℕ} (d : ShiftDeformation A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra) σ)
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
    (hdz : (componentsFunctor (leftFibrations_deformationsOver (hσ ▸ S.proj_point :
        (localSystems X BG).proj.app _ σ = pointVertex A.toBunPoint.algebra))).map
      ((deloopedConstIso A.toBunPoint.algebra).hom.app
        (ModuleCat.of A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra)))
      (mapπ₀ (mapOver.evalTo
        (deformationsOver A.toBunPoint.algebra (localSystems X BG) σ).hom hve) z) =
      bridgeComponent (hσ ▸ S.proj_point :
        (localSystems X BG).proj.app _ σ = pointVertex A.toBunPoint.algebra) d)
    (hy : mapπ₀ (mapOver.evalTo (deformationsInter S C).hom hva) y =
      φ (ModuleCat.of A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra))
        ((formClasses (V := adjointComodule k H) P.rX (coe_inter_eq_range C) b hD hδ ∘ₗ
          ((formsIso A.toBunPoint.torsor (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _)
            (adjointComodule k H)).hom.hom.app
              (op (chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁))).hom) x ⊗ₜ v)) :
    cls m d = (Submodule.Quotient.mk x :
      overlapForms C (adjointComodule k H) A ⧸ overlapRelations C (adjointComodule k H) A) ⊗ₜ
        v := by
  subst hPD
  have h := h.cls_eq
  with_reducible_and_instances exact h m d hz hva hve x v hdz hy

-- Forms on the overlap and on the chart agree only after the sheaves of forms are unfolded.
set_option maxHeartbeats 1600000 in
omit [IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₀]
  [Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₀]
  [IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₁]
  [Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₁] in
/-- Each form of a reduction corresponds to one of the bundle, in the classes of forms by `j` and in
those of rows by the differential. -/
private theorem exists_differentialRowClasses_eq {a : Reduction π X}
    {S : PointLift a.bundle BG ψ hρX} {S' : PointLift a.small Z ψ' hρX}
    (P : CurveRowCharts hρXc S C) (P' : CurveRowCharts hρXc S' C) {n n' : ℕ}
    (b : Module.Basis (Fin n) k (adjointComodule k H))
    (b' : Module.Basis (Fin n') k (adjointComodule k H'))
    (hδ' : P'.r.torsor.IsConnectionOver (LanglandsStatement.ProjectiveLine.baseDerivation
      a.bundle.toBunPoint.algebra P.D) P'.δ)
    (hd : FDComod.IsComatrix (k := k)
      fun i l => antipode k (FDComod.coeff (adjointComodule k H) b l i))
    (f : HomAlong π (AlgHom.id k (a.bundle.toBunPoint.algebra ⊗[k] C.toTwoChartCurve.A))
      P.rX.torsor P'.rX.torsor) (hf : ∀ x, f.toAlgHom (P.δ x) = P'.δ (f.toAlgHom x))
    (hfX : algHomEquivSpec f.toAlgHom ≫ P.rX.point = P'.rX.point ≫ a.map.hom)
    {j : (overlapForms C (adjointComodule k H') a.small ⧸
          overlapRelations C (adjointComodule k H') a.small) →ₗ[a.bundle.toBunPoint.algebra]
        (overlapForms C (adjointComodule k H) a.bundle ⧸
          overlapRelations C (adjointComodule k H) a.bundle)}
    (hj : IsClassesPush C a.connection a.map j)
    (x' : overlapForms C (adjointComodule k H') a.small) :
    ∃ x : overlapForms C (adjointComodule k H) a.bundle,
      j ((overlapRelations C (adjointComodule k H') a.small).mkQ x') =
          (overlapRelations C (adjointComodule k H) a.bundle).mkQ x ∧
        f.differentialRowClasses (FDComod.coact_basis (adjointComodule k H) b)
            (FDComod.coact_basis (adjointComodule k H') b') hd P.hδ hδ' hf
            ((formClasses (V := adjointComodule k H') P'.rX (coe_inter_eq_range C) b' P.hD hδ' ∘ₗ
              ((formsIso a.small.toBunPoint.torsor
                (A := CommRingCat.of a.bundle.toBunPoint.algebra) (𝟙 _)
                (adjointComodule k H')).hom.hom.app
                  (op (chartPreimage a.bundle C.U₀ ⊓ chartPreimage a.bundle C.U₁))).hom) x') =
          (formClasses (V := adjointComodule k H) P.rX (coe_inter_eq_range C) b P.hD P.hδ ∘ₗ
            ((formsIso a.bundle.toBunPoint.torsor
              (A := CommRingCat.of a.bundle.toBunPoint.algebra) (𝟙 _)
              (adjointComodule k H)).hom.hom.app
                (op (chartPreimage a.bundle C.U₀ ⊓ chartPreimage a.bundle C.U₁))).hom) x := by
  refine (hj.exists_eq x').imp fun x hx => ⟨hx.2, ?_⟩
  exact (formClasses_formsIso_eq_differentialRowClasses P.rX P'.rX (coe_inter_eq_range C) b b'
    (FDComod.coact_basis (adjointComodule k H) b) (FDComod.coact_basis (adjointComodule k H') b')
    hd f P.hD P.hδ hδ' hf a.map hfX x x' hx.1).symm

-- Matching the forms on the overlap with those of the squares unfolds long types.
set_option maxHeartbeats 1600000 in
set_option linter.unusedSectionVars false in
/-- **The class of an image along a reduction is the push of the class**, at lifts of both bundles
with classes given by gluing. -/
theorem class_eq_classesPush_of_isImage {a : Reduction π X}
    (hη' : IsClassifyingStack k H' η')
    {S : PointLift a.bundle BG ψ hρX} {S' : PointLift a.small Z ψ' hρX}
    (P : CurveRowCharts hρXc S C) (P' : CurveRowCharts hρXc S' C) {n n' : ℕ}
    {b : Module.Basis (Fin n) k (adjointComodule k H)}
    {b' : Module.Basis (Fin n') k (adjointComodule k H')}
    {σ : (localSystems X BG).points _⦋0⦌} {σ' : (localSystems X Z).points _⦋0⦌}
    (hσ : S.point = σ) (hσ' : S'.point = σ')
    {φ : ∀ V : ModuleCat.{u} a.bundle.toBunPoint.algebra,
      P.classes (FDComod.coeff (adjointComodule k H) b) ⊗[a.bundle.toBunPoint.algebra] V ≃
        π₀ (objectFibre (deformationsInter S C)
          ((constModules a.bundle.toBunPoint.algebra).obj V))}
    {φ' : ∀ V : ModuleCat.{u} a.bundle.toBunPoint.algebra,
      P'.classes (FDComod.coeff (adjointComodule k H') b') ⊗[a.bundle.toBunPoint.algebra] V ≃
        π₀ (objectFibre (deformationsInter S' C)
          ((constModules a.bundle.toBunPoint.algebra).obj V))}
    (hrow : IsRowComponents (A := restrictObj (chartInter C) a.bundle) P.D P.δ
      (FDComod.coact_basis (adjointComodule k H) b) P.hδ P.hg.classify
      (ObjectDeformation.classify_comp a.bundle.toBunPoint.algebra (bundleAlgebras _ H) _
        P.hg.proj P.hg.app_point rfl) φ)
    (hrow' : IsRowComponents (A := restrictObj (chartInter C) a.small) P'.D P'.δ
      (FDComod.coact_basis (adjointComodule k H') b') P'.hδ P'.hg.classify
      (ObjectDeformation.classify_comp a.bundle.toBunPoint.algebra (bundleAlgebras _ H') _
        P'.hg.proj P'.hg.app_point rfl) φ')
    {cls : ∀ m : ℕ,
      ShiftDeformation a.bundle.toBunPoint.algebra (Fin m → a.bundle.toBunPoint.algebra) σ →
        (overlapForms C (adjointComodule k H) a.bundle ⧸
            overlapRelations C (adjointComodule k H) a.bundle)
          ⊗[a.bundle.toBunPoint.algebra] (Fin m → a.bundle.toBunPoint.algebra)}
    {cls' : ∀ m : ℕ,
      ShiftDeformation a.bundle.toBunPoint.algebra (Fin m → a.bundle.toBunPoint.algebra) σ' →
        (overlapForms C (adjointComodule k H') a.small ⧸
            overlapRelations C (adjointComodule k H') a.small)
          ⊗[a.bundle.toBunPoint.algebra] (Fin m → a.bundle.toBunPoint.algebra)}
    (hcls' : IsShiftClass cls') (hglue : P.HasGluedClasses b hσ φ cls)
    (hglue' : P'.HasGluedClasses b' hσ' φ' cls') {f : Z ⟶ BG}
    (ε : SSet.Edge ((Hom.points (localSystemsMap X f)).app _ σ') σ)
    (hε : (localSystems X BG).proj.app _ ε.edge =
      (animatedAlgebras k).σ 0 (pointVertex a.bundle.toBunPoint.algebra))
    {Hh : (nerve (Reduction π ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k)))) :
        SSet.{u + 1}) ⊗ Δ[1] ⟶
      (localSystems ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))) BG).points}
    {α : (nerve (Reduction π ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k)))) :
        SSet.{u + 1}) ⟶ animatedAlgebras k}
    (hHh : Hh ≫ (localSystems ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))) BG).proj =
      fst _ _ ≫ α)
    (hHh₀ : SSet.ι₀ ≫ Hh = nerveMap (Reduction.toSmall π _) ≫ P'.g ≫
      Hom.points (localSystemsMap _ f))
    (hHh₁ : SSet.ι₁ ≫ Hh = nerveMap (Reduction.toBundle π _) ≫ P.g)
    (hHha : lift (SSet.const (nerveEquiv.symm (a.restrictObj (chartInter C)))) (𝟙 Δ[1]) ≫ Hh =
      SSet.yonedaEquiv.symm ε.edge ≫ restrictPoints BG (chartInter C))
    {j : (overlapForms C (adjointComodule k H') a.small ⧸
          overlapRelations C (adjointComodule k H') a.small) →ₗ[a.bundle.toBunPoint.algebra]
        (overlapForms C (adjointComodule k H) a.bundle ⧸
          overlapRelations C (adjointComodule k H) a.bundle)}
    (hj : IsClassesPush C a.connection a.map j)
    {d' : ShiftDeformation a.bundle.toBunPoint.algebra
      (Fin 1 → a.bundle.toBunPoint.algebra) σ'}
    {d : ShiftDeformation a.bundle.toBunPoint.algebra
      (Fin 1 → a.bundle.toBunPoint.algebra) σ}
    (hd : d'.IsImage (localSystemsMap X f) (edgeClass ε) d) :
    cls 1 d = j.rTensor (Fin 1 → a.bundle.toBunPoint.algebra) (cls' 1 d') := by
  subst hσ hσ'
  let K := a.bundle.toBunPoint.algebra
  let U : Over (Spec (CommRingCat.of k)) :=
    (Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))
  obtain ⟨D₀, -, huniq⟩ := DerivedGeometry.DeRhamLine.existsUnique_derivation_coordinate (k := k)
    (B := C.toTwoChartCurve.A)
  have hD : P'.D = P.D := (huniq _ P'.hD).trans (huniq _ P.hD).symm
  have hδ' : P'.r.torsor.IsConnectionOver
      (LanglandsStatement.ProjectiveLine.baseDerivation K P.D) P'.δ := hD ▸ P'.hδ
  refine (exists_homAlong_of_isCompatible (r := P.r) (r' := P'.r) P.hδ hδ' P.hA P'.hA
    (a.isCompatible_restrictTorsorMap (chartInter C))).elim fun f₀ hf₀ => ?_
  have hfX : algHomEquivSpec f₀.toAlgHom ≫ P.rX.point = P'.rX.point ≫ a.map.hom :=
    (congrArg (algHomEquivSpec f₀.toAlgHom ≫ ·)
      (chartAlongMap_point (restrictMap (chartInter C) a.bundle) P.r)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (restrictMap (chartInter C) a.bundle).hom) hf₀.1).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (P'.r.point ≫ ·) (a.restrictTorsorMap_hom (chartInter C))).trans
              ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ a.map.hom)
                (chartAlongMap_point (restrictMap (chartInter C) a.small) P'.r).symm))))))
  have hrow'' : ∀ D₁, P'.D = D₁ → ∀ hδ₁ : P'.r.torsor.IsConnectionOver
      (LanglandsStatement.ProjectiveLine.baseDerivation K D₁) P'.δ,
      IsRowComponents (A := restrictObj (chartInter C) a.small) D₁ P'.δ
        (FDComod.coact_basis (adjointComodule k H') b') hδ₁ P'.hg.classify
        (ObjectDeformation.classify_comp K (bundleAlgebras _ H') _
          P'.hg.proj P'.hg.app_point rfl) φ' := by
    rintro _ rfl hδ₁
    exact hrow'
  have hd₀ := (FDComod.isComatrix_coeff (adjointComodule k H) b).transpose_antipode
  let fX : HomAlong π (AlgHom.id k (K ⊗[k] C.toTwoChartCurve.A)) P.rX.torsor P'.rX.torsor := f₀
  refine cls_eq_rTensor_of_isImage (K := K) (Y := localSystems X BG)
    (X := localSystems ((Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k))) BG)
    (U := localSystems ((Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k))) BG)
    (W := localSystems U BG) (Y' := localSystems X Z)
    (X' := localSystems ((Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k))) Z)
    (U' := localSystems ((Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k))) Z)
    (W' := localSystems U Z) (F := localSystemsMap X f)
    (φW := (localSystemsMap U f).hom)
    (precomp_chartDeRhamMap_comm (Z := BG) C.isPullback_ι) rfl rfl
    (S.restrictPoints_app_of_eq (chartInl C) rfl)
    (S.restrictPoints_app_of_eq (chartInr C) C.isPullback_ι.w.symm) S.proj_point
    (precomp_chartDeRhamMap_comm (Z := Z) C.isPullback_ι)
    (isWeakEquivalence_overFibreMap_chartGluing C.isPullback_ι C.range_ι_union hη') rfl rfl
    (S'.restrictPoints_app_of_eq (chartInl C) rfl)
    (S'.restrictPoints_app_of_eq (chartInr C) C.isPullback_ι.w.symm) S'.proj_point
    (precomp_localSystemsMap C.ι₀ f) (precomp_localSystemsMap C.ι₁ f)
    (precomp_localSystemsMap (chartInl C) f) (precomp_localSystemsMap (chartInr C) f) ε hε hcls'
    (q := (overlapRelations C (adjointComodule k H) a.bundle).mkQ)
    (q' := (overlapRelations C (adjointComodule k H') a.small).mkQ)
    (Submodule.mkQ_surjective _)
    (p := formClasses (V := adjointComodule k H) P.rX (coe_inter_eq_range C) b P.hD P.hδ ∘ₗ
      ((formsIso a.bundle.toBunPoint.torsor (A := CommRingCat.of K) (𝟙 _)
        (adjointComodule k H)).hom.hom.app
          (op (chartPreimage a.bundle C.U₀ ⊓ chartPreimage a.bundle C.U₁))).hom)
    (p' := formClasses (V := adjointComodule k H') P'.rX (coe_inter_eq_range C) b' P.hD hδ' ∘ₗ
      ((formsIso a.small.toBunPoint.torsor (A := CommRingCat.of K) (𝟙 _)
        (adjointComodule k H')).hom.hom.app
          (op (chartPreimage a.bundle C.U₀ ⊓ chartPreimage a.bundle C.U₁))).hom)
    (φ := fun t => φ _ t) (φ' := fun t => φ' _ t)
    ?_ ?_ (jR := fX.differentialRowClasses (FDComod.coact_basis (adjointComodule k H) b)
      (FDComod.coact_basis (adjointComodule k H') b') hd₀ P.hδ hδ' hf₀.2) ?_ ?_ hd
  · exact fun d y z hz va ve hva hve x v hdz hy =>
      hglue.cls_eq 1 d hz hva hve x v hdz hy
  · exact fun d y z hz va ve hva hve x v hdz hy =>
      hglue'.apply_of_eq hD P.hD hδ' d hz hva hve x v hdz hy
  · exact exists_differentialRowClasses_eq P P' b b' hδ' hd₀ fX hf₀.2 hfX hj
  · intro c₀
    refine (exists_pathSquare_of_rowClass (a := a.restrictObj (chartInter C)) P.hD
      (FDComod.coact_basis (adjointComodule k H) b) (FDComod.coact_basis (adjointComodule k H') b')
      hd₀ (r := P.r) (r' := P'.r) P.hδ P.hA hδ' P'.hA hf₀.1 hf₀.2 (localSystemsMap U f).hom
      P.hg.proj P'.hg.proj P.hg.app_point P'.hg.app_point hrow (hrow'' _ hD hδ') hHh hHh₀ hHh₁
      (ModuleCat.of K (Fin 1 → K)) c₀).elim fun w' h => h.elim fun w h => h.elim fun Hs h => ?_
    refine ⟨w', w, Hs, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.trans ?_⟩
    refine hHha.trans (congrArg (_ ≫ ·) ?_)
    exact (restrictPoints_comp BG (chartInl C) C.ι₀).symm

end LanglandsSpectral.Internal

end
