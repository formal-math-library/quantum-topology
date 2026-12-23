import Canon.Lemmas.LanglandsSpectral.LS.Nilp.Proofs.InducedBundleEdges
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.Proofs.ReductionChartFamilies
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.Proofs.ReductionClasses

/-!
# Classes at bundles with connection and at their reductions

For points of two groups over one comparison of algebras, the points of the smaller bundles of
reductions are joined to those of the bundles compatibly with evaluation and with maps of
reductions, and there are classes of deformations at the smaller bundles of which the pushes along
the differential are the classes of the images.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 11.1.

## Main results

* `LanglandsSpectral.Internal.exists_classesPush_bundleClasses`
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

attribute [local instance] quasicategory_points in
-- The classes at a reduction and at its smaller bundle unify only by unfolding sheaves of forms.
set_option maxHeartbeats 6400000 in
/-- **Classes at the bundles and at their reductions correspond by the differential**: for points
of the two groups over one comparison of algebras there are classes at the reductions of which the
pushes are the classes of the images. -/
theorem exists_classesPush_bundleClasses {f : Z ⟶ BG} {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η) (hη' : IsClassifyingStack k H' η')
    (hf : IsInducedClassifyingMap π η' η f)
    (hψη : AreNaturallyEquivalentOver BG.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (hψη' : AreNaturallyEquivalentOver Z.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H') ≫ ψ').left η'.left)
    [Algebra.Smooth k H] {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    (hψ' : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H').pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) Z.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ'.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ').symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (hρ : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρX =
      pullback.fst (schemeDeRham X).obj.hom (𝟙 _))
    {fam : Over.mk (nerveMap (propertyAlgebras (allBundles X H)) ≫
      animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj}
    {fam' : Over.mk (nerveMap (propertyAlgebras (allBundles X H')) ≫
      animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X Z).obj}
    {g : (nerve (allBundles X H).FullSubcategory : SSet.{u + 1}) ⟶ (localSystems X BG).points}
    {g' : (nerve (allBundles X H').FullSubcategory : SSet.{u + 1}) ⟶ (localSystems X Z).points}
    (hg' : IsComparedBundlePoints ψ' ρX hρX fam' g')
    {G : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k}
    (hG₀ : SSet.ι₀ ≫ G = animatedAlgebras.ofAlgebraFunctor k)
    (hG₁ : SSet.ι₁ ≫ G = constantPoints k) (hGi : IsInvertibleTransformation G)
    {L : (nerve (allBundles X H).FullSubcategory : SSet.{u + 1}) ⊗ Δ[1] ⟶
      (localSystems X BG).points}
    {L' : (nerve (allBundles X H').FullSubcategory : SSet.{u + 1}) ⊗ Δ[1] ⟶
      (localSystems X Z).points}
    (hL : L ≫ (localSystems X BG).proj = nerveMap (propertyAlgebras (allBundles X H)) ▷ Δ[1] ≫ G)
    (hL₀ : SSet.ι₀ ≫ L = fam.left) (hL₁ : SSet.ι₁ ≫ L = g)
    (hL' : L' ≫ (localSystems X Z).proj =
      nerveMap (propertyAlgebras (allBundles X H')) ▷ Δ[1] ≫ G)
    (hL'₀ : SSet.ι₀ ≫ L' = fam'.left) (hL'₁ : SSet.ι₁ ≫ L' = g')
    (h₀ : IsCoordinateChart C.ι₀) (h₁ : IsCoordinateChart C.ι₁)
    (h₀₁ : IsCoordinateChart (chartInter C)) {n : ℕ}
    {b : Module.Basis (Fin n) k (adjointComodule k H)} {fcls : FamilyClass ψ hρX fam}
    {cls : ∀ A : BundlePoint H X, IsField A.toBunPoint.algebra → ∀ m : ℕ,
      ShiftDeformation A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra) (bundlePoint g A) →
        (overlapForms C (adjointComodule k H) A ⧸ overlapRelations C (adjointComodule k H) A)
          ⊗[A.toBunPoint.algebra] (Fin m → A.toBunPoint.algebra)}
    (hcls : ∀ (A : BundlePoint H X) (hA : IsField A.toBunPoint.algebra),
      ∃ (S : PointLift A BG ψ hρX) (_ : IsUniformLift G L fcls (allBundlesObj A) S)
        (hσ : S.point = bundlePoint g A) (P : CurveRowCharts hρ S C)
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
          P.HasGluedClasses b hσ φ (cls A hA)) :
      ∃ n : ∀ a : (fieldReductions π X).FullSubcategory,
          hoObj ((Hom.points (localSystemsMap X f)).app _ (bundlePoint g' a.1.small)) ≅
            hoObj (bundlePoint g a.1.bundle),
        (∀ a (v : (dgPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌) b θ₀,
          dgPoints.IsEvaluationAlong (w := v) b θ₀ → dgPoints.IsEvaluationAlong
            (K := a.1.bundle.toBunPoint.algebra) (b ≫ (n a).hom) θ₀) ∧
        (∀ ⦃a a' : (fieldReductions π X).FullSubcategory⦄ (m : a ⟶ a'),
          imageClass (Hom.points (localSystemsMap X f)) (bundleMorphismClass g' m.hom.small) ≫
              (n a').hom = (n a).hom ≫ bundleMorphismClass g m.hom.bundle) ∧
        ∀ (B : (fieldBundles X H).FullSubcategory) Q c'
          (w : TorsorMapAlong π Q B.1.toBunPoint.torsor)
          (hc : w.IsCompatible c' B.1.connection),
          ∃ cls' : ∀ i : ℕ, ShiftDeformation B.1.toBunPoint.algebra
              (Fin i → B.1.toBunPoint.algebra) (bundlePoint g' (reductionPoint B.1 c')) →
            (overlapForms C (adjointComodule k H') (reductionPoint B.1 c') ⧸
              overlapRelations C (adjointComodule k H') (reductionPoint B.1 c')) ⊗[
                B.1.toBunPoint.algebra] (Fin i → B.1.toBunPoint.algebra),
            IsShiftClass cls' ∧ ∀ j : (overlapForms C (adjointComodule k H')
                  (reductionPoint B.1 c') ⧸
                overlapRelations C (adjointComodule k H') (reductionPoint B.1 c'))
                →ₗ[B.1.toBunPoint.algebra]
              (overlapForms C (adjointComodule k H) B.1 ⧸
                overlapRelations C (adjointComodule k H) B.1),
              IsClassesPush C c' w j →
              ∀ d' d, ShiftDeformation.IsImage (localSystemsMap X f)
                  (n ⟨⟨B.1, Q, c', w, hc⟩, B.2⟩).hom d' d →
                cls B.1 B.2 1 d =
                  j.rTensor (Fin 1 → B.1.toBunPoint.algebra) (cls' 1 d') := by
  subst hL₁ hL'₁
  let b' := Module.finBasis k (adjointComodule k H')
  obtain ⟨fcls', clsZ, -, hclsZ, hglueZ⟩ :=
    exists_bundleClasses hη' hψ' hρ hg' hG₀ hG₁ hGi hL' hL'₀ rfl h₀ h₁ h₀₁ b'
  obtain ⟨E, hE₀, hE₁, hE, hfam⟩ :=
    exists_reductionChartFamilies hμ hρ hη hf hψη hψη' hG₀ hG₁ hL hL₀ hL' hL'₀ fcls fcls'
  obtain ⟨n, hev, hnat, hedge⟩ := exists_bundleEdges hE₀ hE₁ hE
  refine ⟨n, hev, hnat, fun B Q c' w hc => ?_⟩
  let a : (fieldReductions π X).FullSubcategory := ⟨⟨B.1, Q, c', w, hc⟩, B.2⟩
  refine ⟨clsZ a.1.small B.2, hclsZ _ _, fun j hj d' d hd => ?_⟩
  obtain ⟨S, hS, hσ, P, φ, -, hrow, hglue⟩ := hcls B.1 B.2
  obtain ⟨S', hS', hσ', P', φ', -, hrow', hglue'⟩ := hglueZ a.1.small B.2
  obtain ⟨ε, hεE, hε, hn⟩ := hedge a
  obtain ⟨Hh, hHh₀, hHh₁, hHh, hHha⟩ :=
    hfam (chartInter C) a S' hS' S hS P'.g P'.hg P.g P.hg
  refine class_eq_classesPush_of_isImage (a := a.1) hη' P P' hσ hσ' hrow hrow'
    (hclsZ _ B.2) hglue hglue' ε hε hHh hHh₀ hHh₁ ?_ hj (hn ▸ hd)
  rw [hεE, Equiv.symm_apply_apply, Category.assoc]
  exact hHha

end LanglandsSpectral.Internal

end
