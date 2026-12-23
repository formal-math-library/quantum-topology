import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.ClosedFromClasses
import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.FormsDeformations
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.Proofs.BundleClassesPush
import Canon.Lemmas.LanglandsSpectral.LS.Proofs.BetaBundles

/-!
# The global nilpotent cone is closed

On a curve covered by two charts with coordinates, the deformations at the points of bundles with
connection have classes in forms on the overlap modulo relations; forms over reduced algebras are
classes of deformations, and along reductions to parabolic subgroups the classes of images are the
pushes along the differential.  So the global nilpotent cone is closed.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 11.1.

## Main results

* `LanglandsSpectral.exists_bundleClasses_readings`
* `LanglandsSpectral.isClosed_nilpotentSupport`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.DG DerivedGeometry.DGModule DerivedGeometry.FreeGenerators
  DerivedGeometry.Prestack AlgebraicGeometry LanglandsStatement TensorProduct
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.BunG ClassicalLanglands.Picard
open AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst
open DeRhamCrystal (IsCoordinateChart)
open HopfAlgebra (adjointComodule coadjointComodule IsParabolic)
open SSet (hoObj edgeClass)
open scoped MonoidalCategory
open InfinityCat.mappingFibration InfinityCat.LeftLocalization SSet.ArrowRetraction

noncomputable section

namespace LanglandsSpectral

open Internal

attribute [local instance] FreeGenerators.order
attribute [local instance] quasicategory_points

/-- A witness of a pair of properties gives one of two further properties. -/
theorem exists_and_and_of_exists {α β : Sort*} {U : α → Prop} {P Q R : β → Prop}
    {W : α → β → Prop} (h : ∃ a b, U a ∧ P b ∧ W a b) (hQ : ∀ a b, U a → W a b → Q b)
    (hR : ∀ a b, W a b → R b) : ∃ b, P b ∧ Q b ∧ R b :=
  h.elim fun a h => h.elim fun b h => ⟨b, h.2.1, hQ a b h.1 h.2.2, hR a b h.2.2⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {C : TwoChartCover X.hom}

set_option maxHeartbeats 1600000 in
/-- **Classes at the bundles, read by forms and at reductions**: at compared points over one
comparison of algebras there are classes of deformations that take every form over a reduced
algebra and that the differential carries to the classes of images along reductions. -/
theorem exists_bundleClasses_readings (h₀ : IsCoordinateChart C.ι₀) (h₁ : IsCoordinateChart C.ι₁)
    (h₀₁ : IsCoordinateChart (chartInter C)) (hG : HopfAlgebra.IsReductive k H)
    {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
    {ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
    {hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
    {f : Over.mk (nerveMap (propertyAlgebras (allBundles X H)) ≫
        animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj}
    {g : (nerve (allBundles X H).FullSubcategory : SSet.{u + 1}) ⟶ (localSystems X BG).points}
    (hψη : AreNaturallyEquivalentOver BG.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (Limits.pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (hρc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
      Limits.pullback.fst (schemeDeRham X).obj.hom (𝟙 _))
    (hg : IsComparedBundlePoints ψ ρ hρ f g)
    {G : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k}
    {L : (nerve (allBundles X H).FullSubcategory : SSet.{u + 1}) ⊗ Δ[1] ⟶
      (localSystems X BG).points}
    (hG₀ : SSet.ι₀ ≫ G = animatedAlgebras.ofAlgebraFunctor k)
    (hG₁ : SSet.ι₁ ≫ G = constantPoints k) (hGi : IsInvertibleTransformation G)
    (hL : L ≫ (localSystems X BG).proj = nerveMap (propertyAlgebras (allBundles X H)) ▷ Δ[1] ≫ G)
    (hL₀ : SSet.ι₀ ≫ L = f.left) (hL₁ : SSet.ι₁ ≫ L = g) :
    ∃ cls : ∀ A : BundlePoint H X, IsField A.toBunPoint.algebra → ∀ n : ℕ,
      ShiftDeformation A.toBunPoint.algebra (Fin n → A.toBunPoint.algebra) (bundlePoint g A) →
        (overlapForms C (adjointComodule k H) A ⧸ overlapRelations C (adjointComodule k H) A)
          ⊗[A.toBunPoint.algebra] (Fin n → A.toBunPoint.algebra),
      (∀ A hA, IsShiftClass (cls A hA)) ∧
      (∀ (A : BundlePoint H X) [IsReduced A.toBunPoint.algebra]
        (x : overlapForms C (adjointComodule k H) A),
        ∃ d : ShiftDeformation A.toBunPoint.algebra (Fin 1 → A.toBunPoint.algebra)
            (bundlePoint g A),
          ∀ {A' : BundlePoint H X} (m : A ⟶ A') (hA' : IsField A'.toBunPoint.algebra)
            (d' : ShiftDeformation A'.toBunPoint.algebra (Fin 1 → A'.toBunPoint.algebra)
              (bundlePoint g A')),
            d'.IsPushforward (x := resolvedDGPoint d.point) (d.map ≫ bundleMorphismClass g m)
              (resolutionProj _ ≫ shiftNat m.toBunHom.map.hom
                (coordinatewiseMap m.toBunHom.map.hom)
                (coordinatewiseMap_smul m.toBunHom.map.hom) 1) →
            ∀ x', IsInverseImageForm C (adjointComodule k H) m x x' →
              classCoordinate 0 (cls A' hA' 1 d') = Submodule.Quotient.mk x') ∧
      (∀ (H' : Type u) [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
        (π : H →ₐc[k] H') (Z' : Prestack k) (η' : classifyingPoints k H' ⟶ Z'.obj)
        (φ : Z' ⟶ BG),
        IsParabolic π → IsClassifyingStack k H' η' → IsInducedClassifyingMap π η' η φ →
        ∀ (ψ' : (ClassicalPrestack.torsors k H').animatedPoints ⟶ Z'.obj)
          (f₁ : Over.mk (nerveMap (propertyAlgebras (allBundles X H')) ≫
            animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X Z').obj)
          (g' : (nerve (allBundles X H').FullSubcategory : SSet.{u + 1}) ⟶
            (localSystems X Z').points),
        AreNaturallyEquivalentOver Z'.obj.hom
            (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H') ≫ ψ').left η'.left →
        (∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
          (Limits.pullback.map (ClassicalPrestack.torsors k H').pointsProjection
            (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) Z'.obj.hom
            (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
            ψ'.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ').symm
            ((SSet.const_comp _ _).trans (Category.id_comp _).symm))) →
        IsComparedBundlePoints ψ' ρ hρ f₁ g' →
        ∀ L' : (nerve (allBundles X H').FullSubcategory : SSet.{u + 1}) ⊗ Δ[1] ⟶
            (localSystems X Z').points,
        L' ≫ (localSystems X Z').proj =
            nerveMap (propertyAlgebras (allBundles X H')) ▷ Δ[1] ≫ G →
        SSet.ι₀ ≫ L' = f₁.left → SSet.ι₁ ≫ L' = g' →
        ∃ n : ∀ a : (fieldReductions π X).FullSubcategory,
            hoObj ((Hom.points (localSystemsMap X φ)).app _ (bundlePoint g' a.1.small)) ≅
              hoObj (bundlePoint g a.1.bundle),
          (∀ a (v : (dgPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌) b θ₀,
            dgPoints.IsEvaluationAlong (w := v) b θ₀ → dgPoints.IsEvaluationAlong
              (K := a.1.bundle.toBunPoint.algebra) (b ≫ (n a).hom) θ₀) ∧
          (∀ ⦃a a' : (fieldReductions π X).FullSubcategory⦄ (m : a ⟶ a'),
            imageClass (Hom.points (localSystemsMap X φ)) (bundleMorphismClass g' m.hom.small) ≫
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
                ∀ d' d, ShiftDeformation.IsImage (localSystemsMap X φ)
                    (n ⟨⟨B.1, Q, c', w, hc⟩, B.2⟩).hom d' d →
                  cls B.1 B.2 1 d =
                    j.rTensor (Fin 1 → B.1.toBunPoint.algebra) (cls' 1 d')) := by
  let φ₀ := h₀.2.choose
  let φ₁ := h₁.2.choose
  let φ₂ := h₀₁.2.choose
  have he₀ := h₀.2.choose_spec
  have he₁ := h₁.2.choose_spec
  have he₂ := h₀₁.2.choose_spec
  let _ := φ₀.toRingHom.toAlgebra
  let _ := φ₁.toRingHom.toAlgebra
  let _ := φ₂.toRingHom.toAlgebra
  have : IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₀ :=
    .of_algebraMap_eq fun r => (φ₀.commutes r).symm
  have : IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₁ :=
    .of_algebraMap_eq fun r => (φ₁.commutes r).symm
  have : IsScalarTower k (Polynomial k) C.toTwoChartCurve.A :=
    .of_algebraMap_eq fun r => (φ₂.commutes r).symm
  have : Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₀ := he₀
  have : Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₁ := he₁
  have : Algebra.Etale (Polynomial k) C.toTwoChartCurve.A := he₂
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType k H›
  have : Algebra.Smooth k H := hG.1
  have hμ := hG.exists_isNormalizedIntegral.choose_spec
  -- one application of a lemma over variables, so that the kernel meets each clause once
  exact exists_and_and_of_exists (exists_bundleClasses hη hψ hρc hg hG₀ hG₁ hGi hL hL₀ hL₁
      h₀ h₁ h₀₁ (Module.finBasis k (adjointComodule k H)))
    (fun _ cls hS hglued A _ x =>
      exists_deformation_class_eq hη hg hG₀ hG₁ hL hL₀ hL₁ hS _ cls hglued A x)
    fun _ cls hglued H' _ _ _ π Z' η' φ _ hη' hφ ψ' f₁ g' hψη' hψ' hg' L' hL' hL'₀ hL'₁ =>
      haveI := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType k H'›
      exists_classesPush_bundleClasses hη hη' hφ hψη hψη' hμ hψ' hρc hg' hG₀ hG₁ hGi hL hL₀
        hL₁ hL' hL'₀ hL'₁ h₀ h₁ h₀₁ hglued

variable (X) in
/-- **The global nilpotent cone is closed** at every smooth point of local systems. -/
theorem isClosed_nilpotentSupport (hG : HopfAlgebra.IsReductive k H)
    {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    (y : (smoothPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌) :
    IsClosed (nilpotentSupport X H η y) :=
  (exists_coordinateChartCover (X := X)).elim fun C h =>
    isClosed_nilpotentSupport_of_reductionClasses (C := C) hG hη
      (fun _ _ _ _ _ hψη hψ hρc hg _ _ hG₀ hG₁ hGi hL hL₀ hL₁ =>
        exists_bundleClasses_readings h.1 h.2.1 h.2.2 hG hη hψη hψ hρc hg hG₀ hG₁ hGi hL hL₀
          hL₁) y

end LanglandsSpectral

end
