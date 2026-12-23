import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.BundleReading
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.Proofs.InducedClassPairings

/-!
# The global nilpotent cone is closed, from classes at bundles and their reductions

Let the deformations of the points of the bundles with connection over fields have classes with
prescribed values at the forms over reduced algebras, and at reductions to parabolics let images of
deformations have as classes the pushes along the differential.  Then the cone is closed.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 11.1.

## Main results

* `LanglandsSpectral.isClosed_nilpotentSupport_of_reductionClasses`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.DG DerivedGeometry.DGModule DerivedGeometry.FreeGenerators
  DerivedGeometry.Prestack AlgebraicGeometry LanglandsStatement TensorProduct
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.BunG
open AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst
open HopfAlgebra (adjointComodule coadjointComodule IsParabolic)
open SSet (hoObj edgeClass)
open scoped MonoidalCategory
open InfinityCat.mappingFibration InfinityCat.LeftLocalization SSet.ArrowRetraction

noncomputable section

namespace LanglandsSpectral

attribute [local instance] FreeGenerators.order
attribute [local instance] quasicategory_points

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {C : ClassicalLanglands.Picard.TwoChartCover X.hom}

-- Unifying dualities and classes on a quotient of forms is slow.
set_option maxHeartbeats 1600000 in
/-- **The global nilpotent cone is closed**, given classes of deformations at the bundles and at
their reductions to parabolic subgroups. -/
theorem isClosed_nilpotentSupport_of_reductionClasses (hG : HopfAlgebra.IsReductive k H)
    {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    (hclasses : ∀ (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
      (ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left)
      (hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _))
      (f : Over.mk (nerveMap (propertyAlgebras (allBundles X H)) ≫
          animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj)
      (g : (nerve (allBundles X H).FullSubcategory : SSet.{u + 1}) ⟶ (localSystems X BG).points),
      AreNaturallyEquivalentOver BG.obj.hom
          (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left →
      (∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
        (Limits.pullback.map (ClassicalPrestack.torsors k H).pointsProjection
          (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
          (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
          ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
          ((SSet.const_comp _ _).trans (Category.id_comp _).symm))) →
      constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
          Limits.pullback.fst (schemeDeRham X).obj.hom (𝟙 _) →
      IsComparedBundlePoints ψ ρ hρ f g →
      ∀ (G : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k)
        (L : (nerve (allBundles X H).FullSubcategory : SSet.{u + 1}) ⊗ Δ[1] ⟶
          (localSystems X BG).points),
      SSet.ι₀ ≫ G = animatedAlgebras.ofAlgebraFunctor k → SSet.ι₁ ≫ G = constantPoints k →
      IsInvertibleTransformation G →
      L ≫ (localSystems X BG).proj = nerveMap (propertyAlgebras (allBundles X H)) ▷ Δ[1] ≫ G →
      SSet.ι₀ ≫ L = f.left → SSet.ι₁ ≫ L = g →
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
          (π : H →ₐc[k] H') (Z' : Prestack k) (η' : classifyingPoints k H' ⟶ Z'.obj) (f : Z' ⟶ BG),
          IsParabolic π → IsClassifyingStack k H' η' → IsInducedClassifyingMap π η' η f →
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
                      j.rTensor (Fin 1 → B.1.toBunPoint.algebra) (cls' 1 d')))
    (y : (smoothPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌) :
    IsClosed (nilpotentSupport X H η y) := by
  refine isClosed_nilpotentSupport_of_readings (C := C) hG hη (fun ψ ρ hρ f g hψη hψ hρc hg => ?_) y
  obtain ⟨G, L, hG₀, hG₁, hGi, hL, hL₀, hL₁⟩ := hg.comparison
  exact (hclasses ψ ρ hρ f g hψη hψ hρc hg G L hG₀ hG₁ hGi hL hL₀ hL₁).imp fun cls h =>
    ⟨h.1, h.2.1, exists_reductionPairings_of_classes hG₀ hG₁ hGi hψ hρc hg cls h.2.2⟩

end LanglandsSpectral

end
