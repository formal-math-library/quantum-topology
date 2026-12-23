import Canon.Lemmas.LanglandsSpectral.LS.BetaGroupNaturality
import Canon.Lemmas.LanglandsSpectral.LS.Closed.ClosedFromDeformations
import Canon.Lemmas.LanglandsSpectral.LS.DeRhamChartCohomology
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.Proofs.InducedPairings

/-!
# Readings of the cone from classes at the reductions

Let the deformations of the points of the bundles over fields have classes, and at every reduction
to a parabolic let an image of a deformation have as class the push of its class along the
differential.  Then, with the residue dualities, the pairings at the reductions are the restrictions
of those at the bundles, so the readings of the nilpotent cone follow.

## Main results

* `LanglandsSpectral.exists_reductionPairings_of_classes`
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat
  DerivedGeometry.Prestack CommDGAlgCat DerivedGeometry.DGModule HopfAlgebra TensorProduct
open ClassicalLanglands hiding associatedBundle
open LanglandsStatement AlgebraicGeometry.SchemeTorsor
open AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst
open ClassicalLanglands.BunG
open InfinityCat.mappingFibration InfinityCat.LeftLocalization SSet.ArrowRetraction
open scoped MonoidalCategory
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] FreeGenerators.order
attribute [local instance] quasicategory_points

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {Z : Prestack k}
  {η : classifyingPoints k H ⟶ Z.obj}

-- The forms modulo relations are modules over the algebra in two spellings.
set_option maxHeartbeats 1600000 in
/-- **The readings of the cone at the points of the bundles from classes at the reductions.** -/
theorem exists_reductionPairings_of_classes
    {G : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k}
    (hG₀ : SSet.ι₀ ≫ G = animatedAlgebras.ofAlgebraFunctor k)
    (hG₁ : SSet.ι₁ ≫ G = constantPoints k) (hGi : IsInvertibleTransformation G)
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ Z.obj}
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) Z.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    {ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
    {hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
    (hρc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
      pullback.fst (schemeDeRham X).obj.hom (𝟙 _))
    {f₀ : Over.mk (nerveMap (propertyAlgebras (allBundles X H)) ≫
        animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X Z).obj}
    {g : (nerve (allBundles X H).FullSubcategory : SSet.{u + 1}) ⟶ (localSystems X Z).points}
    (hg : IsComparedBundlePoints ψ ρ hρ f₀ g)
    {C : Picard.TwoChartCover X.hom}
    (cls : ∀ A : BundlePoint H X, IsField A.toBunPoint.algebra → ∀ i : ℕ,
      ShiftDeformation A.toBunPoint.algebra (Fin i → A.toBunPoint.algebra) (bundlePoint g A) →
        (overlapForms C (adjointComodule k H) A ⧸ overlapRelations C (adjointComodule k H) A)
          ⊗[A.toBunPoint.algebra] (Fin i → A.toBunPoint.algebra))
    (hclasses : ∀ (H' : Type u) [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
      (π : H →ₐc[k] H') (Z' : Prestack k) (η' : classifyingPoints k H' ⟶ Z'.obj) (f : Z' ⟶ Z),
      IsParabolic π → IsClassifyingStack k H' η' → IsInducedClassifyingMap π η' η f →
      ∀ (ψ' : (ClassicalPrestack.torsors k H').animatedPoints ⟶ Z'.obj)
        (f₁ : Over.mk (nerveMap (propertyAlgebras (allBundles X H')) ≫
          animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X Z').obj)
        (g' : (nerve (allBundles X H').FullSubcategory : SSet.{u + 1}) ⟶
          (localSystems X Z').points),
      AreNaturallyEquivalentOver Z'.obj.hom
          (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H') ≫ ψ').left η'.left →
      (∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
        (pullback.map (ClassicalPrestack.torsors k H').pointsProjection
          (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) Z'.obj.hom
          (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
          ψ'.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ').symm
          ((SSet.const_comp _ _).trans (Category.id_comp _).symm))) →
      IsComparedBundlePoints ψ' ρ hρ f₁ g' →
      ∀ L' : (nerve (allBundles X H').FullSubcategory : SSet.{u + 1}) ⊗ Δ[1] ⟶
          (localSystems X Z').points,
      L' ≫ (localSystems X Z').proj = nerveMap (propertyAlgebras (allBundles X H')) ▷ Δ[1] ≫ G →
      SSet.ι₀ ≫ L' = f₁.left → SSet.ι₁ ≫ L' = g' →
      ∃ n : ∀ a : (fieldReductions π X).FullSubcategory,
          hoObj ((Hom.points (localSystemsMap X f)).app _ (bundlePoint g' a.1.small)) ≅
            hoObj (bundlePoint g a.1.bundle),
        (∀ a (v : (dgPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌) b θ₀,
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
                  j.rTensor (Fin 1 → B.1.toBunPoint.algebra) (cls' 1 d')) :
    ∀ (H' : Type u) [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
      (π : H →ₐc[k] H') (Z' : Prestack k) (η' : classifyingPoints k H' ⟶ Z'.obj) (f : Z' ⟶ Z),
      IsParabolic π → IsClassifyingStack k H' η' → IsInducedClassifyingMap π η' η f →
      ∀ B : (fieldBundles X H).FullSubcategory,
      ∃ (σ' : ∀ Q : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))
          (MonoidalCategoryStruct.tensorObj X
            ((algSpec (CommRingCat.of k)).obj (op B.1.toBunPoint.algebra))),
          Q.ConnectionAlongFst → (localSystems X Z').points _⦋0⦌)
        (n : ∀ Q c' (w : TorsorMapAlong π Q B.1.toBunPoint.torsor),
          w.IsCompatible c' B.1.connection →
          (hoObj ((Hom.points (localSystemsMap X f)).app _ (σ' Q c')) ⟶ hoObj (bundlePoint g B.1))),
        (∀ Q c', (localSystems X Z').proj.app _ (σ' Q c') =
          constantVertex B.1.toBunPoint.algebra) ∧
        (∀ Q c' w hc (v : (dgPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌) a θ₀,
          dgPoints.IsEvaluationAlong (w := v) a θ₀ →
            dgPoints.IsEvaluationAlong (K := B.1.toBunPoint.algebra) (a ≫ n Q c' w hc) θ₀) ∧
        (∀ (τ : (localSystems X Z').points _⦋0⦌)
          (n' : hoObj ((Hom.points (localSystemsMap X f)).app _ τ) ⟶ hoObj (bundlePoint g B.1)),
          (localSystems X Z').proj.app _ τ = constantVertex B.1.toBunPoint.algebra →
          (∀ (v : (dgPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌) a θ₀,
            dgPoints.IsEvaluationAlong (w := v) a θ₀ →
              dgPoints.IsEvaluationAlong (K := B.1.toBunPoint.algebra) (a ≫ n') θ₀) →
          ∃ Q c' w hc, ∃ a : hoObj τ ⟶ hoObj (σ' Q c'),
            (∀ (v : (dgPoints (localSystems X Z') : SSet.{u + 1}) _⦋0⦌) b θ₀,
              dgPoints.IsEvaluationAlong (w := v) b θ₀ →
                dgPoints.IsEvaluationAlong (K := B.1.toBunPoint.algebra) (b ≫ a) θ₀) ∧
            imageClass (Hom.points (localSystemsMap X f)) a ≫ n Q c' w hc = n') ∧
        ∀ Q c' (w : TorsorMapAlong π Q B.1.toBunPoint.torsor)
          (hc : w.IsCompatible c' B.1.connection),
          ∃ β' : ∀ i : ℕ, ShiftDeformation B.1.toBunPoint.algebra
              (Fin i → B.1.toBunPoint.algebra) (σ' Q c') →
            (reductionPoint B.1 c').horizontalSections (coadjointComodule k H') →ₗ[
              B.1.toBunPoint.algebra] (Fin i → B.1.toBunPoint.algebra),
            IsDeformationPairing β' ∧ ∀ d' d,
              ShiftDeformation.IsImage (localSystemsMap X f) (n Q c' w hc) d' d →
                ∀ s, deformationPairing (localSystemDuality C (adjointComodule k H).dualEvalPairing
                    (adjointComodule k H).pairTensor_dual
                    (adjointComodule k H).bijective_dualEvalPairing B.1 B.2) (cls B.1 B.2) 1 d s =
                  β' 1 d' (reductionSections B.1 c' w hc s) :=
  exists_reductionPairings hG₀ hG₁ hGi hψ hρc hg
    fun H' _ _ _ π Z' η' f hπ hη' hf ψ' f₁ g' hψη' hψ' hg' L' hL' hL'₀ hL'₁ =>
    (hclasses H' π Z' η' f hπ hη' hf ψ' f₁ g' hψη' hψ' hg' L' hL' hL'₀ hL'₁).imp fun n h =>
      ⟨h.1, h.2.1, fun B Q c' w hc => by
        obtain ⟨j, hj, hΨ⟩ := exists_reductionClassesPush C B.1 B.2 c' w hc
        obtain ⟨cls', hcls', hclass⟩ := h.2.2 B Q c' w hc
        have := finite_horizontalSections (reductionPoint B.1 c') B.2 (adjointComodule k H').dual
        let Ψ' := localSystemDuality C (adjointComodule k H').dualEvalPairing
          (adjointComodule k H').pairTensor_dual (adjointComodule k H').bijective_dualEvalPairing
          (reductionPoint B.1 c') B.2
        refine ⟨deformationPairing Ψ' cls', hcls'.isDeformationPairing B.2 Ψ', fun d' d hd s => ?_⟩
        exact deformationPairing_eq_of_isImage hΨ (hclass j hj) hd s⟩

end LanglandsSpectral

end
