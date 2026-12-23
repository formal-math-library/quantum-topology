import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.AdjointableTransfer

/-!
# Universal left adjointability of base changes of prestacks in groupoids

The second projection of a 2-fibre product is a strict base change of the projection from the
points with an isomorphism from their image, whose nerve is a left fibration.  So its map of de
Rham prestacks is universally left adjointable with that of the first morphism.

## Main results

* `LanglandsTheory.Hecke.isUniversallyLeftAdjointable_deRhamMap_fiberProductSnd`
-/

universe u

open CategoryTheory SSet DerivedGeometry DerivedGeometry.Prestack
open DerivedGeometry.ClassicalPrestack (fiberProductSnd)

noncomputable section

namespace LanglandsTheory.Hecke

variable {k : Type u} [CommRing k] [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)] {X U V : ClassicalPrestack k}

/-- **Base change**: the projection of a 2-fibre product is universally left adjointable on de
Rham prestacks with the first morphism. -/
theorem isUniversallyLeftAdjointable_deRhamMap_fiberProductSnd
    {F : X.toBasedCategory ⥤ᵇ V.toBasedCategory}
    (H : IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap F))
    (G : U.toBasedCategory ⥤ᵇ V.toBasedCategory) :
    IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      (fiberProductSnd F (G.comp (BasedFunctor.id V.toBasedCategory)))) := by
  have h₁ : IsPointwiseEquivalence (ClassicalPrestack.deRhamMap
      (LanglandsSpectral.toImagePoints F)) :=
    ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap _
      fun R _ => LanglandsSpectral.isEquivalence_fiber_toImagePoints F R
  have hF : IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      (fiberProductSnd F (BasedFunctor.id V.toBasedCategory))) :=
    isUniversallyLeftAdjointable_iff_forall.2 fun A t => (hasKeptUniversalArrows_comp_iff h₁
      (ClassicalPrestack.deRhamMap (fiberProductSnd F (BasedFunctor.id V.toBasedCategory))) t).1
        (isUniversallyLeftAdjointable_iff_forall.1 H A t)
  exact hF.of_isPullback (ClassicalPrestack.leftFibrations_points_deRhamMap _
    (LanglandsSpectral.leftFibrations_pointsMap_imagePoints F))
    (ClassicalPrestack.isPullback_points_deRhamMap
      (LanglandsSpectral.isPullback_pointsMap_fiberProduct F G)
      ((LanglandsSpectral.deRhamMap_comp' _ _).symm.trans
        ((congrArg ClassicalPrestack.deRhamMap (LanglandsSpectral.fiberProductMap_snd F G)).trans
          (LanglandsSpectral.deRhamMap_comp' _ _))))

end LanglandsTheory.Hecke

end
