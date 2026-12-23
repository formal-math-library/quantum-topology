import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.InducedTorsors
import Canon.Lemmas.LanglandsSpectral.TORI.EquivalentOverCalculus
import Canon.Lemmas.MainEquivalence.LeviDatum.InnerMaps
import Canon.Lemmas.SatakeTheory.DerivedFoundations.ClassifyingTorsors

/-!
# Induced maps of classifying stacks on torsors

Torsors over ordinary algebras are étale locally trivial, so a map of classifying stacks that a
homomorphism of groups induces is determined on them by its values on trivial torsors: it takes
each torsor to the induced one.

## Main results

* `DerivedGeometry.IsInducedClassifyingMap.areNaturallyEquivalentOver_torsorInduction`
-/

universe u

open CategoryTheory SSet InfinityCat DerivedGeometry.ClassicalPrestack SatakeTheory.DerivedFoundations

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {H H' : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [CommRing H'] [HopfAlgebra k H']
  [Algebra.FinitePresentation k H'] {π : H →ₐc[k] H'} {Z Z' : Prestack k}
  {η : classifyingPoints k H ⟶ Z.obj} {η' : classifyingPoints k H' ⟶ Z'.obj} {f : Z' ⟶ Z}

/-- **The map of classifying stacks of a homomorphism takes a torsor to the induced one**, for all
torsors over ordinary algebras. -/
theorem IsInducedClassifyingMap.areNaturallyEquivalentOver_torsorInduction
    (hf : IsInducedClassifyingMap π η' η f) (hη : IsClassifyingStack k H η)
    {ψ : (torsors k H).animatedPoints ⟶ Z.obj} {ψ' : (torsors k H').animatedPoints ⟶ Z'.obj}
    (hψ : AreNaturallyEquivalentOver Z.proj
      (animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (hψ' : AreNaturallyEquivalentOver Z'.proj
      (animatedPointsMap (classifyingToTorsors k H') ≫ ψ').left η'.left) :
    AreNaturallyEquivalentOver Z.proj (ψ' ≫ f.hom).left
      (animatedPointsMap (torsorInduction π) ≫ ψ).left := by
  have := animatedAlgebras.quasicategory k
  have := (show leftFibrations Z.proj from Z.property).innerFibration
  have := (show leftFibrations Z'.proj from Z'.property).innerFibration
  have : Quasicategory Z.obj.left := quasicategory_of_innerFibration Z.proj
  have := isIso_toNatTrans_app (classifyingInducedTorsors π)
  refine (isLocalAlong_classifyingToTorsors exists_isAugmentedCechConerve_conerveDiagram
    hη.2.1).areNaturallyEquivalentOver (f := ψ' ≫ f.hom)
      (f' := animatedPointsMap (torsorInduction π) ≫ ψ) hη.1 ?_
  exact LanglandsSpectral.areNaturallyEquivalentOver_trans
    (CatTransfer.areNaturallyEquivalentOver_comp_right f.hom.left (Over.w f.hom) hψ')
    (LanglandsSpectral.areNaturallyEquivalentOver_trans hf
      (LanglandsSpectral.areNaturallyEquivalentOver_trans
        (LanglandsSpectral.areNaturallyEquivalentOver_symm
          (CatTransfer.areNaturallyEquivalentOver_comp_left (classifyingPointsMap π).left hψ))
        (areNaturallyEquivalentOver_animatedPointsMap (classifyingInducedTorsors π) ψ)))

end DerivedGeometry

end
