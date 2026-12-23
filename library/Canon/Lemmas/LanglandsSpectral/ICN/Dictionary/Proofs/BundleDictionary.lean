import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.FamilyPrestack
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.Proofs.BundleDiscretePoints
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ClassicalSquare

/-!
# The dictionary of the stack of bundles on two charts

The prestack in groupoids of families of torsors on two charts maps to the stack of maps out of the
diagram of bundles by weak equivalences of the fibres over ordinary algebras.

## Main results

* `LanglandsSpectral.PoleChart.exists_bundleDictionary`
-/

universe u

open CategoryTheory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsSpectral.PoleChart

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {X : Over (Spec (CommRingCat.of k))} (P : PoleChart X) {BG : DerivedGeometry.Prestack k}
  (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)

/-- **The dictionary of bundles on two charts.** -/
theorem exists_bundleDictionary
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm))) :
    ∃ f : (chartFamilies H P.C).animatedPoints ⟶ (diagramStack P.bundleDiagram BG).obj,
      IsDiagramFamily P.bundleDiagram (ChartFamily.algebra H P.C) ψ (bundleTorsors H P) f ∧
      ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
        (pullback.map (chartFamilies H P.C).pointsProjection
          (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) (diagramStack P.bundleDiagram BG).obj.hom
          (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
          f.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w f).symm
          ((SSet.const_comp _ _).trans (Category.id_comp _).symm)) := by
  obtain ⟨f, hf, hw⟩ := exists_isDiagramFamily_bundleTorsors P ψ hψ
  exact ⟨f, hf, fun R => isWeakEquivalence_fibre_of_fibreFamily
    (P := chartFamilies H P.C) f R (hw R)⟩

end LanglandsSpectral.PoleChart

end
