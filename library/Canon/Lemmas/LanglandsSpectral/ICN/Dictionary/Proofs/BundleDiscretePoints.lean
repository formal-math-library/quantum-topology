import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramFamilies
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.BundleSections

/-!
# The points of the stack of bundles on two charts over algebras

Over ordinary algebras the maps out of the diagram of bundles into a classifying stack are the
families of torsors on two charts: their classifying map is a weak equivalence on every fibre.

## Main results

* `LanglandsSpectral.PoleChart.exists_isDiagramFamily_bundleTorsors`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.mappingFibration

noncomputable section

namespace LanglandsSpectral.PoleChart

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {X : Over (Spec (CommRingCat.of k))} (P : PoleChart X) {BG : DerivedGeometry.Prestack k}
  (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)

/-- **The discrete points of the stack of bundles are the families on two charts.** -/
theorem exists_isDiagramFamily_bundleTorsors
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm))) :
    ∃ f : Over.mk (nerveMap (ChartFamily.algebra H P.C) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
        (diagramStack P.bundleDiagram BG).obj,
      IsDiagramFamily P.bundleDiagram _ ψ (bundleTorsors H P) f ∧
        ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
          (familyAt (ChartFamily.algebra H P.C) R
            (Functor.Fiber.fiberInclusion (p := ChartFamily.algebra H P.C) (S := R))
            Functor.Fiber.fiberInclusion_comp_eq_const f) := by
  obtain ⟨f, hf⟩ := exists_isDiagramFamily P.bundleDiagram (ChartFamily.algebra H P.C) ψ
    (bundleTorsors H P) (bundleTorsors_forget (H := H) P)
  exact ⟨f, hf, fun R => hf.isWeakEquivalence_familyAt (bundleTorsors_forget (H := H) P) hψ R _ _
    (isEquivalence_curried_bundleTorsors P R)⟩

end LanglandsSpectral.PoleChart

end
