import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.FamilyPrestack
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.FamilySquare
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ClassicalLifting

/-!
# A smooth chart of bundles lifts deformations

The affine of a chart of families of torsors on two charts, affine and smooth over the stack of
bundles, lifts deformations over `T ⊕ N` in any prestack whose points over ordinary algebras are
those families.

## Main results

* `LanglandsSpectral.liftsDeformations_bundleChart`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry InfinityCat
open DerivedGeometry DerivedGeometry.Prestack
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCover)

namespace LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {R : Type u} [CommRing R]
  [Algebra k R] {TR : TwoChartTorsor H C.toTwoChartCurve R} {W : DerivedGeometry.Prestack k}

/-- **A smooth chart of bundles lifts deformations.** -/
theorem liftsDeformations_bundleChart (M : Model TR)
    (hM : (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _).IsSchematicAt
      (@IsAffineHom ⊓ @Smooth) M.obj)
    (f : (chartFamilies H C.toTwoChartCurve).animatedPoints ⟶ W.obj)
    (hf : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (chartFamilies H C.toTwoChartCurve).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) W.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
        f.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w f).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm))) :
    LiftsDeformations (Over.homMk (chartMap W (classicalPoint f
        (⟨CommAlgCat.of k R, TR⟩ : ChartFamily H C.toTwoChartCurve)).pt) :
      Over.mk (chartMap W (classicalPoint f
        (⟨CommAlgCat.of k R, TR⟩ : ChartFamily H C.toTwoChartCurve)).pt ≫ W.proj) ⟶ W.obj) 0 := by
  refine liftsDeformations_chartMap f hf _ fun y₁ y₀ h hs hn u₀ => ?_
  let h' : (y₁ : ChartFamily H C.toTwoChartCurve) ⟶ y₀ := h
  let u₀' : (⟨CommAlgCat.of k R, TR⟩ : ChartFamily H C.toTwoChartCurve) ⟶ y₀ := u₀
  obtain ⟨a, u, hu⟩ := exists_lift_chart M hM (S := y₁.base) (S₀ := y₀.base) (g := h'.base.hom)
    hs hn h'.map u₀'.map
  exact ⟨(⟨CommAlgCat.ofHom a, u⟩ : (⟨CommAlgCat.of k R, TR⟩ :
    ChartFamily H C.toTwoChartCurve) ⟶ y₁), ChartFamily.hom_ext_of_agrees hu⟩

end LanglandsSpectral

end
