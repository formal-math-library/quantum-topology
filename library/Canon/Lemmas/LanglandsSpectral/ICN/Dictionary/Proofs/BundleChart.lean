import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.Proofs.ChartLifting
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ChartSelfIntersection
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ClassicalSquare

/-!
# The self-intersection of a chart of bundles

In a Postnikov local prestack with connected deformations above degree zero whose points over
ordinary algebras are the families of torsors on two charts, the self-intersection of the affine of
a chart of bundles, affine and smooth over the stack of bundles, is the affine of an algebra smooth
over it.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main results

* `LanglandsSpectral.exists_isStronglyInitial_bundleChartSquare`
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
  [Algebra k R] [Algebra.Smooth k R] {TR : TwoChartTorsor H C.toTwoChartCurve R}
  {W : DerivedGeometry.Prestack k}

/-- **The self-intersection of a chart of bundles is the affine of an algebra smooth over it.** -/
theorem exists_isStronglyInitial_bundleChartSquare (M : Model TR)
    (hM : (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _).IsSchematicAt
      (@IsAffineHom ⊓ @Smooth) M.obj)
    (f : (chartFamilies H C.toTwoChartCurve).animatedPoints ⟶ W.obj)
    (hf : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (chartFamilies H C.toTwoChartCurve).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) W.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
        f.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w f).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (hl : IsPostnikovLocal W.obj) (hi : ∀ n : ℕ, InjectiveOnShift W.obj (n + 1 : ℕ)) :
    let a : ChartFamily H C.toTwoChartCurve := ⟨CommAlgCat.of k R, TR⟩
    ∃ q : DiscretePoint (pullback.fst (chartMap W (classicalPoint f a).pt)
        (chartMap W (classicalPoint f a).pt) ≫ chartMap W (classicalPoint f a).pt ≫ W.proj),
      IsStronglyInitial q.pt ∧
      ∃ e : SSet.Edge (DiscretePoint.identity (classicalPoint f a)).pt
          ((pullback.fst (chartMap W (classicalPoint f a).pt)
            (chartMap W (classicalPoint f a).pt)).app _ q.pt),
        (DiscretePoint.hom (x := DiscretePoint.identity (classicalPoint f a))
          (y := q.map (pullback.fst (chartMap W (classicalPoint f a).pt)
            (chartMap W (classicalPoint f a).pt)) rfl) e).hom.toRingHom.Smooth := by
  intro a
  obtain ⟨c, u₀, u₁, hs, hu⟩ := ChartFamily.exists_universalPair M hM
  have : Algebra.Smooth k ((chartFamilies H C.toTwoChartCurve).p.obj a) := ‹Algebra.Smooth k R›
  have : Algebra.Smooth k (classicalPoint f a).R := ‹Algebra.Smooth k R›
  exact exists_isStronglyInitial_chartSquare f a hf u₀ u₁ hu hs
    (isPostnikovLocal_selfIntersection (classicalPoint f a) hl)
    (injectiveOnShift_selfIntersection (classicalPoint f a) hl
      (liftsDeformations_bundleChart M hM f hf) hi)

end LanglandsSpectral

end
