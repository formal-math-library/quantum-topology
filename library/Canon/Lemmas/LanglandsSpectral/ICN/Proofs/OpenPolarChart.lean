import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.PolarSpace
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.Proofs.PoleDictionary
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ChartOfDictionary
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.OpenPartsArtin
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.PolarBaseChange

/-!
# The chart of polar parts over a chart of bundles

The universal polar part of a family on two charts makes the base change of the stack of bundles
with a polar part to the affine of the family the affine of an algebra smooth over that of the
family, which is the input of the atlas of polar parts over the bundles met by the family.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main results

* `LanglandsSpectral.PoleChart.exists_isStronglyInitial_openPolarChart`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat

noncomputable section

namespace LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

namespace PoleChart

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {X : Over (Spec (CommRingCat.of k))} (P : PoleChart X) {BG : DerivedGeometry.Prestack k}
  (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)

/-- **The chart of polar parts over a chart of bundles.** -/
theorem exists_isStronglyInitial_openPolarChart (hl : IsPostnikovLocal BG.obj)
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    {fX : (chartFamilies H P.C).animatedPoints ⟶ (P.bundleStack BG).obj}
    (hfX : IsDiagramFamily P.bundleDiagram (ChartFamily.algebra H P.C) ψ (bundleTorsors H P) fX)
    (hwX : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (chartFamilies H P.C).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) (P.bundleStack BG).obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
        fX.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w fX).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (c₀ : ChartFamily H P.C) [Algebra.Smooth k c₀.base]
    (hi : ∀ n : ℕ, InjectiveOnShift BG.obj n)
    [Module.Finite k (P.C.A₀ ⧸ Ideal.span {P.h})] :
    ∃ q : DiscretePoint (chartBaseChange (classicalPoint fX c₀) P.forgetPolarHom).hom,
      IsStronglyInitial q.pt ∧
      ∃ e : SSet.Edge (DiscretePoint.identity (classicalPoint fX c₀)).pt
          ((pullback.fst (chartMap (P.bundleStack BG) (classicalPoint fX c₀).pt)
            (Hom.points (pathReplacement.proj P.forgetPolarHom))).app _ q.pt),
        (DiscretePoint.hom (x := DiscretePoint.identity (classicalPoint fX c₀))
          (y := q.map (pullback.fst (chartMap (P.bundleStack BG) (classicalPoint fX c₀).pt)
            (Hom.points (pathReplacement.proj P.forgetPolarHom))) rfl)
          e).hom.toRingHom.Smooth := by
  obtain ⟨f, -, hw, hK⟩ := P.exists_polarDictionary ψ hψ
  obtain ⟨K, hK₀, hK₁, hK₂⟩ := hK hfX
  obtain ⟨b, α, hsm, huniv⟩ := exists_universal_polarFamily (P := P) c₀
  have : Algebra.Smooth k ((chartFamilies H P.C).p.obj c₀) := ‹Algebra.Smooth k c₀.base›
  exact exists_isStronglyInitial_chartBaseChange P.forgetPolarHom
    (connectionFamiliesForget H P IsPolarVertex.{u}.ι) fX f hwX hw K hK₂ hK₀ hK₁
    (isPostnikovLocal_diagramStack P.bundleDiagram hl)
    (isPostnikovLocal_diagramStack P.polarDiagram hl) c₀ b α huniv hsm
    fun n => P.injectiveOnShift_chartBaseChange_forgetPolarHom hl hi _ n

end PoleChart

end LanglandsSpectral

end
