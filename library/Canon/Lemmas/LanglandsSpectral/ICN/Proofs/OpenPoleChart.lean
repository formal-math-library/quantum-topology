import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.Proofs.PoleDictionary
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ChartOfDictionary
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.OpenPartsArtin

/-!
# The chart of connections with poles over a chart of bundles

When a family on two charts has a universal map to the families with connections with poles,
over a smooth map of algebras, and the base change of the stack of connections with poles to its
affine has connected deformations, that base change is the affine of the algebra of the universal
one, smooth over that of the family.  This is the input of the atlas of the connections with poles
over the bundles met by the family.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main results

* `LanglandsSpectral.PoleChart.exists_isStronglyInitial_openPoleChart`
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

/-- **The chart of connections with poles over a chart of bundles.** -/
theorem exists_isStronglyInitial_openPoleChart (hl : IsPostnikovLocal BG.obj)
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
    (b : PoleFamily H P) (α : c₀ ⟶ b.family)
    (huniv : ∀ (b' : PoleFamily H P) (α' : c₀ ⟶ b'.family),
      ∃! β : b ⟶ b', α ≫ β.map = α')
    (hsm : α.base.hom.toRingHom.Smooth)
    (hinj : ∀ n : ℕ, InjectiveOnShift
      (chartBaseChange (classicalPoint fX c₀) (P.poleBundleHom (Z := BG))) (n + 1 : ℕ)) :
    ∃ q : DiscretePoint (chartBaseChange (classicalPoint fX c₀) P.poleBundleHom).hom,
      IsStronglyInitial q.pt ∧
      ∃ e : SSet.Edge (DiscretePoint.identity (classicalPoint fX c₀)).pt
          ((pullback.fst (chartMap (P.bundleStack BG) (classicalPoint fX c₀).pt)
            (Hom.points (pathReplacement.proj P.poleBundleHom))).app _ q.pt),
        (DiscretePoint.hom (x := DiscretePoint.identity (classicalPoint fX c₀))
          (y := q.map (pullback.fst (chartMap (P.bundleStack BG) (classicalPoint fX c₀).pt)
            (Hom.points (pathReplacement.proj P.poleBundleHom))) rfl)
          e).hom.toRingHom.Smooth := by
  obtain ⟨f, -, hw, hK⟩ := P.exists_poleDictionary ψ hψ
  obtain ⟨K, hK₀, hK₁, hK₂⟩ := hK hfX
  have : Algebra.Smooth k ((chartFamilies H P.C).p.obj c₀) := ‹Algebra.Smooth k c₀.base›
  exact exists_isStronglyInitial_chartBaseChange P.poleBundleHom
    (connectionFamiliesForget H P (𝟭 PoleVertex.{u})) fX f hwX hw K hK₂ hK₀ hK₁
    (isPostnikovLocal_diagramStack P.bundleDiagram hl)
    (isPostnikovLocal_diagramStack P.poleDiagram hl) c₀ b α huniv hsm hinj

end PoleChart

end LanglandsSpectral

end
