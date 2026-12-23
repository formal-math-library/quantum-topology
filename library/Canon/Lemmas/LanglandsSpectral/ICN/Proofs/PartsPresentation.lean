import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.OpenPoleChart
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.OpenPolarChart

/-!
# The base changes of a presentation to the point of its family

A point of the bundles met by a family whose bundle is the family is the classical point of the
family among all bundles, so the charts of polar parts and of connections with poles over that
point are the affines of the universal ones.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main results

* `LanglandsSpectral.PoleChart.wholePoint_eq_classicalPoint`
* `LanglandsSpectral.PoleChart.exists_polarBaseChange`, `exists_poleBaseChange`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat

noncomputable section

namespace LanglandsSpectral.PoleChart

attribute [local instance] DivisionRing.toRatAlgebra

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {X : Over (Spec (CommRingCat.of k))} (P : PoleChart X) {BG : DerivedGeometry.Prestack k}
  (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
  {fX : (chartFamilies H P.C).animatedPoints ⟶ (P.bundleStack BG).obj}

omit [CharZero k] [Algebra.Smooth k H] in
/-- The point of a chart family among the bundles it meets is that family in the stack of all. -/
theorem wholePoint_eq_classicalPoint (c₀ : ChartFamily H P.C) {ι : Type (u + 1)}
    {u₀ : ι → (P.bundleStack BG).points _⦋0⦌} (x : DiscretePoint (P.openBundles BG u₀).proj)
    (hpt : (coveredPartι (D := P.bundleStack BG) (W := P.bundleStack BG) (𝟙 _) u₀).left.app _ x.pt =
      fX.left.app (op ⦋0⦌) (nerveEquiv.symm c₀))
    (hR : x.R = c₀.base) :
    P.wholePoint x = classicalPoint fX c₀ := by
  have ext_pt : ∀ {p : (P.bundleStack BG).points ⟶ animatedAlgebras k} {a b : DiscretePoint p},
      a.pt = b.pt → a.R = b.R → a = b := by
    rintro p ⟨_, _, _⟩ ⟨_, _, _⟩ rfl rfl
    rfl
  exact ext_pt (hpt.trans (congrArg (fX.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))) hR

/-- **The chart of polar parts at the point of the family.** -/
theorem exists_polarBaseChange (hl : IsPostnikovLocal BG.obj)
    (hi : ∀ n : ℕ, InjectiveOnShift BG.obj n)
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (hfX : IsDiagramFamily P.bundleDiagram (ChartFamily.algebra H P.C) ψ (bundleTorsors H P) fX)
    (hwX : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (chartFamilies H P.C).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) (P.bundleStack BG).obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
        fX.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w fX).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    [Module.Finite k (P.C.A₀ ⧸ Ideal.span {P.h})]
    (c₀ : ChartFamily H P.C) [Algebra.Smooth k c₀.base] {ι : Type (u + 1)}
    {u₀ : ι → (P.bundleStack BG).points _⦋0⦌} (x : DiscretePoint (P.openBundles BG u₀).proj)
    (hpt : (coveredPartι (D := P.bundleStack BG) (W := P.bundleStack BG) (𝟙 _) u₀).left.app _
      x.pt = fX.left.app (op ⦋0⦌) (nerveEquiv.symm c₀))
    (hR : x.R = c₀.base) :
    ∃ q : DiscretePoint (chartBaseChange (P.wholePoint x) P.forgetPolarHom).hom,
      IsStronglyInitial q.pt ∧
      ∃ e : SSet.Edge (DiscretePoint.identity (P.wholePoint x)).pt
          ((pullback.fst (chartMap (P.bundleStack BG) (P.wholePoint x).pt)
            (Hom.points (pathReplacement.proj P.forgetPolarHom))).app _ q.pt),
        (DiscretePoint.hom (x := DiscretePoint.identity (P.wholePoint x))
          (y := q.map (pullback.fst (chartMap (P.bundleStack BG) (P.wholePoint x).pt)
            (Hom.points (pathReplacement.proj P.forgetPolarHom))) rfl)
          e).hom.toRingHom.Smooth := by
  rw [P.wholePoint_eq_classicalPoint c₀ x hpt hR]
  exact P.exists_isStronglyInitial_openPolarChart ψ hl hψ hfX hwX c₀ hi

/-- **The chart of connections with poles at the point of the family.** -/
theorem exists_poleBaseChange (hl : IsPostnikovLocal BG.obj)
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (hfX : IsDiagramFamily P.bundleDiagram (ChartFamily.algebra H P.C) ψ (bundleTorsors H P) fX)
    (hwX : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (chartFamilies H P.C).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) (P.bundleStack BG).obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
        fX.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w fX).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (c₀ : ChartFamily H P.C) [Algebra.Smooth k c₀.base] {ι : Type (u + 1)}
    {u₀ : ι → (P.bundleStack BG).points _⦋0⦌} (x : DiscretePoint (P.openBundles BG u₀).proj)
    (hpt : (coveredPartι (D := P.bundleStack BG) (W := P.bundleStack BG) (𝟙 _) u₀).left.app _
      x.pt = fX.left.app (op ⦋0⦌) (nerveEquiv.symm c₀))
    (hR : x.R = c₀.base) (b : PoleFamily H P) (α : c₀ ⟶ b.family)
    (huniv : ∀ (b' : PoleFamily H P) (α' : c₀ ⟶ b'.family),
      ∃! β : b ⟶ b', α ≫ β.map = α')
    (hsm : α.base.hom.toRingHom.Smooth)
    (hinj : ∀ n : ℕ, InjectiveOnShift
      (chartBaseChange (classicalPoint fX c₀) (P.poleBundleHom (Z := BG))) (n + 1 : ℕ)) :
    ∃ q : DiscretePoint (chartBaseChange (P.wholePoint x) P.poleBundleHom).hom,
      IsStronglyInitial q.pt ∧
      ∃ e : SSet.Edge (DiscretePoint.identity (P.wholePoint x)).pt
          ((pullback.fst (chartMap (P.bundleStack BG) (P.wholePoint x).pt)
            (Hom.points (pathReplacement.proj P.poleBundleHom))).app _ q.pt),
        (DiscretePoint.hom (x := DiscretePoint.identity (P.wholePoint x))
          (y := q.map (pullback.fst (chartMap (P.bundleStack BG) (P.wholePoint x).pt)
            (Hom.points (pathReplacement.proj P.poleBundleHom))) rfl)
          e).hom.toRingHom.Smooth := by
  rw [P.wholePoint_eq_classicalPoint c₀ x hpt hR]
  exact P.exists_isStronglyInitial_openPoleChart ψ hl hψ hfX hwX c₀ b α huniv hsm hinj

end LanglandsSpectral.PoleChart

end
