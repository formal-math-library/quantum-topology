import Canon.Lemmas.LanglandsSpectral.ICN.ChartEtaleLift
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.Proofs.BundleChart
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.CoveredChartSquare
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.OpenBundlesArtin
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.PoleDeformations

/-!
# The bundles met by a chart of bundles

For a chart of bundles, affine and smooth over the stack, the points of a dictionary of the stack
of bundles on two charts met by the family of the chart form a smooth Artin stack with that family
as atlas, to which every point has an edge from the family after an étale covering.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main results

* `LanglandsSpectral.PoleChart.exists_chart_openBundles`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry InfinityCat
open DerivedGeometry DerivedGeometry.Prestack
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCover)

namespace LanglandsSpectral.PoleChart

attribute [local instance] DivisionRing.toRatAlgebra

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {R : Type u} [CommRing R]
  [Algebra k R] [Algebra.Smooth k R] {TR : TwoChartTorsor H C.toTwoChartCurve R}
  {BG : DerivedGeometry.Prestack k}

/-- **The bundles met by a chart of bundles form a smooth Artin stack.** -/
theorem exists_chart_openBundles (F : C.toTwoChartCurve.CoordinateFields)
    (h : C.toTwoChartCurve.A₀) (dvd : ∀ a, h ∣ F.D₀ a)
    (M : Model TR)
    (hM : (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _).IsSchematicAt
      (@IsAffineHom ⊓ @Smooth) M.obj)
    (hd : IsDerivedStack BG.obj) (hl : IsPostnikovLocal BG.obj)
    (hi : ∀ n : ℕ, InjectiveOnShift BG.obj n) :
    let P : PoleChart X := ⟨C.toTwoChartCurve, F, h, dvd, C.ι₀, C.ι₁, C.isPullback_ι.w⟩
    ∀ f : (chartFamilies H C.toTwoChartCurve).animatedPoints ⟶
        (diagramStack P.bundleDiagram BG).obj,
      (∀ S : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
        (pullback.map (chartFamilies H C.toTwoChartCurve).pointsProjection
          (SSet.const (X := Δ[0]) (nerveEquiv.symm S)) (diagramStack P.bundleDiagram BG).obj.hom
          (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm S)))
          f.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w f).symm
          ((SSet.const_comp _ _).trans (Category.id_comp _).symm))) →
      let u₀ := fun _ : PUnit.{u + 2} => f.left.app (op ⦋0⦌) (nerveEquiv.symm
        (⟨CommAlgCat.of k R, TR⟩ : ChartFamily H C.toTwoChartCurve))
      ∃ x₀ : DiscretePoint (P.openBundles BG u₀).proj,
        (coveredPartι (D := P.bundleStack BG) (𝟙 _) u₀).left.app _ x₀.pt = u₀ PUnit.unit ∧
        x₀.R = CommAlgCat.of k R ∧ IsSmoothPoint (P.openBundles BG u₀) x₀.pt ∧
        IsArtinStack (P.openBundles BG u₀) ∧ IsSmoothStack (P.openBundles BG u₀) ∧
        IsSmoothAtlas (P.openBundles BG u₀) (fun _ : PUnit.{u + 2} => x₀.pt) ∧
        ∀ y : (P.openBundles BG u₀).points _⦋0⦌,
          ∃ (y' : (P.openBundles BG u₀).points _⦋0⦌) (c : SSet.Edge y y'),
            (P.openBundles BG u₀).proj.app _ c.edge ∈ etaleCoverings k ∧
              Nonempty (SSet.Edge x₀.pt y') := by
  intro P f hf u₀
  let a : ChartFamily H C.toTwoChartCurve := ⟨CommAlgCat.of k R, TR⟩
  have hinj : ∀ n : ℕ, InjectiveOnShift (P.bundleStack BG).obj (n + 1 : ℕ) := fun n => by
    rw [Nat.cast_add, Nat.cast_one]
    exact P.injectiveOnShift_bundleStack hl hi n
  let x₀ : DiscretePoint (P.openBundles BG u₀).proj :=
    ⟨⟨(classicalPoint f a).pt, (vertex_mem_fullSubcomplex_iff _).2
      (apply_mem_coveredLocus (P.bundleStack BG).property PUnit.unit)⟩,
      (classicalPoint f a).R, (classicalPoint f a).over⟩
  have : Algebra.Smooth k x₀.R := ‹Algebra.Smooth k R›
  obtain ⟨q, hq, e, he⟩ := exists_isStronglyInitial_bundleChartSquare (W := P.bundleStack BG)
    M hM f hf (isPostnikovLocal_diagramStack _ hl) hinj
  obtain ⟨q', hq', e', he'⟩ := exists_isStronglyInitial_chartSquare_coveredPart
    (W := P.bundleStack BG) (u := u₀) x₀ (x₀ := classicalPoint f a) rfl q hq e he
  have hloc := fun (c : ChartFamily H P.C) => ChartFamily.exists_etale_lift (c := c) M hM
  have hf' : ∀ S : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (familyAt (ChartFamily.algebra H P.C) S
        (Functor.Fiber.fiberInclusion (p := ChartFamily.algebra H P.C) (S := S))
        Functor.Fiber.fiberInclusion_comp_eq_const f) := fun S =>
    isWeakEquivalence_fibreFamily_of_fibre
      (P := chartFamilies H P.C) (W := P.bundleStack BG) f S _ (hf S)
  obtain ⟨hA, hS, hat, hx⟩ :=
    P.isArtinStack_openBundles hd hl hinj hloc f hf' x₀ rfl q' hq' e' he'
  exact ⟨x₀, rfl, rfl, hx, hA, hS, hat,
    P.exists_etaleCovering_edge_points hl hinj hloc f hf' x₀ rfl⟩

end LanglandsSpectral.PoleChart

end
