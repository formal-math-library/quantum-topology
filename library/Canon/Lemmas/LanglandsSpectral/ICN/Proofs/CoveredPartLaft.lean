import Canon.Lemmas.LanglandsSpectral.ICN.CoveredLocusDiscretePoints
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.SeenPrimes
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.BundlesPresentation
import Canon.Lemmas.LanglandsSpectral.ICN.PartLaft

/-!
# The stacks over the bundles met by a chart are locally almost of finite type

The bundles met by a chart of bundles, affine and smooth over the stack, form a Zariski open part
of the stack of bundles on two charts.  So they and the bundles with a polar part and with a
connection with poles over them are locally almost of finite type with the whole stacks.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main results

* `LanglandsSpectral.PoleChart.isLocallyAlmostOfFiniteType_openParts`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry InfinityCat DerivedGeometry DerivedGeometry.Prestack
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCover)

namespace LanglandsSpectral.PoleChart

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {R : Type u} [CommRing R]
  [Algebra k R] {TR : TwoChartTorsor H C.toTwoChartCurve R} {BG : DerivedGeometry.Prestack k}

omit [CharZero k] in
/-- **The three stacks over the bundles met by a chart are locally almost of finite type** when
the three stacks of maps out of the diagrams are. -/
theorem isLocallyAlmostOfFiniteType_openParts (F : C.toTwoChartCurve.CoordinateFields)
    (h : C.toTwoChartCurve.A₀) (dvd : ∀ a, h ∣ F.D₀ a) (M : Model TR)
    (hM : (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _).IsSchematicAt
      (@IsAffineHom ⊓ @Smooth) M.obj) :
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
      IsLocallyAlmostOfFiniteType (P.bundleStack BG) →
      IsLocallyAlmostOfFiniteType (P.poleStack BG) →
      IsLocallyAlmostOfFiniteType (P.polarStack BG) →
      IsLocallyAlmostOfFiniteType (P.openBundles BG u₀) ∧
        IsLocallyAlmostOfFiniteType (P.openPole BG u₀) ∧
        IsLocallyAlmostOfFiniteType (P.openPolar BG u₀) := by
  intro P f hf u₀ hB hU hV
  have hopen : IsZariskiOpen (animatedAlgebras.piZero k) (P.bundleStack BG).proj
      (coveredLocus (animatedAlgebras.piZero k) (P.bundleStack BG).proj u₀) :=
    isZariskiOpen_coveredLocus_of_discretePoints (P.bundleStack BG).property fun z ↦
      exists_opens_coveredLocus_familyPoint (f := f) (P.bundleStack BG).property
        (fun S h' => isWeakEquivalence_fibreFamily_of_fibre
          (P := chartFamilies H P.C) (W := P.bundleStack BG) f S h' (hf S))
        (fun c _ φ => c.exists_map_lift φ)
        (fun m hm => have : IsIso m.base := hm; ChartFamily.isIso_of_isIso_base m)
        (fun c => ChartFamily.isOpen_seenPrimes M hM c) z
  exact ⟨isLocallyAlmostOfFiniteType_coveredPart _ u₀ hB hopen,
    isLocallyAlmostOfFiniteType_coveredPart _ u₀ hU hopen,
    isLocallyAlmostOfFiniteType_coveredPart _ u₀ hV hopen⟩

end LanglandsSpectral.PoleChart

end
