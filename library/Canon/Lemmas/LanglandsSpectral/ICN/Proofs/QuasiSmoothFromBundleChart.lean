import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.BundlesPresentation
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.PresentationData
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.PoleConnectionSpace
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.Proofs.ChartLifting
import Canon.Lemmas.LanglandsSpectral.ICN.PolarFinite
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.BaseChangeGluing
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.CoveredPartLaft
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramLaft
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.LocalSystemsZeroLocus
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.PartsPresentation
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.PoleDegreeOne
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.QuasiSmoothFromChart
import Canon.Lemmas.LanglandsSpectral.LS.Chart.Proofs.ClassifyingInjective

/-!
# Quasi-smoothness from a chart of bundles

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Sections 10 and 11.1.

## Main results

* `LanglandsSpectral.localSystems_presentation_of_bundleChart`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry InfinityCat LanglandsStatement
open ClassicalLanglands ClassicalLanglands.BunG
open DerivedGeometry.Prestack
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)

namespace LanglandsSpectral

attribute [local instance] TwoChartCurve.finiteType₀ TwoChartCurve.finiteType₁
  TwoChartCurve.finiteType
attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
    {BG : DerivedGeometry.Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R]
    (P₀ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of R)).asOver (Spec (.of k))))

/-- **Local systems from a chart of bundles**: they are presented as a zero locus, and they have
an atlas with smooth charts at their points over fields. -/
theorem localSystems_presentation_of_bundleChart (hη : IsClassifyingStack k H η)
    (hP : (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _).IsSchematicAt
      (@IsAffineHom ⊓ @Smooth) ⟨(Spec (.of R)).asOver (Spec (.of k)), P₀⟩)
    (hfields : ∀ A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
      IsField A.toBunPoint.algebra →
        Nonempty ((⟨(Spec (.of A.toBunPoint.algebra)).asOver (Spec (.of k)),
          A.toBunPoint.torsor⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶
            ⟨(Spec (.of R)).asOver (Spec (.of k)), P₀⟩)) :
    IsZeroLocusStack (localSystems X BG) ∧
    (∃ v : PUnit.{u + 2} → (localSystems X BG).points _⦋0⦌,
        IsSmoothAtlas (localSystems X BG) v) ∧
      ∀ (t : (localSystems X BG).points _⦋0⦌) (K : CommAlgCat.{u} k), IsField K →
        (localSystems X BG).proj.app _ t = constantVertex K →
        ∀ w : (dgPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌,
          Nonempty (SSet.hoObj w.1.1 ≅ SSet.hoObj t) →
            Nonempty (SmoothChartAt (localSystems X BG) w) := by
  obtain ⟨hd, hl, ψ, hψ⟩ := exists_classifyingData hη
  have hi : ∀ n : ℕ, InjectiveOnShift BG.obj n := fun n =>
    injectiveOnShift_classifyingStack hη (Int.natCast_nonneg n)
  obtain ⟨C, TR, M, F, h, dvd, hA, hsurj, hM, hM', f, hf, hw, hmeets⟩ :=
    exists_presentationData ψ hψ P₀ hP hfields
  let P : PoleChart X := ⟨C.toTwoChartCurve, F, h, dvd, C.ι₀, C.ι₁, C.isPullback_ι.w⟩
  let c₀ : ChartFamily H P.C := ⟨CommAlgCat.of k R, TR⟩
  have : Algebra.Smooth k c₀.base := ‹Algebra.Smooth k R›
  have := hA.finite_quotient
  obtain ⟨x, hxu, hxR, hx, hart, hS, hat, hcov⟩ :=
    PoleChart.exists_chart_openBundles F h dvd M hM hd hl hi f hw
  have : Algebra.Smooth k x.R := by rw [hxR]; infer_instance
  have hG : InfinityCat.IsEquivalence (P.toZeroLocus BG).left :=
    PoleChart.isEquivalence_toZeroLocus hη hA
  obtain ⟨b, α, hsm, huniv⟩ := PoleChart.exists_universal_poleConnection (P := P) (a := c₀)
    (fun j => FDComod.coact_basis (HopfAlgebra.adjointComodule k H) (adjointBasis k H) j)
    (FDComod.isComatrix_coeff _ _).transpose_antipode hsurj
  have hinj := P.injectiveOnShift_chartBaseChange_poleBundleHom hψ hl hi hf hw c₀
    (liftsDeformations_bundleChart M hM f hw) hsurj
  obtain ⟨qV, hqV, eV, heV⟩ := P.exists_polarBaseChange ψ hl hi hψ hf hw c₀ x hxu hxR
  obtain ⟨qU, hqU, eU, heU⟩ :=
    P.exists_poleBaseChange ψ hl hψ hf hw c₀ x hxu hxR b α huniv hsm hinj
  refine ⟨PoleChart.isZeroLocusStack_localSystems_of_baseChanges hmeets hG hd x hcov hx hat
    qV hqV eV heV qU hqU eU heU hart hS
      (PoleChart.isLocallyAlmostOfFiniteType_openParts F h dvd M hM f hw
        (PoleChart.isLocallyAlmostOfFiniteType_bundleStack hη P)
        (PoleChart.isLocallyAlmostOfFiniteType_poleStack hη P)
        (PoleChart.isLocallyAlmostOfFiniteType_polarStack hη P)),
    PoleChart.exists_isSmoothAtlas_localSystems_of_baseChanges hmeets hG hd x hcov hx hat
    qV hqV eV heV qU hqU eU heU fun w hw' => ?_⟩
  obtain ⟨e⟩ := PoleChart.nonempty_edge_restrictToDiagram_of_chart hψ M hM' f hf w hw'
  exact ⟨e.ofEq hxu.symm rfl⟩

end LanglandsSpectral

end
