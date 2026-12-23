import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.PoleConnectionSpace
import Canon.Lemmas.LanglandsSpectral.ICN.PolarFinite
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.BundlesPresentation
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.LocalSystemsZeroLocus
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.PartsPresentation
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.PoleDegreeOne
import Canon.Lemmas.LanglandsSpectral.LS.Chart.Proofs.ClassifyingInjective
import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.Exists
import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.UnionSchematic
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.FrameChartExists
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.FrameQuotientBundles
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.FrameQuotientPerfect
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LocalSystemsPerfect

/-!
# Local systems for a connected reductive group form a perfect Artin stack

One twist gives every bundle with a connection over a field a frame, so the bundles met by the
framed families of that twist are a quotient of a smooth quasi-affine scheme by a general linear
group, hence perfect; local systems are affine over them, being the zero locus of the polar part.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10; Ben-Zvi–Francis–Nadler, *Integral transforms and Drinfeld centers*,
Proposition 3.21 and Corollary 3.22.

## Main results

* `LanglandsSpectral.isPerfectArtinStack_localSystems`: the theorem.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory Opposite
open AlgebraicGeometry Function SSet
open ClassicalLanglands ClassicalLanglands.BunG LanglandsStatement
open DerivedGeometry InfinityCat Simplicial DerivedGeometry.Prestack
open ClassicalLanglands.Picard (TwoChartCover)

namespace LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Local systems for a connected reductive group form a perfect Artin stack.** -/
theorem isPerfectArtinStack_localSystems [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k (A := H))
    {BG : DerivedGeometry.Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η) :
    IsPerfectArtinStack (localSystems X BG) := by
  obtain ⟨hd, hl, ψ, hψ⟩ := exists_classifyingData hη
  obtain ⟨C, h₀, h₁, μ, hμ, n, c, σ, hc, hσ, hdet, htop, m, a, hfr⟩ :=
    exists_coordinateCover_frames (X := X) hG
  obtain ⟨Q⟩ := exists_frameScheme (C := C.toTwoChartCurve) (m := m) (a := a) hσ hc hμ htop
  obtain ⟨M₀⟩ := nonempty_model (Q.family Q.unionPoint)
  have hsm := Q.smooth_unionAlgebra hc hμ
  have hM := Q.isSchematicAt_unionPoint hc M₀
  obtain ⟨K, h, dvd, hP, hs, f, hfam, hf, hmeet⟩ := exists_presentation_at_family ψ hψ h₀ h₁ M₀
    fun A hA => Q.nonempty_hom_unionPoint M₀ hfr A hA
  have := hsm
  obtain ⟨x₀, hpt, hR, hx, -, -, -, hcov⟩ := PoleChart.exists_chart_openBundles K h dvd M₀ hM
    hd hl (fun j => injectiveOnShift_classifyingStack hη (Int.natCast_nonneg j)) f hf
  have : Algebra.Smooth k x₀.R := by rw [hR]; exact hsm
  obtain ⟨W, η', hη'⟩ := exists_isUniversalMapTo_isDerivedStack
    (ClassicalPrestack.quotient Q.action).animatedPoints
  let P : PoleChart X := ⟨C.toTwoChartCurve, K, h, dvd, C.ι₀, C.ι₁, C.isPullback_ι.w⟩
  have hP' : P.IsAdapted := hP
  have := hP'.finite_quotient
  let c₀ : ChartFamily H C.toTwoChartCurve := ⟨Q.unionAlgebra, Q.family Q.unionPoint⟩
  have : Algebra.Smooth k c₀.base := hsm
  obtain ⟨b, α, hα, huniv⟩ := PoleChart.exists_universal_poleConnection (P := P) (a := c₀)
    (FDComod.coact_basis (HopfAlgebra.adjointComodule k H) (adjointBasis k H))
    (FDComod.isComatrix_coeff (HopfAlgebra.adjointComodule k H)
      (adjointBasis k H)).transpose_antipode hs
  have hinj := P.injectiveOnShift_chartBaseChange_poleBundleHom hψ hl
    (fun j => injectiveOnShift_classifyingStack hη (Int.natCast_nonneg j)) hfam hf c₀
    (liftsDeformations_bundleChart M₀ hM f hf) hs
  obtain ⟨qV, hqV, eV, heV⟩ := P.exists_polarBaseChange ψ hl
    (fun j => injectiveOnShift_classifyingStack hη (Int.natCast_nonneg j)) hψ hfam hf c₀ x₀ hpt hR
  obtain ⟨qU, hqU, eU, heU⟩ := P.exists_poleBaseChange ψ hl hψ hfam hf c₀ x₀ hpt hR b α huniv hα
    hinj
  obtain ⟨g, hg⟩ := Q.exists_isEquivalence_quotient_openBundles (P := P) f hf hc hμ hd x₀ hpt hx
    hcov (W := ⟨W, hη'.1⟩) hη'
  exact PoleChart.isPerfectArtinStack_localSystems_of_baseChanges hmeet
    (PoleChart.isEquivalence_toZeroLocus hη hP)
    (isPerfectArtinStack_of_equivalence g hg (Q.isPerfectArtinStack_quotient hc hμ hη')) hd
      x₀ hx hcov
    qV hqV eV heV qU hqU eU heU

end LanglandsSpectral

end
