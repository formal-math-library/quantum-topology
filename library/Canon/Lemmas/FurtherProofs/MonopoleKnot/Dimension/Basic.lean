/-
The dimension of monopoles on four-manifolds with ends depends on their limits.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Number
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Points
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Asymptotic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Regular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.Equivariance
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Flow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Kernel

/-!
# Limits and dimensions

Monopoles tend exponentially to pairs on the slices of the ends, after a gauge transformation.
Their dimension is invariant under gauge transformations.  It depends only on the limits: if the
limit at an end changes, the dimension changes by a spectral flow.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.IsNondegenerate x`: the pair `x` is a non-degenerate
  monopole.
* `FurtherProofs.MonopoleKnot.SpincBundle.IsAsymptotic Φ v x`: the field `v` tends to the pairs
  `x k` at the ends.
* `FurtherProofs.MonopoleKnot.SpincBundle.End.flow x y`: the change of the dimension.

## Main results

* `FurtherProofs.MonopoleKnot.IsGaugeInvariant.hasDimension`: gauge transforms have the same
  dimension.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The pair `x` is a non-degenerate monopole. -/
def SliceDatum.IsNondegenerate (D : SliceDatum) (x : MonopoleFloer.Field D.Slice) : Prop :=
  IsMonopole D.isLocalFrameOn D.field D.perturbation x ∧
    MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field D.perturbation (blowUp D.frame x)

/-- The monopoles of regular data are non-degenerate. -/
theorem SliceDatum.IsRegular.isNondegenerate {D : SliceDatum} (hD : D.IsRegular)
    {x : MonopoleFloer.Field D.Slice}
    (hx : IsMonopole D.isLocalFrameOn D.field D.perturbation x) : D.IsNondegenerate x :=
  ⟨hx, hx.isNondegenerate_of_isMorseAt D.contMDiff_field D.field_ne_zero D.isTame
    (hD.isMorse.isMorseAt x (mem_univ x) hx.toIsStationary)⟩

/-- The functional is Morse at the non-degenerate monopoles. -/
theorem SliceDatum.IsNondegenerate.isMorseAt {D : SliceDatum} {x : MonopoleFloer.Field D.Slice}
    (hx : D.IsNondegenerate x) : IsMorseAt D.isLocalFrameOn D.field D.perturbation x :=
  hx.1.isMorseAt D.contMDiff_field D.field_ne_zero D.isTame hx.2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}

/-- The number by which the dimension changes if the limit at the end changes from `x` to `y`. -/
def SpincBundle.End.flow (e : S.End)
    (x y : MonopoleFloer.Field e.datum.Slice) : ℤ :=
  if 0 < e.sign then e.datum.flow x y else e.datum.flow y x

/-- The field `v` is smooth and tends exponentially to the pairs `x k` at the ends. -/
def SpincBundle.IsAsymptotic {κ : Type*} (Φ : κ → S.End) (v : M → PairSpace)
    (x : ∀ k, MonopoleFloer.Field (Φ k).datum.Slice) : Prop :=
  S.pairs.IsSmooth v ∧ ∀ k, ∃ r, ∃ δ > 0, (Φ k).IsAsymptotic v (x k) r δ

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Problem S.theory Λ Φ}

/-- **Gauge transforms have the same dimension.** -/
theorem IsGaugeInvariant.hasDimension (hP : IsGaugeInvariant P) {l : Λ} {u v : M → PairSpace}
    (hu : S.theory.IsField u) (hv : S.theory.IsField v) (h : IsGaugeEquivalent T u v) {d : ℤ}
    (hd : P.HasDimension (l, u) d) : P.HasDimension (l, v) d := by
  obtain ⟨g, rfl⟩ := exists_turn_eq hu hv h
  obtain ⟨L, hL, hF, rfl⟩ := hd
  obtain ⟨h1, h2⟩ := FloerAnalysis.isFredholm_equiv_comp hF
    ((ContinuousLinearEquiv.refl ℝ Λ).prodCongr (turnJets S g)).symm
    ((turnLp g).toContinuousLinearEquiv.prodCongr (.refl ℝ Φ))
  exact ⟨_, hP.isLinearization hu g hL, h1, h2⟩

end FurtherProofs.MonopoleKnot
