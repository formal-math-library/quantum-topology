/-
Pairs over the cylinder of a slice as paths of pairs over the slice.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Lines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceTurns

/-!
# Pairs over a cylinder as paths

Pairs over the cylinder of a slice are paths of pairs over the slice.  So the linearised monopole
equations over the cylinder become operators on paths, with a Green operator of the slice.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.valuePaths`: pairs over the cylinder as paths.
* `FurtherProofs.MonopoleKnot.SliceDatum.green`: the Green operator of a constant term.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isCarried_valuePaths`: pairs are cut like paths.
* `FurtherProofs.MonopoleKnot.SliceDatum.carriedClass_lines`: **operators over the cylinder**.
-/

open MeasureTheory Set UniformSpace

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable (N : SliceDatum)

/-- Pairs over the cylinder as paths of pairs over the slice. -/
def valuePaths : Lp PairSpace 2 N.metric.cylinder.volume ≃L[ℝ]
    SquarePaths (Completion (SmoothSection N.pairs)) :=
  MetricBundle.valuePaths (Ψ := N.metric.cylinderEnd 1 (by norm_num)) N.pairs
    slicePair.symm.toContinuousLinearEquiv

/-- Pairs over the cylinder are cut like paths. -/
theorem isCarried_valuePaths {ε : ℝ} (hε : ε * ε = 1) (a : ℝ) (r : Ioi (0 : ℝ)) :
    (N.cuts ε hε a r).values.IsCarried (timePieces hε a r) N.valuePaths N.valuePaths
      (N.valuePaths.prodCongr N.valuePaths) (N.valuePaths.prodCongr N.valuePaths) :=
  MetricBundle.isCarried_valuePaths (Ψ := N.metric.cylinderEnd ε hε) (F := N.pairs)
    (e := slicePair.symm.toContinuousLinearEquiv) N.isIdentification_pairs a r

/-- The Green operator over the cylinder with the constant term `β`. -/
def green (β : N.ZeroTerm) : SquarePaths (Completion (SmoothSection N.pairs)) →L[ℝ]
    SquarePaths (Completion (SmoothSection N.pairs)) :=
  MetricBundle.lineGreen (Ψ := N.metric.cylinderEnd 1 (by norm_num)) N.pairs N.spinc.pairs
    pairSymbol slicePair.toContinuousLinearEquiv slicePair.symm.toContinuousLinearEquiv β

variable {N} {β : N.ZeroTerm} (hβ : (N.line (.const ℝ β)).IsInvertible)

/-- The unknowns as paths, by the values of a constant operator. -/
def jetPaths : N.spinc.pairs.jets ≃L[ℝ] SquarePaths (Completion (SmoothSection N.pairs)) :=
  MetricBundle.jetPaths hβ

theorem jetPaths_apply (u : N.spinc.pairs.jets) :
    jetPaths hβ u = N.valuePaths (N.line (.const ℝ β) u) :=
  MetricBundle.jetPaths_apply hβ u

/-- **Operators over the cylinder with given limits** on paths. -/
theorem carriedClass_lines {ε : ℝ} (hε : ε * ε = 1) (β₀ β₁ : N.ZeroTerm) :
    carriedClass (jetPaths hβ) N.valuePaths (N.lines ε hε β₀ β₁) =
      greenOperators ε (N.green β) (β₀ - β) (β₁ - β) :=
  MetricBundle.carriedClass_lineOperators (Ψ := N.metric.cylinderEnd ε hε) hβ β₀ β₁

end FurtherProofs.MonopoleKnot.SliceDatum
