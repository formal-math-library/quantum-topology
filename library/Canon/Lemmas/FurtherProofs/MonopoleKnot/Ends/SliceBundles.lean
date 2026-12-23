/-
The bundles of the linearised Seiberg-Witten equations on cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationProd
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndPairs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.SlicePairs

/-!
# The linearised Seiberg-Witten equations on cylindrical ends

On a cylindrical end the pairs of a one-form and a spinor, and also the values of the linearised
Seiberg-Witten equations, are triples of a function, a one-form and a spinor over the slices.  The
symbol of the equations is the identity in the direction of the time.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.End.isSliceBundle_pairs`,
  `FurtherProofs.MonopoleKnot.SpincBundle.End.isSliceBundle_targets`: the bundles on an end.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The symbol in the direction of the time. -/
theorem pairSymbol_zero (p : PairSpace) : pairSymbol 0 p = p := by
  refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ?_)
  · refine (valueSymbol_apply 0 p.fst i).trans ?_
    fin_cases i <;> simp [symbolMatrix, Fin.sum_univ_four]
  · exact clifford_single_zero p.snd

/-- The values of the linearised equations on the cylinder are paths of triples on the slice. -/
theorem SliceDatum.isParallel_slicePair_targets (D : SliceDatum) :
    IsParallel D.spinc.targets D.pairs.cylinder slicePair.toLinearEquiv.toLinearMap where
  turn {k p} hk v := (D.isParallel_slicePair.turn hk v).trans <| congrArg slicePair <| by
    simpa [pairSymbol_zero] using
      (D.spinc.isParallelSymbol_pairSymbol.isParallel_zero.turn hk v).symm
  form {k p} hk i v := (D.isParallel_slicePair.form hk i v).trans <| congrArg slicePair <| by
    simpa [pairSymbol_zero] using
      (D.spinc.isParallelSymbol_pairSymbol.isParallel_zero.form hk i v).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}

namespace SpincBundle.End

/-- **The pairs on an end** are triples over the slices. -/
theorem isSliceBundle_pairs (e : S.End) :
    e.toMetricEnd.IsSliceBundle S.pairs e.datum.pairs slicePair :=
  ⟨e.datum.spinc.pairs, e.isIdentification_plus.toIsIdentification.trivial.forms.prod
    e.isIdentification_plus, e.datum.isParallel_slicePair⟩

/-- **The values of the linearised equations on an end** are triples over the slices. -/
theorem isSliceBundle_targets (e : S.End) :
    e.toMetricEnd.IsSliceBundle S.targets e.datum.pairs slicePair :=
  ⟨e.datum.spinc.targets, e.isIdentification_plus.toIsIdentification.trivial.values.prod
    e.isIdentification_minus, e.datum.isParallel_slicePair_targets⟩

end SpincBundle.End

end FurtherProofs.MonopoleKnot
