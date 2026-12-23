/-
The linearised monopole equations with given limits at the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.LowerTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Change
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.MetricEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceTurns

/-!
# Linearised monopole equations with given limits

For each metric on a four-manifold with ends, and for given limits at the ends, there is a class of
operators with the symbol of the linearised monopole equations and with these limits.  The classes
move with the metric, and operators over the cylinders over the ends change the limits.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.Label.operator`: the operator over a cylinder at a limit.
* `FurtherProofs.MonopoleKnot.SpincBundle.metricOperator`: the principal part for a metric.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.operators`: the operators with given limits.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.hasEnds_isMoving`: the limits for all metrics.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The symbol of the linearised equations for the metric with the matrix `m`. -/
def metricSymbol (m : Matrix (Fin 4) (Fin 4) ℝ) :
    (PiLp 2 fun _ : Fin 4 => PairSpace) →L[ℝ] PairSpace :=
  symbolMap pairSymbol ∘L MetricBundle.gradientMap m (matrixMap m)

theorem continuous_metricSymbol : Continuous metricSymbol :=
  continuous_const.clm_comp (MetricBundle.continuous_gradientMap continuous_matrixMap)

theorem metricSymbol_one : metricSymbol 1 = symbolMap pairSymbol := ContinuousLinearMap.ext fun v =>
  congrArg (symbolMap pairSymbol) (PiLp.ext fun i =>
    (MetricBundle.gradientMap_apply 1 (matrixMap 1) v i).trans (by
      rw [matrixMap_one]
      simp [Matrix.one_apply]))

set_option maxSynthPendingDepth 3 in
/-- The operator over the cylinder at a limit. -/
def SliceDatum.Label.operator {N : SliceDatum} (s : N.Label) :
    N.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 N.metric.cylinder.volume :=
  N.line (.const ℝ s.term)

namespace SpincBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} (S : SpincBundle T)

/-- The principal part of the linearised equations for the metric `G`. -/
def metricOperator (G : T.Metric) : S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume :=
  S.pairs.metricOperator continuous_metricSymbol G

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {S}

/-- Fredholm operators for all metrics. -/
theorem isFredholm_metricOperator_add {b : S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume}
    (hb : S.pairs.IsLowerTerm b) (h : (S.metricOperator 1 + b).IsFredholm) (G : T.Metric) :
    (S.metricOperator G + b).IsFredholm := by
  obtain ⟨K, hK, hG⟩ := G.exists_isCompact
  exact (MetricBundle.isFredholm_index_eq_of_posDef continuous_matrixMap
    (fun G hG => S.isChange_stretch hK hG) (fun G => (S.stretch G).isParallelSymbol_pairSymbol)
    isDiracSymbol_pairSymbol hK G.posDef hG (S.memLp_symbol hK hG)
    (S.memLp_symbol (G := 1) hK fun _ _ => rfl) hb h).1

namespace Ends

variable {κ : Type*} [Fintype κ] {N : κ → SliceDatum} {ε : κ → ℝ} (W : S.Ends N ε)

/-- **The operators with given limits** at the ends for the metric `G`. -/
def operators (x : ∀ k, (N k).Label) (G : T.Metric) :
    Set (S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume) :=
  endClass atTop W.pieces (S.metricOperator G) fun k => (x k).operator

/-- **The linearised equations with given limits at the ends** for all metrics. -/
theorem hasEnds_isMoving [DecidableEq κ] (hN : ∀ k, (N k).IsRegular) :
    (∀ G, HasEnds atTop W.pieces (fun k r => (N k).cuts (ε k) (W.sign_mul_self k) r)
        (fun x => W.operators x G)
        fun k s t => (N k).lines (ε k) (W.sign_mul_self k) s.term t.term) ∧
      ∀ x, IsMoving S.metricOperator (W.operators x) := by
  have h := S.isParallelSymbol_pairSymbol.hasEnds_isMoving (h := W.isEndSystem)
    (F₁ := fun k => (N k).pairs) (G := fun k => (N k).spinc.pairs) (ρ := slicePair)
    (σ := slicePair) (b := fun k (s : (N k).Label) => s.term) isDiracSymbol_pairSymbol
    (fun k => by exact (W.toEnd k).isSliceBundle_targets)
    (fun p => congrArg slicePair (pairSymbol_zero p))
    (fun k => (N k).isParallelSymbol_slicePairSymbol)
    (fun i p => cylinderSymbol_slicePairSymbol i.succ p)
    (fun k c => isIdentification_pairs ((sliceSpinors (N k).isLocalFrameOn (N k).contMDiff_field
      (N k).field_ne_zero).toMetricBundle.isIdentification_translate c))
    (fun k => isIdentification_pairs (W.isIdentification_plus k))
    (fun k => (N k).isParallel_slicePair) continuous_metricSymbol metricSymbol_one
    (fun b hb => isFredholm_metricOperator_add hb)
    fun k s => by exact SliceDatum.isInvertible_line (hN k).hasRegularLines s
  exact h

end Ends

end SpincBundle

end FurtherProofs.MonopoleKnot
