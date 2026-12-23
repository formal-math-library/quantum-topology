/-
The linearised monopole equations over unions along long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UnionOperators
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.UnionCuts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.LimitOperators

/-!
# Linearised monopole equations over unions

Some ends of two four-manifolds are joined in longer and longer necks.  Operators with the symbol of
the linearised monopole equations over the two manifolds whose limits agree on the joined ends are
glued to operators over the union with the limits at the other ends.

## Main result

* `FurtherProofs.MonopoleKnot.isGlueingAlong_operators`: **the operators are glued**.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum}
  {ε : κ → ℝ} (W : S.Ends N ε)

/-- The operators with given limits, in terms of the metrics on the slices. -/
private theorem operators_eq (x : ∀ k, (N k).Label) : W.operators x 1 =
    W.toEnds.toMetricEnds.limitClass (A := SliceDatum.toMetricSlice) (F₀ := fun N => N.pairs)
      (F := fun N => N.spinc.pairs) SliceDatum.isIdentification_pairs_translate pairSymbol
        slicePair.toContinuousLinearEquiv slicePair.symm.toContinuousLinearEquiv
          (fun k => SpincBundle.isIdentification_pairs (W.isIdentification_plus k))
            fun k => (x k).term :=
  congrArg (fun D => endClass atTop W.pieces D fun k => (x k).operator)
    (MetricBundle.metricOperator_one continuous_metricSymbol metricSymbol_one)

private theorem isOperatorClass (hN : ∀ k, (N k).IsRegular) (x : ∀ k, (N k).Label) :
    IsOperatorClass (W.toEnds.toMetricEnds.limitClass (A := SliceDatum.toMetricSlice)
      (F₀ := fun N => N.pairs) (F := fun N => N.spinc.pairs)
        SliceDatum.isIdentification_pairs_translate pairSymbol slicePair.toContinuousLinearEquiv
          slicePair.symm.toContinuousLinearEquiv
            (fun k => SpincBundle.isIdentification_pairs (W.isIdentification_plus k))
              fun k => (x k).term) := by
  classical
  exact operators_eq W x ▸ ((W.hasEnds_isMoving hN).1 1).isOperatorClass x

end Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] [T2Space R] {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4}
  {S' : SpincBundle T'} {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*}
  [Fintype K] [Fintype κ] [Fintype κ'] {N : K → SliceDatum} {N₁ : κ → SliceDatum}
  {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4} {S : ∀ i, SpincBundle (T i)} {r : ι → ℝ}
  {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W : ∀ i, (S i).Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)}

/-- **Operators with given limits are glued** along longer and longer necks. -/
theorem isGlueingAlong_operators (hr : Tendsto r l atTop) (hX : ∀ i, IsNeckOf (X i) (S i) W' W'')
    (hW : ∀ i, HasOuterEnds (X i) W' W'' (W i)) (hN : ∀ k, (Sum.elim N N₁ k).IsRegular)
    (hN' : ∀ k, (Sum.elim N N₂ k).IsRegular) {x : ∀ k, (Sum.elim N N₁ k).Label}
    {y : ∀ k, (Sum.elim N N₂ k).Label} {w : ∀ k, (Sum.elim N₁ N₂ k).Label}
    (h : AreJoinedLimits (𝓛 := SliceDatum.Label) x y w) :
    IsGlueingAlong l (fun i => (X i).pieces PairSpace
        (SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_left)
        (SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_right))
      (fun i => (W i).operators w 1) (W'.operators x 1) (W''.operators y 1) := by
  have hN'' (k) : (Sum.elim N₁ N₂ k).IsRegular := by
    rcases k with k | k
    exacts [hN (.inr k), hN' (.inr k)]
  have h1 (i : ι) := isOperatorClass (W i) hN'' w
  have h2 := isOperatorClass W' hN x
  have h3 := isOperatorClass W'' hN' y
  have h4 := MetricSlice.isGlueingAlong (A := SliceDatum.toMetricSlice) (F₀ := fun N => N.pairs)
    (F := fun N => N.spinc.pairs) SliceDatum.isIdentification_pairs_translate pairSymbol
    slicePair.toContinuousLinearEquiv slicePair.symm.toContinuousLinearEquiv
    (fun k => SpincBundle.isIdentification_pairs (W'.isIdentification_plus k))
    (fun k => SpincBundle.isIdentification_pairs (W''.isIdentification_plus k))
    (𝓛 := SliceDatum.Label) (x := x) (y := y) (w := w) (fun N s => s.term) hr
    (fun i => isUnion (hX i) (hW i))
    (fun i k => SpincBundle.isIdentification_pairs ((W i).isIdentification_plus k))
    (fun i => SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_left)
    (fun i => SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_right) h h1 h2 h3
  simp only [← operators_eq] at h4
  exact h4

end FurtherProofs.MonopoleKnot
