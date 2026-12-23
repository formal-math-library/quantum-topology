/-
The metrics of families of Seiberg-Witten equations on manifolds with long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Line
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.One
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Family

/-!
# Metrics on unions

On a manifold with a long neck the metrics of a family are those of the families on the halves.

## Main result

* `FurtherProofs.MonopoleKnot.IsStretching.metric_eq_one`: families which keep the metric.
-/

open scoped Manifold ContDiff

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R]
  {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4} {S' : SpincBundle T'}
  {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*} {N : K → SliceDatum}
  {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ']
  [NormedSpace ℝ Φ'] {ι : Type*} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] {T : ∀ i, MetricFrame I (M i) 4} {S : ∀ i, SpincBundle (T i)}
  {r : ι → ℝ} {l : Filter ι} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}
  {W : ∀ i, (S i).Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)} {P : ∀ i, (S i).Family (Λ × Λ')}
  {P' : S'.Family Λ} {P'' : S''.Family Λ'} {C : ∀ i, Λ × Λ' → (M i → PairSpace) → Φ × Φ'}
  {C' : Λ → (L → PairSpace) → Φ} {C'' : Λ' → (R → PairSpace) → Φ'}

/-- If the families on the halves keep the metric, then so do those on the unions. -/
theorem IsStretching.metric_eq_one (h : IsStretching l X W' W'' W P P' P'' C C' C'')
    (h' : ∀ m, P'.metric m = 1) (h'' : ∀ m, P''.metric m = 1) (i : ι) (m : Λ × Λ') :
    (P i).metric m = 1 := by
  obtain ⟨R₀, hR⟩ := h.exists_isHalf
  obtain ⟨h1, h2, -, -⟩ := hR i
  refine MetricFrame.Stretch.ext (funext fun y => ?_)
  rcases lt_or_ge ((X i).time y) (r i) with hy | hy
  · have h3 : y ∈ (X i).left.target := (X i).isNeckHalf_left.target_eq ▸ hy
    have h4 := (X i).left.map_target h3
    rw [(X i).isNeckHalf_left.source_eq] at h4
    have h5 := h1.metric_eq m _ h4
    rwa [(X i).left.right_inv h3, h'] at h5
  · have h3 : y ∈ (X i).right.target := by
      rw [(X i).isNeckHalf_right.target_eq]
      exact (neg_nonpos.2 ((X i).pos.le.trans hy)).trans_lt (X i).pos
    have h4 := (X i).right.map_target h3
    rw [(X i).isNeckHalf_right.source_eq] at h4
    have h5 := h2.metric_eq m _ h4
    rwa [(X i).right.right_inv h3, h''] at h5

end FurtherProofs.MonopoleKnot
