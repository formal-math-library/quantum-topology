/-
Slice maps on long necks are uniformly continuous at zero.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedZero

/-!
# Small values on long necks

On the halves of longer and longer necks let maps tend to two given ones which vanish at zero.  Then
their values at small variations are small, and this does not depend on the length of the neck.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.exists_norm_apply_le`
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] {n : ℕ} {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n} {s : L → ℝ}
  {s' : R → ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {F' : MetricBundle T' V}
  {F'' : MetricBundle T'' V} {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] {T : ∀ i, MetricFrame I (M i) n}
  {F : ∀ i, MetricBundle (T i) V} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {hF' : ∀ i, F'.IsIdentification (F i) (X i).left} {ε : ℝ}

/-- Small values on the left half. -/
private theorem exists_norm_restrict_le {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'}
    {S : ∀ i, Λ × (F i).jets → Lp W 2 (T i).volume × Φ} {S' : Λ' × F'.jets → Lp W 2 T'.volume × Φ'}
    {δ : ι → F'.jets} (h : ∀ ε > 0, ∀ᶠ i in l, (X i).IsHalfMap (hF' i) π ϖ (S i) S' (δ i) ε)
    (hδ : Tendsto δ l (𝓝 0)) (hr : Tendsto r l atTop) (hπ : ∀ l, ‖π l‖ ≤ ‖l‖)
    (hS' : ContinuousAt S' 0) (h0 : S' 0 = 0) (hε : 0 < ε) :
    ∃ ρ > 0, ∀ᶠ i in l, ∀ y, ‖y‖ ≤ ρ → ‖(X i).restrict W ϖ (S i y)‖ ≤ ε := by
  obtain ⟨η, hη, h1⟩ := Metric.continuousAt_iff.1 hS' (ε / 3) (by positivity)
  refine ⟨min 1 (η / 4), by positivity, ?_⟩
  filter_upwards [h (ε / 3) (by positivity), NormedAddGroup.tendsto_nhds_zero.1 hδ (η / 2)
    (by positivity), hr.eventually_ge_atTop (8 * neckSlope)] with i h2 h3 h4 y hy
  have h5 := norm_toHalf_le (X := X i) (hF' := hF' i) h4 hπ y
  have h6 : ‖((0 : Λ'), δ i) + (X i).toHalf (hF' i) π y‖ < η := by
    refine (norm_add_le _ _).trans_lt ?_
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    linarith [hy.trans (min_le_right _ _)]
  have h7 := h1 ((dist_zero_right _).trans_lt h6)
  rw [h0, dist_zero_right] at h7
  have h8 : (X i).restrict W ϖ (S i y) = ((X i).restrict W ϖ (S i y - S i 0) -
      (X i).trim W Φ' (S' ((0, δ i) + (X i).toHalf (hF' i) π y) - S' ((0, δ i) +
        (X i).toHalf (hF' i) π 0))) + ((X i).restrict W ϖ (S i 0) - (X i).trim W Φ' (S' (0, δ i))) +
          (X i).trim W Φ' (S' ((0, δ i) + (X i).toHalf (hF' i) π y)) := by
    rw [map_zero, add_zero, map_sub, map_sub]
    abel
  rw [h8]
  refine (norm_add₃_le.trans (add_le_add_three (h2.norm_sub_le y 0) h2.norm_zero_le
    (((X i).norm_trim_le _).trans h7.le))).trans ?_
  rw [sub_zero]
  nlinarith [hy.trans (min_le_left _ _)]

variable {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ''] [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E'']
  [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R]
  [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  {hF'' : ∀ i, F''.IsIdentification (F i) (X i).right}
  {S : ∀ i, (Λ' × Λ'') × (F i).jets → Lp W 2 (T i).volume × (Φ' × Φ'')}
  {S' : Λ' × F'.jets → Lp W 2 T'.volume × Φ'} {S'' : Λ'' × F''.jets → Lp W 2 T''.volume × Φ''}
  {δ' : ι → F'.jets} {δ'' : ι → F''.jets}

/-- **Small variations have small values**, independently of the length of the neck. -/
theorem exists_norm_apply_le (h' : ∀ ε > 0, ∀ᶠ i in l,
      (X i).IsHalfMap (hF' i) (.fst ℝ Λ' Λ'') (.fst ℝ Φ' Φ'') (S i) S' (δ' i) ε)
    (h'' : ∀ ε > 0, ∀ᶠ i in l,
      (X i).swap.IsHalfMap (hF'' i) (.snd ℝ Λ' Λ'') (.snd ℝ Φ' Φ'') (S i) S'' (δ'' i) ε)
    (hδ' : Tendsto δ' l (𝓝 0)) (hδ'' : Tendsto δ'' l (𝓝 0)) (hr : Tendsto r l atTop)
    (hS' : ContinuousAt S' 0) (hS'' : ContinuousAt S'' 0) (h0' : S' 0 = 0) (h0'' : S'' 0 = 0)
    (hε : 0 < ε) : ∃ ρ > 0, ∀ᶠ i in l, ∀ y, ‖y‖ ≤ ρ → ‖S i y‖ ≤ ε := by
  obtain ⟨ρ', hρ', h1⟩ := exists_norm_restrict_le h' hδ' hr norm_fst_le hS' h0' (half_pos hε)
  obtain ⟨ρ'', hρ'', h2⟩ := exists_norm_restrict_le (X := fun i => (X i).swap) h'' hδ'' hr
    norm_snd_le hS'' h0'' (half_pos hε)
  refine ⟨min ρ' ρ'', lt_min hρ' hρ'', ?_⟩
  filter_upwards [h1, h2] with i h3 h4 y hy
  refine ((X i).norm_le_add_restrict (S i y)).trans ?_
  linarith [h3 y (hy.trans (min_le_left _ _)), h4 y (hy.trans (min_le_right _ _))]

end FurtherProofs.InstantonKnot.LongNeck
