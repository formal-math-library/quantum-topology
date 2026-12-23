/-
Limits of sections over long necks on the two halves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CutLimits

/-!
# Limits on the halves

If the parts into which sections over long necks are cut in the neck have limits, then so do the
sections on the two halves.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.tendsto_leftJets`
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The distance from a glued element. -/
theorem Pieces.IsBoundedBy.norm_sub_glue_le {E F E' F' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] {P : Pieces E F E' F'} {c : ℝ}
    (hP : P.IsBoundedBy c) (u : E) (v : E') : ‖u - P.glue v‖ ≤ c * ‖P.cut u - v‖ := by
  simpa only [map_sub, P.glue_cut] using hP.norm_glue (P.cut u - v)

namespace LongNeck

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
  [SigmaCompactSpace R] [T2Space R] {n : ℕ} {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n}
  {s : L → ℝ} {s' : R → ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F' : MetricBundle T' V} {F'' : MetricBundle T'' V}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) n} {F : ∀ i, MetricBundle (T i) V}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {hF' : ∀ i, F'.IsIdentification (F i) (X i).left}
  {hF'' : ∀ i, F''.IsIdentification (F i) (X i).right}

/-- **The limits on the halves** of sections whose parts have limits. -/
theorem tendsto_leftJets (hr : Tendsto r l atTop) {y : ∀ i, (F i).jets} {p : F'.jets × F''.jets}
    (h : Tendsto (fun i => ((X i).pieces W (hF' i) (hF'' i)).cut (y i)) l (𝓝 p)) :
    Tendsto (fun i => (X i).leftJets (hF' i) (y i)) l (𝓝 p.1) ∧
      Tendsto (fun i => (X i).swap.leftJets (hF'' i) (y i)) l (𝓝 p.2) := by
  have h1 := ((tendsto_cutJets_self X hr p.1).prodMk_nhds
    (tendsto_cutJets_self (fun i => (X i).swap) hr p.2))
  have h2 := ((tendsto_iff_norm_sub_tendsto_zero.1 h).add
    (tendsto_iff_norm_sub_tendsto_zero.1 h1)).const_mul 4
  rw [add_zero, mul_zero] at h2
  have h3 : Tendsto (fun i => ‖(((), ()), y i) - (X i).glueVariation Unit Unit (hF' i) (hF'' i)
      (((), p.1), ((), p.2))‖) l (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h2
    filter_upwards [hr.eventually_ge_atTop neckSlope] with i hi
    have h3 := ((X i).isBoundedBy_pieces (W := W) (hF' := hF' i) (hF'' := hF'' i)
      hi).norm_sub_glue_le (y i)
    refine le_trans (le_of_eq ?_) ((h3 _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le_norm_sub_add_norm_sub _ p _).trans_eq
        (congrArg _ (norm_sub_rev _ _))) (by norm_num)))
    exact (Prod.norm_def _).trans (max_eq_right ((norm_eq_zero.2 (Subsingleton.elim _ _)).trans_le
      (norm_nonneg _)))
  exact ⟨(tendsto_toHalf_of_norm_sub (φ := id) hr norm_fst_le h3
      (tendsto_toHalf_glueVariation X hF' hF'' hr _)).snd_nhds,
    (tendsto_toHalf_of_norm_sub (X := fun i => (X i).swap) (φ := id) hr norm_snd_le h3
      (tendsto_toHalf_swap_glueVariation X hF' hF'' hr _)).snd_nhds⟩

end LongNeck

end FurtherProofs.InstantonKnot
