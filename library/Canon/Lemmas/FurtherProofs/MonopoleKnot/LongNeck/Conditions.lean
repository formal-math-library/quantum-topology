/-
Conditions on long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Condition
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Edge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.GluedPair
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Within

/-!
# Conditions on long necks

A condition on the pairs on a four-manifold with a long neck may be given by a condition on one
half.  Near a glued pair its value is then near that of the half.

## Main result

* `FurtherProofs.MonopoleKnot.tendsto_condition`
-/

open scoped ContDiff Topology
open Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L] {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*}
  [TopologicalSpace R] [ChartedSpace H'' R] [IsManifold I'' ∞ R] {T' : MetricFrame I' L 4}
  {T'' : MetricFrame I'' R 4} {S' : SpincBundle T'} {s : L → ℝ} {s' : R → ℝ} {ι : Type*}
  {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {S : ∀ i, SpincBundle (T i)} {r : ι → ℝ}
  {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}

/-- **Conditions near glued pairs** tend to the values of the conditions on the first half. -/
theorem tendsto_condition (hr : Tendsto r l atTop)
    (hX : ∀ i, S'.pairs.IsIdentification (S i).pairs (X i).left) {e : (L → PairSpace) → ℝ}
    (he : S'.theory.IsCondition fun _ : Unit => e) {b : ∀ i, (M i → PairSpace) → ℝ} {R₀ : ℝ}
    (hb : ∀ i v u, (S i).theory.IsField v → S'.theory.IsField u →
      (∀ x, s x < R₀ → v ((X i).left x) = u x) → b i v = e u) {z : L → PairSpace}
    (hz : S'.theory.IsField z) {z' : R → PairSpace} {v : ∀ i, M i → PairSpace}
    (hv : ∀ᶠ i in l, (S i).theory.IsField (v i))
    (hvz : ∀ d > 0, ∀ᶠ i in l, (S i).IsWithin d (v i) ((X i).glue z z')) :
    Tendsto (fun i => b i (v i)) l (𝓝 (e z)) := by
  obtain ⟨c, hc, hce⟩ := he.exists_contDiff hz
  obtain ⟨C, hC⟩ := hz.2
  have h0 : e z = c ((), 0) := (congrArg e (add_zero z).symm).trans (hce () 0 0 .zero)
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  obtain ⟨η, hη, hcη⟩ := Metric.continuous_iff.1 hc.continuous ((), 0) δ hδ
  filter_upwards [hv, hvz (η / 3) (by positivity), hr.eventually_ge_atTop (4 * R₀),
    hr.eventually_ge_atTop (8 * neckSlope)] with i ⟨hvs, B, hB⟩ ⟨J, hJ, hJη⟩ h1 h2
  have hri := (X i).pos
  -- the difference before the neck
  have h3 := (X i).isSharedCutoff_edge (a := -(11 / 16)) (by norm_num)
  let K : S'.pairs.jets := h3.cutJets (hX i) ((S i).pairs.toJet J)
  let w (x : L) : PairSpace := edge (-(11 / 16)) (s x / r i - 1) •
    (v i ((X i).left x) - (X i).glue z z' ((X i).left x))
  have hK : S'.pairs.IsJet K.1 w := h3.isJet_cutJets (hX i) (J := (S i).pairs.toJet J) hJ.fst
  have hw (x : L) : z x + w x = z x + edge (-(11 / 16)) (s x / r i - 1) •
      (v i ((X i).left x) - z x) := by
    rcases le_or_gt (s x) (r i / 2) with h | h
    · rw [← (X i).glue_left z z' h]
    · have h4 : edge (-(11 / 16)) (s x / r i - 1) = 0 := edge_eq_zero (by
        have h5 := (lt_div_iff₀ hri).2 (show 1 / 2 * r i < s x by linarith)
        linarith)
      simp only [w, h4, zero_smul]
  have h4 : S'.theory.IsField (z + w) := by
    refine ⟨hz.1.add hK.isSmooth, C + (B + C), fun x => ?_⟩
    rw [Pi.add_apply, hw]
    refine norm_add_le_of_le (hC x) ((norm_smul_le _ _).trans ?_)
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_edge_le _ _)).trans
      (norm_sub_le_of_le (hB _) (hC x))
  have h5 : b i (v i) = c ((), K) := by
    refine (hb i (v i) (z + w) ⟨hvs, B, hB⟩ h4 fun x hx => ?_).trans (hce () K w hK)
    have h6 : edge (-(11 / 16)) (s x / r i - 1) = 1 := edge_eq_one (by
      have h7 := (div_lt_iff₀ hri).2 (show s x < 1 / 4 * r i by linarith)
      linarith)
    rw [Pi.add_apply, hw, h6, one_smul, add_sub_cancel]
  have h6 : 8 * neckSlope / r i ≤ 1 := (div_le_one hri).2 h2
  have h7 : ‖(S i).pairs.toJet J‖ ≤ ‖J‖ := WithLp.norm_fst_le _ J.1
  have h8 : ‖K‖ ≤ 2 * (η / 3) := (h3.norm_cutJets_le (hX i) ((S i).pairs.toJet J)).trans
    (mul_le_mul (by linarith) (h7.trans hJη) (norm_nonneg _) (by norm_num))
  rw [h0, h5]
  exact hcη _ (max_lt ((dist_self _).trans_lt hη)
    ((dist_zero_right K).trans_lt (h8.trans_lt (by linarith))))

end FurtherProofs.MonopoleKnot
