/-
The gap of a glued spinor on four-manifolds with a long neck.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.PhaseGap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Gap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.MatchedPairs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.MetricBound

/-!
# The gap of glued spinors

Let pairs on the halves of longer and longer necks have the same limits on the neck.  Then they are
close there, so the glued pair is close to both.  If the limits are irreducible, its spinor has a
gap which does not depend on the length of the neck.

## Main results

* `FurtherProofs.MonopoleKnot.IsNeckOf.eventually_norm_sub_le`: the pairs are close on the neck.
* `FurtherProofs.MonopoleKnot.IsStretching.exists_hasPhaseGap_glue`: the gap.
-/

open scoped Manifold ContDiff NNReal
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L]
  {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H'' R] [IsManifold I'' ∞ R]
  {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4} {S' : SpincBundle T'}
  {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*} {N : K → SliceDatum}
  {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {S : ∀ i, SpincBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {a : L → PairSpace} {b : R → PairSpace} {x : ∀ k, MonopoleFloer.Field (N k).Slice}
  {y : ∀ k, MonopoleFloer.Field (N₁ k).Slice} {y' : ∀ k, MonopoleFloer.Field (N₂ k).Slice}

/-- **Pairs with the same limits on a long neck** are close there. -/
theorem IsNeckOf.eventually_norm_sub_le [Finite K] (hX : ∀ i, IsNeckOf (X i) (S i) W' W'')
    (hr : Tendsto r l atTop) (hx : ∀ k, IsSmoothField (x k))
    (ha : SpincBundle.IsAsymptotic W'.toEnd a fun | .inl k => x k | .inr k => y k)
    (hb : SpincBundle.IsAsymptotic W''.toEnd b fun | .inl k => x k | .inr k => y' k) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ i in l, ∀ q, |(X i).time q| ≤ r i / 2 →
      ‖b ((X i).right.symm q) - a ((X i).left.symm q)‖ ≤ δ := by
  have h1 (k : K) : ∃ R, ∀ t, R < ε k * t → ∀ q, ‖a (W'.map (.inl k) (t, q)) -
      (N k).pathEquiv (0, fun _ => x k) (0, q)‖ ≤ δ / 2 := by
    obtain ⟨r, η, hη, h⟩ := ha.2 (.inl k)
    exact h.exists_norm_sub_le hη ha.1 (hx k) (half_pos hδ)
  have h2 (k : K) : ∃ R, ∀ t, R < ε' k * t → ∀ q, ‖b (W''.map (.inl k) (t, q)) -
      (N k).pathEquiv (0, fun _ => x k) (0, q)‖ ≤ δ / 2 := by
    obtain ⟨r, η, hη, h⟩ := hb.2 (.inl k)
    exact h.exists_norm_sub_le hη hb.1 (hx k) (half_pos hδ)
  choose A hA using h1
  choose B hB using h2
  obtain ⟨A', hA'⟩ := Finite.exists_le A
  obtain ⟨B', hB'⟩ := Finite.exists_le B
  filter_upwards [hr.eventually_ge_atTop (2 * max A' B')] with i hi q hq
  obtain ⟨hq1, hq2⟩ := abs_le.1 hq
  have hri := (X i).pos
  obtain ⟨h3, h4⟩ := (X i).left_symm_eq (y := q) (by linarith)
  obtain ⟨k, t, p, h5, h6, h7⟩ := (hX i).exists_map_eq (x := (X i).left.symm q) (by linarith)
    (by linarith)
  rw [h3] at h7
  have h8 := hA k (ε k * t) (by
    rw [← mul_assoc, show ε k * ε k = 1 from W'.sign_mul_self (.inl k), one_mul]
    linarith [hA' k, le_max_left A' B']) p
  have h9 := hB k (ε' k * (2 * r i + 6 - t)) (by
    rw [← mul_assoc, show ε' k * ε' k = 1 from W''.sign_mul_self (.inl k), one_mul]
    linarith [hB' k, le_max_right A' B']) p
  rw [← h5, h7]
  rw [norm_sub_rev] at h8
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h9 h8).trans_eq (add_halves δ))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E''] in
/-- The glued section is close to the section over the left half. -/
private theorem abs_norm_snd_sub_le {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {T : MetricFrame I M 4} {r : ℝ} (X : LongNeck T' s T'' s' T r) {δ : ℝ}
    (hδ : 0 ≤ δ) (hab : ∀ q, |X.time q| ≤ r / 2 → ‖b (X.right.symm q) - a (X.left.symm q)‖ ≤ δ)
    {q : M} (hq : X.time q < r / 2) :
    |‖(X.glue a b q).snd‖ - ‖(a (X.left.symm q)).snd‖| ≤ δ := by
  refine (abs_norm_sub_norm_le _ _).trans
    ((WithLp.norm_snd_le _ (X.glue a b q - a (X.left.symm q))).trans ?_)
  rcases le_or_gt (X.time q) (-(r / 2)) with h0 | h0
  · rwa [X.glue_eq a b h0, sub_self, norm_zero]
  · rw [X.glue_sub, norm_smul, Real.norm_of_nonneg (X.swap.weight_nonneg q)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (X.swap.weight_le_one q)).trans
      (hab q (abs_le.2 ⟨h0.le, hq.le⟩))

variable [MeasurableSpace E] [BorelSpace E] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L]
  [BoundarylessManifold I' L] [T2Space L] [SigmaCompactSpace L]
  [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R] [BorelSpace R]
  [BoundarylessManifold I'' R] [T2Space R] [SigmaCompactSpace R]
  {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ']
  [NormedSpace ℝ Φ'] {W : ∀ i, (S i).Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)}
  {P : ∀ i, (S i).Family (Λ × Λ')} {P' : S'.Family Λ} {P'' : S''.Family Λ'}
  {C : ∀ i, Λ × Λ' → (M i → PairSpace) → Φ × Φ'} {C' : Λ → (L → PairSpace) → Φ}
  {C'' : Λ' → (R → PairSpace) → Φ'} [Finite K] [Finite κ] [Finite κ']

/-- **The glued spinor** has a gap which does not depend on the length of the neck. -/
theorem IsStretching.exists_hasPhaseGap_glue (h : IsStretching l X W' W'' W P P' P'' C C' C'')
    (hx : ∀ k, (N k).IsNondegenerate (x k)) (hy : ∀ k, (N₁ k).IsNondegenerate (y k))
    (hy' : ∀ k, (N₂ k).IsNondegenerate (y' k))
    (ha : SpincBundle.IsAsymptotic W'.toEnd a fun | .inl k => x k | .inr k => y k)
    (hb : SpincBundle.IsAsymptotic W''.toEnd b fun | .inl k => x k | .inr k => y' k) :
    ∃ D : ℝ≥0, ∀ᶠ i in l, HasPhaseGap (T i) (fun q => ((X i).glue a b q).snd) D := by
  obtain ⟨D', hD'⟩ := W'.exists_hasPhaseGap_of_isAsymptotic h.hasRegularEnds_left.exists_lt_time
    (by rintro (k | k); exacts [(hx k).1.smooth, (hy k).1.smooth])
    (by rintro (k | k); exacts [(hx k).1.spinor_ne_zero, (hy k).1.spinor_ne_zero]) ha
  obtain ⟨D'', hD''⟩ := W''.exists_hasPhaseGap_of_isAsymptotic h.hasRegularEnds_right.exists_lt_time
    (by rintro (k | k); exacts [(hx k).1.smooth, (hy' k).1.smooth])
    (by rintro (k | k); exacts [(hx k).1.spinor_ne_zero, (hy' k).1.spinor_ne_zero]) hb
  set D := max D' D''
  set δ : ℝ := (4 * (1 + D))⁻¹
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [D.coe_nonneg])
  refine ⟨4 * D + 2, ?_⟩
  filter_upwards [IsNeckOf.eventually_norm_sub_le h.isNeckOf h.tendsto (fun k => (hx k).1.smooth) ha
    hb hδ, h.tendsto.eventually_ge_atTop (neckSlope / δ)] with i hab hi
  have hr := (X i).pos
  have h1 : neckSlope / r i ≤ δ := by
    rw [div_le_iff₀ hδ] at hi
    rwa [div_le_iff₀ hr, mul_comm]
  have h2 := (X i).isSmooth_glue
    (SpincBundle.isIdentification_pairs (h.isNeckOf i).isIdentification_plus_left)
    (SpincBundle.isIdentification_pairs (h.isNeckOf i).isIdentification_plus_right) ha.1 hb.1
  refine (X i).hasPhaseGap (hD'.mono (le_max_left _ _)) (hD''.mono (le_max_right _ _))
    (MetricBundle.isSmooth_prod.1 h2).2.stronglyMeasurable.aestronglyMeasurable
    (fun q hq => abs_norm_snd_sub_le (X i) hδ.le hab hq) (fun q hq => ?_) hδ1
    ((div_le_one hr).1 (h1.trans hδ1)) ?_
  · have h3 := abs_norm_snd_sub_le (X i).swap (a := b) (b := a) hδ.le (fun q hq => ?_) (q := q) (by
      rw [LongNeck.swap_time]
      linarith)
    · rwa [LongNeck.swap_glue] at h3
    · rw [LongNeck.swap_time, abs_neg] at hq
      exact (norm_sub_rev _ _).trans_le (hab q hq)
  · have h3 : (neckSlope / r i) ^ 2 ≤ δ ^ 2 :=
      pow_le_pow_left₀ (div_nonneg neckSlope_nonneg hr.le) h1 2
    have h4 : δ * (4 * (1 + D)) = 1 := inv_mul_cancel₀ (by positivity)
    have h5 := mul_nonneg D.coe_nonneg hδ.le
    have h6 := mul_le_mul (show D * δ ≤ 1 / 4 by linarith) (show δ ≤ 1 / 4 by linarith) hδ.le
      (by norm_num)
    have h7 := mul_le_mul_of_nonneg_left h3 D.coe_nonneg
    linarith

end FurtherProofs.MonopoleKnot
