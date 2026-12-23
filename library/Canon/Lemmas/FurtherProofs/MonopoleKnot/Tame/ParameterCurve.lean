/-
A smooth curve of functions on a three-manifold that passes through all directions.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LocalAverage
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# A curve through all directions

The smooth functions on a compact three-manifold with values in a finite-dimensional space contain a
smooth curve which passes through all small multiples of the rational combinations of a dense
sequence.

## Main definition

* `FurtherProofs.MonopoleKnot.DenseCurve Y E`: the curve with the sequence.

## Main results

* `FurtherProofs.MonopoleKnot.exists_weights_contDiff_tsum`: smooth series.
* `FurtherProofs.MonopoleKnot.nonempty_denseCurve`: the curve exists.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Countably many smooth maps with compact support have positive weights with which their series is
smooth. -/
theorem exists_weights_contDiff_tsum {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {g : ℕ → F → E}
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hc : ∀ i, HasCompactSupport (g i)) :
    ∃ w : ℕ → ℝ, (∀ i, 0 < w i) ∧ ContDiff ℝ ∞ fun x => ∑' i, w i • g i x := by
  have hC (i k : ℕ) : ∃ C, ∀ x, ‖iteratedFDeriv ℝ k (g i) x‖ ≤ C :=
    ((hc i).iteratedFDeriv k).exists_bound_of_continuous
      ((hg i).continuous_iteratedFDeriv (mod_cast le_top))
  choose C hC using hC
  have hs (i : ℕ) : 0 < 1 + ∑ k ∈ Finset.range (i + 1), |C i k| :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨fun i => (1 / 2) ^ i / (1 + ∑ k ∈ Finset.range (i + 1), |C i k|),
    fun i => div_pos (by positivity) (hs i), contDiff_tsum_of_eventually
      (v := fun _ i => (1 / 2) ^ i) (fun i => (hg i).const_smul _)
        (fun _ _ => summable_geometric_two) fun k _ => ?_⟩
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop k] with i hi x
  rw [iteratedFDeriv_const_smul_apply' ((hg i).contDiffAt.of_le (mod_cast le_top)), norm_smul,
    Real.norm_of_nonneg (by have := hs i; positivity), div_mul_eq_mul_div, div_le_iff₀ (hs i)]
  refine mul_le_mul_of_nonneg_left ((hC i k x).trans ((le_abs_self _).trans ?_)) (by positivity)
  exact (Finset.single_le_sum (f := fun k => |C i k|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (by omega))).trans (le_add_of_nonneg_left zero_le_one)

variable {Y : Type*} [TopologicalSpace Y] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous functions on a closed subset of Euclidean space are limits of smooth ones. -/
theorem exists_contDiff_norm_sub_lt {n : ℕ} {e : Y → EuclideanSpace ℝ (Fin n)}
    (he : Topology.IsClosedEmbedding e) {v : Y → E} (hv : Continuous v) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : EuclideanSpace ℝ (Fin n) → E, ContDiff ℝ ∞ u ∧ ∀ y, ‖u (e y) - v y‖ < ε := by
  have hl (x : EuclideanSpace ℝ (Fin n)) :
      ∃ c, ∀ᶠ z in 𝓝 x, c ∈ ⋂ (y) (_ : e y = z), Metric.ball (v y) ε := by
    simp only [mem_iInter, Metric.mem_ball]
    by_cases hx : x ∈ range e
    · obtain ⟨y, rfl⟩ := hx
      have h : ∀ᶠ z in 𝓝 y, dist (v y) (v z) < ε := by
        simpa only [dist_comm] using hv.continuousAt.eventually (Metric.ball_mem_nhds (v y) hε)
      rw [he.isInducing.nhds_eq_comap, Filter.eventually_comap] at h
      exact ⟨v y, h⟩
    · exact ⟨0, (he.isClosed_range.isOpen_compl.eventually_mem hx).mono fun z hz y hy =>
        (hz ⟨y, hy⟩).elim⟩
  obtain ⟨u, hu⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := (⊤ : ℕ∞))
    𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun x => convex_iInter₂ fun y _ => convex_ball _ _) hl
  refine ⟨u, u.contMDiff.contDiff, fun y => ?_⟩
  rw [← dist_eq_norm]
  exact mem_iInter₂.1 (hu (e y)) y rfl

/-- A smooth curve of functions that contains all small multiples of the rational combinations of a
dense sequence. -/
structure DenseCurve (Y : Type*) [TopologicalSpace Y] [ChartedSpace Space Y] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The curve. -/
  curve : ℝ → Y → E
  /-- The dense sequence. -/
  seq : ℕ → Y → E
  isSmoothFunctionFamily_curve : IsSmoothFunctionFamily curve
  contMDiff_seq : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ (seq n)
  exists_norm_sub_le : ∀ v : Y → E, ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ v → ∀ ε > 0, ∃ n, ∀ y,
    ‖seq n y - v y‖ ≤ ε
  exists_curve_eq : ∀ c : ℕ →₀ ℚ, ∃ τ₀ > 0, ∀ τ ∈ Icc (0 : ℝ) τ₀, ∃ s ∈ Icc (0 : ℝ) 1, ∀ y,
    curve s y = τ • c.sum fun n r => (r : ℝ) • seq n y

/-- **A curve through all directions** exists. -/
theorem nonempty_denseCurve (Y : Type*) [TopologicalSpace Y] [ChartedSpace Space Y]
    [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] : Nonempty (DenseCurve Y E) := by
  obtain ⟨n, e, he, hec, -⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := Y)
  have := ChartedSpace.secondCountable_of_sigmaCompact Space Y
  -- smooth functions on Euclidean space whose restrictions are dense
  let D : Set C(Y, E) :=
    {f | ∃ u : EuclideanSpace ℝ (Fin n) → E, ContDiff ℝ ∞ u ∧ ∀ y, f y = u (e y)}
  have : Nonempty D := ⟨⟨0, fun _ => 0, contDiff_const, fun _ => rfl⟩⟩
  choose u hu hfu using fun i => (TopologicalSpace.denseSeq D i).2
  obtain ⟨c, hc⟩ := exists_surjective_nat (ℕ →₀ ℚ)
  obtain ⟨R, hR⟩ := (isCompact_range hec.continuous).isBounded.subset_closedBall 0
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨|R| + 1, |R| + 2, by positivity, by simp⟩
  have hχ (y : Y) : χ (e y) = 1 := χ.one_of_mem_closedBall
    (Metric.closedBall_subset_closedBall (by linarith [le_abs_self R]) (hR ⟨y, rfl⟩))
  -- bumps on disjoint intervals
  let b (t : ℝ) : ℝ := Real.smoothTransition t * Real.smoothTransition (1 - t)
  have hb : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have hb0 {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) : b t = 0 := by
    rcases ht with ht | ht
    · simp [b, Real.smoothTransition.zero_of_nonpos ht]
    · simp [b, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ht)]
  let g (i : ℕ) (x : ℝ × EuclideanSpace ℝ (Fin n)) : E :=
    (b (2 ^ (i + 1) * x.1 - 1) * χ x.2) • (c i).sum fun n r => (r : ℝ) • u n x.2
  have hg (i : ℕ) : ContDiff ℝ ∞ (g i) := ((hb.comp (by fun_prop)).mul
    (χ.contDiff.comp contDiff_snd)).smul
      (ContDiff.sum fun n _ => ((hu n).comp contDiff_snd).const_smul _)
  have hgc (i : ℕ) : HasCompactSupport (g i) := by
    refine .of_support_subset_isCompact (isCompact_Icc.prod χ.hasCompactSupport)
      (K := Icc (0 : ℝ) 1 ×ˢ tsupport χ) fun x hx => ?_
    have h2 : (2 : ℝ) ≤ 2 ^ (i + 1) := le_self_pow₀ one_le_two (by simp)
    have h0 : b (2 ^ (i + 1) * x.1 - 1) * χ x.2 ≠ 0 := fun h => hx (by simp [g, h])
    refine ⟨⟨?_, ?_⟩, subset_tsupport χ (right_ne_zero_of_mul h0)⟩ <;> by_contra! h
    · exact left_ne_zero_of_mul h0 (hb0 (.inl (by nlinarith)))
    · exact left_ne_zero_of_mul h0 (hb0 (.inr (by nlinarith)))
  obtain ⟨w, hw, hW⟩ := exists_weights_contDiff_tsum hg hgc
  refine ⟨⟨fun s y => ∑' i, w i • g i (s, e y), fun n y => u n (e y), hW.contMDiff.comp
    (contMDiff_fst.prodMk_space (he.comp contMDiff_snd)), fun n => (hu n).contMDiff.comp he,
    fun v hv ε hε => ?_, fun c' => ?_⟩⟩
  · obtain ⟨u', hu', h'⟩ := exists_contDiff_norm_sub_lt hec hv.continuous (half_pos hε)
    obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq D).exists_dist_lt
      ⟨⟨fun y => u' (e y), hu'.continuous.comp hec.continuous⟩, u', hu', fun _ => rfl⟩ (half_pos hε)
    refine ⟨i, fun y => ?_⟩
    have h1 := (ContinuousMap.dist_apply_le_dist y).trans_lt hi
    rw [hfu i y, dist_comm, dist_eq_norm] at h1
    exact (norm_sub_le_norm_sub_add_norm_sub _ (u' (e y)) _).trans
      ((add_lt_add h1 (h' y)).le.trans_eq (add_halves ε))
  obtain ⟨i, rfl⟩ := hc c'
  refine ⟨w i * b (1 / 2), mul_pos (hw i) (mul_pos (Real.smoothTransition.pos_of_pos (by norm_num))
    (Real.smoothTransition.pos_of_pos (by norm_num))), fun τ hτ => ?_⟩
  obtain ⟨t, ht, hbt⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hb.continuous.continuousOn (show τ / w i ∈ Icc (b 0) (b (1 / 2)) from
      ⟨by rw [hb0 (.inl le_rfl)]; exact div_nonneg hτ.1 (hw i).le, by
        rw [div_le_iff₀ (hw i), mul_comm]; exact hτ.2⟩)
  have h2 (j : ℕ) : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
  refine ⟨(t + 1) / 2 ^ (i + 1), ⟨by have := ht.1; positivity, ?_⟩, fun y => ?_⟩
  · rw [div_le_one (by positivity)]
    have : (2 : ℝ) ≤ 2 ^ (i + 1) := le_self_pow₀ one_le_two (by simp)
    linarith [ht.2]
  refine (tsum_eq_single i fun j hj => ?_).trans ?_
  · have hz : b (2 ^ (j + 1) * ((t + 1) / 2 ^ (i + 1)) - 1) = 0 := by
      rcases hj.lt_or_gt with h | h <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
      · refine hb0 (.inl ?_)
        have : (2 : ℝ) ≤ 2 ^ (k + 1) := le_self_pow₀ one_le_two (by simp)
        rw [sub_nonpos, ← mul_div_assoc, div_le_one (by positivity),
          show j + k + 1 + 1 = j + 1 + (k + 1) by omega, pow_add _ (j + 1)]
        exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)
      · refine hb0 (.inr ?_)
        have : (2 : ℝ) ≤ 2 ^ (k + 1) := le_self_pow₀ one_le_two (by simp)
        rw [show i + k + 1 + 1 = k + 1 + (i + 1) by omega, pow_add _ (k + 1), mul_assoc,
          mul_div_cancel₀ _ (h2 i)]
        nlinarith [ht.1]
    simp [g, hz]
  · have hz : b (2 ^ (i + 1) * ((t + 1) / 2 ^ (i + 1)) - 1) = τ / w i := by
      rw [mul_div_cancel₀ _ (h2 i), add_sub_cancel_right, hbt]
    simp only [g, hz, hχ, mul_one, smul_smul, mul_div_cancel₀ _ (hw i).ne']

end FurtherProofs.MonopoleKnot
