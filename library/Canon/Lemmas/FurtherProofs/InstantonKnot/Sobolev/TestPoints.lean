/-
Sections with bounded derivatives are controlled by their values at finitely many points.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.SquareLength
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Morrey

/-!
# Sections which are small at finitely many points

A section of a metric bundle with a bounded derivative is small on a compact set if it is small at
finitely many points.  These points can be taken from any dense set, and they depend on the bounds,
but not on the section and the bundle.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.exists_finite_forall_norm_le`
-/

open scoped Manifold ContDiff Topology ENNReal
open Set MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- **Sections with a bounded derivative** are small on a compact set if they are so at finitely
many points. -/
theorem MetricFrame.exists_finite_forall_norm_le {n : ℕ} (T : MetricFrame I M n) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {O K D : Set M}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O) (hD : Dense D) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R ⊆ O ∩ D, R.Finite ∧ ∀ (F : MetricBundle T V) (f : M → V), (∀ x ∈ O, F.IsSmoothAt f x) →
      (∀ x ∈ O ∩ D, ‖f x‖ ≤ C ∧ ∀ i, ‖F.deriv i f x‖ ≤ C) → (∀ x ∈ R, ‖f x‖ ≤ ε) →
        ∀ x ∈ K, ‖f x‖ ≤ 2 * ε := by
  borelize E M
  set B := max C √(n * C ^ 2)
  suffices h : ∃ R ⊆ O ∩ D, R.Finite ∧ ∀ (F : MetricBundle T V) (f : M → V),
      (∀ x ∈ O, F.IsSmoothAt f x ∧ ‖f x‖ ≤ B ∧ ‖F.gradient f x‖ ≤ B) → (∀ x ∈ R, ‖f x‖ ≤ ε) →
        ∀ x ∈ K, ‖f x‖ ≤ 2 * ε by
    obtain ⟨R, hR, hR', h⟩ := h
    refine ⟨R, hR, hR', fun F f hf hfC => h F f fun x hx => ⟨hf x hx, ?_⟩⟩
    have h1 {g : M → ℝ} (hg : ContinuousAt g x) (h : ∀ y ∈ O ∩ D, g y ≤ B) : g x ≤ B := by
      by_contra! hn
      obtain ⟨y, hy, hyB, hyO⟩ := hD.inter_nhds_nonempty
        ((hg.eventually_const_lt hn).and (hO.mem_nhds hx))
      exact (h y ⟨hyO, hy⟩).not_gt hyB
    refine ⟨h1 (hf x hx).continuousAt_norm fun y hy => (hfC y hy).1.trans (le_max_left _ _),
      h1 (hf x hx).gradient.continuousAt_norm fun y hy => le_trans ?_ (le_max_right _ _)⟩
    rw [PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_sqrt ((Finset.sum_le_card_nsmul _ _ (C ^ 2) fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) ((hfC y hy).2 i) 2).trans_eq ?_)
    simp
  have key (y : M) (hy : y ∈ K) : ∃ N ∈ 𝓝 y, ∃ v ∈ O ∩ D, ∀ (F : MetricBundle T V) (f : M → V),
      (∀ x ∈ O, F.IsSmoothAt f x ∧ ‖f x‖ ≤ B ∧ ‖F.gradient f x‖ ≤ B) → ‖f v‖ ≤ ε →
        ∀ x ∈ N, ‖f x‖ ≤ 2 * ε := by
    obtain ⟨P, hP, hPfin⟩ := T.volume.finiteAt_nhds y
    obtain ⟨Q, hQs, hQ, hyQ⟩ := mem_nhds_iff.1 (inter_mem hP (hO.mem_nhds (hKO hy)))
    set L : ℝ≥0∞ := ENNReal.ofReal (B ^ 2) + (T.volume.restrict Q) univ ^ (n + 2 : ℝ≥0∞).toReal⁻¹ *
      ENNReal.ofReal (2 * B * B)
    have hL : L ≠ ⊤ := by
      have h1 : (T.volume.restrict Q) univ ≠ ⊤ := by
        rw [Measure.restrict_apply_univ]
        exact ((measure_mono fun u hu => (hQs hu).1).trans_lt hPfin).ne
      exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) h1) ENNReal.ofReal_ne_top⟩
    obtain ⟨N, hN, h⟩ := (MetricBundle.trivial T ℝ).exists_nhds_enorm_read_sub_le y (p := n + 2)
      (by exact_mod_cast (by lia : 1 < n + 2)) (by exact_mod_cast (by lia : n < n + 2))
      (by norm_num) (hQ.mem_nhds hyQ) hL (ENNReal.ofReal_pos.2 (by positivity : 0 < ε ^ 2))
    obtain ⟨v, hvD, hvN, hvQ⟩ := hD.inter_nhds_nonempty (inter_mem hN (hQ.mem_nhds hyQ))
    refine ⟨N, hN, v, ⟨(hQs hvQ).2, hvD⟩, fun F f hf hfv x hx => ?_⟩
    have hB : 0 ≤ B := (norm_nonneg _).trans (hf y (hKO hy)).2.1
    have h1 (u : M) (hu : u ∈ N) : |‖f u‖ ^ 2 - ‖f y‖ ^ 2| ≤ ε ^ 2 := by
      have h2 := h (fun u => ‖f u‖ ^ 2) (fun u hu => ?_) ?_ u hu
      · rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
      · have h3 := hf u (hQs hu).2
        refine ⟨?_, le_trans ?_ le_self_add⟩
        · simpa only [innerₗ_apply_apply, real_inner_self_eq_norm_sq] using
            F.isParallelPairing_inner.isSmoothAt h3.1 h3.1
        · rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h3.2.1 2)
      · refine (eLpNorm_le_of_ae_bound ?_).trans le_add_self
        filter_upwards [ae_restrict_mem hQ.measurableSet] with u hu
        have h3 := hf u (hQs hu).2
        exact (norm_gradient_norm_sq_le h3.1.isDiffAt).trans (by gcongr <;> simp [h3])
    have h2 := abs_le.1 (h1 x hx)
    have h3 := abs_le.1 (h1 v hvN)
    have h4 := pow_le_pow_left₀ (norm_nonneg _) hfv 2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (by linarith)
  choose! N hN v hv h using key
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover N hN
  refine ⟨v '' t, image_subset_iff.2 fun y hy => hv y (htK y hy), t.finite_toSet.image v,
    fun F f hf hR x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
  exact h y (htK y hy) F f hf (hR _ (mem_image_of_mem v hy)) x hxy

end FurtherProofs.InstantonKnot
