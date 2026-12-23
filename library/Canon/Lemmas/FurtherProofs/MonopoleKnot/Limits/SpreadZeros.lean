/-
Limits of functions that vanish somewhere.
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Zeros of limits spread

Let nonnegative functions on a compact set have bounded integrals, and near each inner point let
each subsequence have a further one that converges uniformly, to a function that vanishes near the
point if it vanishes on some open set there.  If the integrals over one open set tend to zero, they
do so over all compact sets of inner points.

## Main result

* `FurtherProofs.MonopoleKnot.tendsto_setIntegral_of_local`
-/

open Filter MeasureTheory Set TopologicalSpace Topology

namespace FurtherProofs.MonopoleKnot

/-- **Zeros of limits spread.** -/
theorem tendsto_setIntegral_of_local {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] {K : Set M} (hK : IsCompact K)
    (hKc : IsPreconnected (interior K)) {u : ℕ → M → ℝ} (hu : ∀ n, Continuous (u n))
    (h0 : ∀ n x, 0 ≤ u n x) {C : ℝ} (hC : ∀ n, ∫ x in K, u n x ∂μ ≤ C)
    (hlim : ∀ x ∈ interior K, ∀ φ : ℕ → ℕ, StrictMono φ → ∃ (s : Set M) (ψ : ℕ → ℕ) (f : M → ℝ),
      IsOpen s ∧ x ∈ s ∧ StrictMono ψ ∧ TendstoUniformlyOn (fun n => u (φ (ψ n))) f atTop s ∧
        ∀ U ⊆ s, IsOpen U → U.Nonempty → EqOn f 0 U → EqOn f 0 s)
    {U : Set M} (hU : IsOpen U) (hUK : U ⊆ K) (hU0 : U.Nonempty)
    (hUu : Tendsto (fun n => ∫ x in U, u n x ∂μ) atTop (𝓝 0)) {W : Set M} (hW : IsCompact W)
    (hWK : W ⊆ interior K) : Tendsto (fun n => ∫ x in W, u n x ∂μ) atTop (𝓝 0) := by
  have hi (n : ℕ) : IntegrableOn (u n) K μ := (hu n).continuousOn.integrableOn_compact hK
  have hmono (n : ℕ) {S T : Set M} (hST : S ⊆ T) (hTK : T ⊆ K) :
      ∫ x in S, u n x ∂μ ≤ ∫ x in T, u n x ∂μ :=
    setIntegral_mono_set ((hi n).mono_set hTK) (ae_of_all _ (h0 n)) (LE.le.eventuallyLE hST)
  have hpos (n : ℕ) (S : Set M) : 0 ≤ ∫ x in S, u n x ∂μ := integral_nonneg (h0 n)
  by_contra h
  -- a subsequence stays large, and its integrals over small sets converge
  obtain ⟨ε, hε, φ₀, hφ₀, h₀⟩ : ∃ ε > 0, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ n, ε ≤ ∫ x in W, u (φ n) x ∂μ := by
    rw [Metric.tendsto_nhds] at h
    push Not at h
    obtain ⟨ε, hε, h⟩ := h
    obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop h
    exact ⟨ε, hε, φ, hφ, fun n => by simpa [abs_of_nonneg (hpos _ W)] using h n⟩
  obtain ⟨L, -, φ₁, hφ₁, h₁⟩ := (isCompact_univ_pi fun _ : countableBasis M =>
    isCompact_Icc (a := 0) (b := C)).tendsto_subseq
      (x := fun n B => ∫ x in B.1 ∩ K, u (φ₀ n) x ∂μ) fun n B _ =>
        ⟨hpos _ _, (hmono _ inter_subset_right Subset.rfl).trans (hC _)⟩
  set φ := φ₀ ∘ φ₁
  have hφ : StrictMono φ := hφ₀.comp hφ₁
  replace h₁ (B : countableBasis M) : Tendsto (fun n => ∫ x in B.1 ∩ K, u (φ n) x ∂μ) atTop
    (𝓝 (L B)) := tendsto_pi_nhds.1 h₁ B
  -- integrals of the limits
  have h₂ {s T : Set M} {ψ : ℕ → ℕ} {f : M → ℝ}
      (hf : TendstoUniformlyOn (fun n => u (φ (ψ n))) f atTop s) (hTs : T ⊆ s) (hTK : T ⊆ K)
      (hT : MeasurableSet T) : IntegrableOn f T μ ∧
        Tendsto (fun n => ∫ x in T, u (φ (ψ n)) x ∂μ) atTop (𝓝 (∫ x in T, f x ∂μ)) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hf 1 one_pos)
    have hb : IntegrableOn (fun x => u (φ (ψ N)) x + 2) T μ := ((hi _).mono_set hTK).add
      (integrableOn_const ((measure_mono hTK).trans_lt hK.measure_lt_top).ne)
    have hm (n : ℕ) : AEStronglyMeasurable (u (φ (ψ n))) (μ.restrict T) :=
      (hu _).aestronglyMeasurable
    have ht : ∀ᵐ x ∂μ.restrict T, Tendsto (fun n => u (φ (ψ n)) x) atTop (𝓝 (f x)) :=
      ae_restrict_of_forall_mem hT fun x hx => hf.tendsto_at (hTs hx)
    refine ⟨hb.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm ht)
      (ae_restrict_of_forall_mem hT fun x hx => ?_),
        tendsto_integral_filter_of_dominated_convergence _ (.of_forall hm) (eventually_atTop.2
          ⟨N, fun n hn => ae_restrict_of_forall_mem hT fun x hx => ?_⟩) hb ht⟩
    · have h3 := abs_lt.1 (hN N le_rfl x (hTs hx))
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [h0 (φ (ψ N)) x]
    · have h3 := abs_lt.1 (hN N le_rfl x (hTs hx))
      have h4 := abs_lt.1 (hN n hn x (hTs hx))
      rw [Real.norm_of_nonneg (h0 _ _)]
      linarith
  -- where they tend to zero
  set V : Set M := {x | ∃ B : countableBasis M, x ∈ B.1 ∧ B.1 ⊆ interior K ∧ L B = 0}
  have hVo : IsOpen V := isOpen_iff_forall_mem_open.2 fun x ⟨B, hx, hB⟩ =>
    ⟨B, fun y hy => ⟨B, hy, hB⟩, isOpen_of_mem_countableBasis B.2, hx⟩
  have hVK : interior K ⊆ V := by
    refine hKc.subset_of_closure_inter_subset hVo ?_ fun x ⟨hx, hxK⟩ => ?_
    · obtain ⟨x, hx⟩ := hU0
      obtain ⟨B, hB, hxB, hBU⟩ := (isBasis_countableBasis M).exists_subset_of_mem_open hx hU
      have hUK' := interior_maximal hUK hU
      refine ⟨x, hUK' hx, ⟨B, hB⟩, hxB, hBU.trans hUK', tendsto_nhds_unique (h₁ ⟨B, hB⟩) ?_⟩
      exact squeeze_zero (fun n => hpos _ _) (fun n => hmono _ (inter_subset_left.trans hBU) hUK)
        (hUu.comp hφ.tendsto_atTop)
    · obtain ⟨s, ψ, f, hs, hxs, hψ, hf, huc⟩ := hlim x hxK φ hφ
      obtain ⟨y, hys, B, hyB, hBK, hB⟩ := mem_closure_iff.1 hx s hs hxs
      have hso : IsOpen (s ∩ B.1) := hs.inter (isOpen_of_mem_countableBasis B.2)
      have hsK : s ∩ B.1 ⊆ K := inter_subset_right.trans (hBK.trans interior_subset)
      have h3 := h₂ hf inter_subset_left hsK hso.measurableSet
      have h4 : ∫ x in s ∩ B.1, f x ∂μ = 0 := tendsto_nhds_unique h3.2 (squeeze_zero
        (fun n => hpos _ _) (fun n => hmono _ (subset_inter inter_subset_right hsK)
          inter_subset_right) (hB ▸ (h₁ B).comp hψ.tendsto_atTop))
      have h5 : 0 ≤ᵐ[μ.restrict (s ∩ B.1)] f := ae_restrict_of_forall_mem hso.measurableSet
        fun x hx => ge_of_tendsto' (hf.tendsto_at hx.1) fun n => h0 _ _
      have h6 := huc _ inter_subset_left hso ⟨y, hys, hyB⟩ (Measure.eqOn_open_of_ae_eq
        ((setIntegral_eq_zero_iff_of_nonneg_ae h5 h3.1).1 h4) hso ((hf.continuousOn
          (.of_forall fun n => (hu _).continuousOn)).mono inter_subset_left) continuousOn_const)
      obtain ⟨A, hA, hxA, hAs⟩ := (isBasis_countableBasis M).exists_subset_of_mem_open
        (mem_inter hxs hxK) (hs.inter isOpen_interior)
      refine ⟨⟨A, hA⟩, hxA, hAs.trans inter_subset_right,
        tendsto_nhds_unique ((h₁ ⟨A, hA⟩).comp hψ.tendsto_atTop) ?_⟩
      have hAs' : A ∩ K ⊆ s := inter_subset_left.trans (hAs.trans inter_subset_left)
      have h7 := (h₂ hf hAs' inter_subset_right
        ((isOpen_of_mem_countableBasis hA).measurableSet.inter hK.measurableSet)).2
      rwa [setIntegral_eq_zero_of_forall_eq_zero fun x hx => h6 (hAs' hx)] at h7
  obtain ⟨T, -, hWT, hTK, hT⟩ : ∃ T, MeasurableSet T ∧ W ⊆ T ∧ T ⊆ K ∧
      Tendsto (fun n => ∫ x in T, u (φ n) x ∂μ) atTop (𝓝 0) := by
    refine hW.induction_on (p := fun S => ∃ T, MeasurableSet T ∧ S ⊆ T ∧ T ⊆ K ∧
      Tendsto (fun n => ∫ x in T, u (φ n) x ∂μ) atTop (𝓝 0))
      ⟨∅, .empty, Subset.rfl, empty_subset K, by simp⟩
      (fun S S' hS ⟨T, hT, hST, h⟩ => ⟨T, hT, hS.trans hST, h⟩) ?_ fun x hx => ?_
    · rintro S S' ⟨T, hT, hST, hTK, h⟩ ⟨T', hT', hST', hTK', h'⟩
      refine ⟨T ∪ T', hT.union hT', union_subset_union hST hST', union_subset hTK hTK',
        squeeze_zero (fun n => hpos _ _) (fun n => ?_) (by simpa using h.add h')⟩
      rw [← union_sdiff_self, setIntegral_union disjoint_sdiff_self_right (hT'.diff hT)
        ((hi _).mono_set hTK) ((hi _).mono_set (sdiff_subset.trans hTK'))]
      exact add_le_add_right (hmono _ sdiff_subset hTK') _
    · obtain ⟨B, hxB, hBK, hB⟩ := hVK (hWK hx)
      have hBo := isOpen_of_mem_countableBasis B.2
      exact ⟨B.1, mem_nhdsWithin_of_mem_nhds (hBo.mem_nhds hxB), B.1 ∩ K,
        hBo.measurableSet.inter hK.measurableSet, subset_inter Subset.rfl
          (hBK.trans interior_subset), inter_subset_right, hB ▸ h₁ B⟩
  exact hε.not_ge (ge_of_tendsto' hT fun n => (h₀ (φ₁ n)).trans (hmono _ hWT hTK))

end FurtherProofs.MonopoleKnot
