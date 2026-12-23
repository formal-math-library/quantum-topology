/-
Webs at a vertex are not lines.
-/
import Canon.Lemmas.FurtherProofs.TightWeb.Tripod

/-!
# A tripod is not a line

Three arcs from one point, disjoint off that point, do not embed in a line.

## Main results

* `FurtherProofs.TightWeb.not_eventually_line`
* `FurtherProofs.TightWeb.IsConeChart.not_eventually_line`: no chart at a vertex of a web carries
  the web to a line.
-/

open Set Metric Topology

namespace FurtherProofs.TightWeb

/-- **A tripod is not a line.** -/
theorem not_eventually_line {Φ : OpenPartialHomeomorph Space Space} (h0 : 0 ∈ Φ.source) :
    ¬ ∀ᶠ x in 𝓝 0, x ∈ tripod → Φ x 1 = 0 ∧ Φ x 2 = 0 := fun h => by
  obtain ⟨ε, hε, h0⟩ := nhds_basis_closedBall.mem_iff.1
    (Filter.inter_mem (Φ.open_source.mem_nhds h0) h)
  -- the coordinate along the arcs
  set c : Fin 3 → ℝ → ℝ := fun k t => Φ (t • tip k) 0
  have h1 {k : Fin 3} {t : ℝ} (ht : t ∈ Icc 0 ε) : t • tip k ∈ closedBall (0 : Space) ε := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_tip, mul_one, Real.norm_of_nonneg ht.1]
    exact ht.2
  have hc (k) : ContinuousOn (c k) (uIcc 0 ε) := by
    rw [uIcc_of_le hε.le]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
      (Φ.continuousOn.comp (continuous_id.smul continuous_const).continuousOn
        fun t ht => (h0 (h1 ht)).1)
  have hi {k l : Fin 3} {s t : ℝ} (hs : s ∈ Icc 0 ε) (ht : t ∈ Icc 0 ε) (hst : c k s = c l t) :
      s • tip k = t • tip l := by
    have h2 {k : Fin 3} {t : ℝ} (ht : t ∈ Icc 0 ε) := (h0 (h1 (k := k) ht)).2
      (mem_tripod_iff_exists.2 ⟨k, t, ht.1, rfl⟩)
    refine Φ.injOn (h0 (h1 hs)).1 (h0 (h1 ht)).1 (PiLp.ext fun i => ?_)
    fin_cases i
    · exact hst
    · exact (h2 hs).1.trans (h2 ht).1.symm
    · exact (h2 hs).2.trans (h2 ht).2.symm
  -- no end of an arc is on another one
  have h2 {k l : Fin 3} (hkl : k ≠ l) : c k ε ∉ uIcc (c 0 0) (c l ε) := fun hk => by
    rw [show c 0 0 = c l 0 by simp [c]] at hk
    obtain ⟨t, ht, h3⟩ := intermediate_value_uIcc (hc l) hk
    rw [uIcc_of_le hε.le] at ht
    have h4 := hi ht (right_mem_Icc.2 hε.le) h3
    have h5 := congrArg norm h4
    rw [norm_smul, norm_smul, norm_tip, norm_tip, mul_one, mul_one, Real.norm_of_nonneg ht.1,
      Real.norm_of_nonneg hε.le] at h5
    rw [h5] at h4
    exact hkl (tip_injective (smul_right_injective _ hε.ne' h4)).symm
  have h01 := h2 (show (0 : Fin 3) ≠ 1 by decide)
  have h10 := h2 (show (1 : Fin 3) ≠ 0 by decide)
  have h02 := h2 (show (0 : Fin 3) ≠ 2 by decide)
  have h20 := h2 (show (2 : Fin 3) ≠ 0 by decide)
  have h12 := h2 (show (1 : Fin 3) ≠ 2 by decide)
  have h21 := h2 (show (2 : Fin 3) ≠ 1 by decide)
  simp only [mem_uIcc] at h01 h10 h02 h20 h12 h21
  grind

/-- No chart at a vertex of a web carries the web to a line. -/
theorem IsConeChart.not_eventually_line {N : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    {K V : Set N} {b : Space → N} (hb : IsConeChart K V b) {e : OpenPartialHomeomorph N Space}
    (he : b 0 ∈ e.source) : ¬ ∀ᶠ y in 𝓝 (b 0), y ∈ K → e y 1 = 0 ∧ e y 2 = 0 := fun h =>
  TightWeb.not_eventually_line
    (Φ := (hb.isOpenEmbedding.toOpenPartialHomeomorph b).trans e) ⟨trivial, he⟩
    ((hb.isOpenEmbedding.continuous.continuousAt.eventually h).mono fun _ hx hxt =>
      hx (hb.preimage_web.superset hxt))

end FurtherProofs.TightWeb
