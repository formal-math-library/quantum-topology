/-
Thin tubes that avoid a closed set.
-/
import Canon.Lemmas.Knot.TubeScale

/-!
# Thin tubes

Every point and every closed set off a link lies off thin tubes of the link.

## Main results

* `Knot.Tube.exists_notMem_closedTube_scale`: tubes that avoid a point.
* `Knot.Tube.exists_disjoint_closedTube_scale`: tubes that avoid a closed set.
-/

open Set Filter Topology
open scoped Manifold

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- **A point off the link lies off thin tubes.** -/
theorem exists_notMem_closedTube_scale (T : Tube L) {x : M} (hx : x ∉ ⋃ i, range (L i)) :
    ∃ (r : ℝ) (hr : 0 < r), r ≤ 1 ∧ x ∉ (T.scale r hr.ne').closedTube := by
  by_cases h : ∃ i t z, T i (t, z) = x
  · obtain ⟨i, t, z, rfl⟩ := h
    have hz : 0 < ‖z‖ := norm_pos_iff.2 fun hz => hx (mem_iUnion.2 ⟨i, t, by rw [hz, T.core]⟩)
    refine ⟨min 1 (‖z‖ / 2), by positivity, min_le_left _ _, fun hm => ?_⟩
    obtain ⟨i', ⟨t', z'⟩, ⟨-, hz'⟩, he⟩ := mem_iUnion.1 hm
    have h1 := congrArg norm (T.injective he).2.1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
    have h2 := mul_le_of_le_one_right (show 0 ≤ min 1 (‖z‖ / 2) by positivity)
      (mem_closedBall_zero_iff.1 hz')
    linarith [min_le_right 1 (‖z‖ / 2)]
  · refine ⟨1, one_pos, le_rfl, fun hm => h ?_⟩
    obtain ⟨i, ⟨t, z⟩, -, he⟩ := mem_iUnion.1 hm
    exact ⟨i, t, _, he⟩

/-- **A closed set off the link lies off thin tubes.** -/
theorem exists_disjoint_closedTube_scale (T : Tube L) {A : Set M} (hA : IsClosed A)
    (h : Disjoint A (⋃ i, range (L i))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (r : ℝ) (hr : 0 < r), r ≤ ρ → Disjoint A (T.scale r hr.ne').closedTube := by
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i, ∀ t ∈ Icc 0 (2 * Real.pi), T i (t, z) ∉ A :=
    eventually_all.2 fun i => isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      (hA.isOpen_compl.preimage ((T.contMDiff i).continuous.comp continuous_swap)).mem_nhds
        fun h1 => disjoint_left.1 h h1 (mem_iUnion.2 ⟨i, t, (T.core i t).symm⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε / 2, half_pos hε, fun r hr hrε => disjoint_right.2 fun x hx => ?_⟩
  obtain ⟨i, ⟨t, z⟩, ⟨-, hz⟩, rfl⟩ := mem_iUnion.1 hx
  have hP : Function.Periodic (fun s => T i (s, (r : ℂ) * z)) (2 * Real.pi) :=
    fun s => T.periodic i s _
  obtain ⟨s, hs, hts⟩ := hP.exists_mem_Ico₀ Real.two_pi_pos t
  rw [scale_apply]
  refine hts ▸ hball ?_ i s (Ico_subset_Icc_self hs)
  rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have h1 := mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hz)
  linarith

end Knot.Tube
