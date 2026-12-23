/-
The orbits of the flow follow the geodesic rays to their ends.
-/
import Canon.Lemmas.FurtherNotions.FlowSpace.Existence

/-!
# Orbits and rays

The elements near the line from `a` to `b` that lie on the side of `b` are within bounded distance
of every geodesic ray that tends to `b`.

## Main results

* `FurtherNotions.FlowSpace.IsWeights.exists_near_ray_front`
* `FurtherNotions.FlowSpace.IsWeights.exists_near_ray_back`
-/

open Set Filter Topology
open Metric.FourPoint

namespace FurtherNotions.FlowSpace.IsWeights

variable {G Z : Type*} [Group G] [PseudoMetricSpace G] [MetricSpace Z] [MulAction G Z]
  {ι κ : G → Z} {ψ χ : ℝ → ℝ} {δ R₁ R₂ : ℝ} (h𝓌 : IsWeights ι κ ψ χ δ R₁ R₂) {r : ℕ → G}
  (hr : ∀ i j, dist (r i) (r j) = |(i : ℝ) - j|)

include h𝓌 hr

theorem exists_dist_ray_le {g : G} {n : ℕ} {N : ℝ} (h : product g 1 (r n) ≤ N) :
    ∃ i, dist g (r i) ≤ N + dist 1 (r 0) + 1 + δ := by
  obtain ⟨i, -, hi⟩ := exists_dist_le_product_add h𝓌.metric.fourPoint
    (fun i (_ : i ≤ n) j _ => hr i j) g
  refine ⟨i, hi.trans ?_⟩
  simp only [product] at *
  linarith [dist_triangle g 1 (r 0), dist_triangle 1 (r 0) (r n)]

variable [ContinuousConstSMul G Z]

theorem exists_near_ray_front {q : Z × Z} (hq : q ∈ lines ι κ)
    (hrq : Tendsto (ι ∘ r) atTop (𝓝 q.2)) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ D, ∀ g, ε ≤ dist (g⁻¹ • q.1) (g⁻¹ • q.2) → -T ≤ oddShift ι ψ χ 1 g q →
      ∃ n, dist g (r n) ≤ D := by
  have hε' := lt_min hε (dist_pos.2 hq.2.2)
  have hq' := lines_subset_endPairs hq
  obtain ⟨T', N, hN⟩ := h𝓌.exists_product_front_le hε'
  obtain ⟨β, hβ⟩ := h𝓌.exists_dist_le_abs_shift hε'
  obtain ⟨C, hC⟩ := h𝓌.exists_abs_oddShift_sub_le hε'
  have h1 : min ε (dist q.1 q.2) ≤ dist ((1 : G)⁻¹ • q.1) ((1 : G)⁻¹ • q.2) := by
    rw [inv_one, one_smul, one_smul]
    exact min_le_right _ _
  have hrq := (h𝓌.twin.tendsto_left_iff hq.2.1).1 hrq
  refine ⟨max (N + dist 1 (r 0) + 1 + δ) (max (T + C) T' + β + dist 1 (r 0)), fun g hg hT => ?_⟩
  have hg := (min_le_left ε (dist q.1 q.2)).trans hg
  have hC := abs_le.1 (hC 1 g q hq h1 hg)
  rcases le_or_gt T' (shift ι ψ χ 1 g q) with h | h
  · obtain ⟨n, hn⟩ := ((tendsto_comap_iff.2 hrq).eventually
      (eventually_snd (P := fun y => product g 1 y ≤ N) hq' (hN g q hq' h1 hg h))).exists
    obtain ⟨i, hi⟩ := h𝓌.exists_dist_ray_le hr hn
    exact ⟨i, hi.trans (le_max_left _ _)⟩
  · refine ⟨0, le_max_of_le_right ?_⟩
    have h2 : |shift ι ψ χ 1 g q| ≤ max (T + C) T' := abs_le.2
      ⟨by linarith [le_max_left (T + C) T'], by linarith [le_max_right (T + C) T']⟩
    linarith [hβ 1 g q hq' h1 hg, dist_triangle g 1 (r 0), dist_comm g 1]

theorem exists_near_ray_back {q : Z × Z} (hq : q ∈ lines ι κ)
    (hrq : Tendsto (ι ∘ r) atTop (𝓝 q.1)) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ D, ∀ g, ε ≤ dist (g⁻¹ • q.1) (g⁻¹ • q.2) → oddShift ι ψ χ 1 g q ≤ T →
      ∃ n, dist g (r n) ≤ D := by
  have hε' := lt_min hε (dist_pos.2 hq.2.2)
  have hq' := lines_subset_endPairs hq
  obtain ⟨T', N, hN⟩ := h𝓌.exists_product_back_le hε'
  obtain ⟨β, hβ⟩ := h𝓌.exists_dist_le_abs_shift hε'
  obtain ⟨C, hC⟩ := h𝓌.exists_abs_oddShift_sub_le hε'
  have h1 : min ε (dist q.1 q.2) ≤ dist ((1 : G)⁻¹ • q.1) ((1 : G)⁻¹ • q.2) := by
    rw [inv_one, one_smul, one_smul]
    exact min_le_right _ _
  refine ⟨max (N + dist 1 (r 0) + 1 + δ) (max (T + C) T' + β + dist 1 (r 0)), fun g hg hT => ?_⟩
  have hg := (min_le_left ε (dist q.1 q.2)).trans hg
  have hC := abs_le.1 (hC 1 g q hq h1 hg)
  rcases le_or_gt (shift ι ψ χ 1 g q) (-T') with h | h
  · obtain ⟨n, hn⟩ := ((tendsto_comap_iff.2 hrq).eventually
      (eventually_fst (P := fun x => product g 1 x ≤ N) hq' (hN g q hq' h1 hg h))).exists
    obtain ⟨i, hi⟩ := h𝓌.exists_dist_ray_le hr hn
    exact ⟨i, hi.trans (le_max_left _ _)⟩
  · refine ⟨0, le_max_of_le_right ?_⟩
    have h2 : |shift ι ψ χ 1 g q| ≤ max (T + C) T' := abs_le.2
      ⟨by linarith [le_max_right (T + C) T'], by linarith [le_max_left (T + C) T']⟩
    linarith [hβ 1 g q hq' h1 hg, dist_triangle g 1 (r 0), dist_comm g 1]

end FurtherNotions.FlowSpace.IsWeights
