/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Images of convex sets near a point

Let `J` be a map of class `C¹` of a convex set `K` with interior points, with an invertible
derivative `A` at the point `z₀` of `K`.  From the points of `J '' K` near `J z₀` one gets into
the interior of `J '' K` by short steps in the directions near `A (k - z₀)`, for an interior point
`k` of `K`.

## Main results

* `FurtherProofs.ClosedPositivity.exists_approximatesLinearOn`: the map is close to its
  derivative on pairs of points.
* `FurtherProofs.ClosedPositivity.eventually_add_smul_mem_interior_image`: the steps.
* `FurtherProofs.ClosedPositivity.exists_neg_sq_le`: up to a term of second order the image of `K`
  lies in a half-space, if `z₀` is a boundary point and `J` of class `C²`.
-/

open Set Metric Filter Topology
open scoped ContDiff NNReal

namespace FurtherProofs.ClosedPositivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} {J : E → F} {z₀ : E}

/-- On a convex set a map of class `C¹` is close to its derivative at a point, on pairs of points
near this point. -/
theorem exists_approximatesLinearOn (hK : Convex ℝ K) {A : E →L[ℝ] F} (hz₀ : z₀ ∈ K)
    (hJ : ContDiffWithinAt ℝ 1 J K z₀) (hA : fderivWithin ℝ J K z₀ = A)
    (hu : UniqueDiffWithinAt ℝ K z₀) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ W ∈ 𝓝[K] z₀, ApproximatesLinearOn J A W ε := by
  obtain ⟨u, hu', -, -, f', hf', hc⟩ := (contDiffWithinAt_succ_iff_hasFDerivWithinAt'
    (n := 0) (by simp)).1 (by simpa using hJ)
  rw [insert_eq_of_mem hz₀] at hu'
  have hf'A : f' z₀ = A := by
    rw [← hA]
    exact ((hf' z₀ (mem_of_mem_nhdsWithin hz₀ hu')).fderivWithin hu).symm
  obtain ⟨W, hW, hlip⟩ := hK.exists_nhdsWithin_lipschitzOnWith_of_hasFDerivWithinAt_of_nnnorm_lt
    (f := fun z => J z - A z) (f' := fun z => f' z - A)
    (by filter_upwards [hu'] with z hz using (hf' z hz).sub A.hasFDerivWithinAt)
    (hc.continuousWithinAt.sub continuousWithinAt_const) ε (by simpa [hf'A] using hε)
  refine ⟨W, hW, fun x hx y hy => ?_⟩
  have h := hlip.dist_le_mul x hx y hy
  rw [dist_eq_norm, dist_eq_norm] at h
  rwa [show J x - J y - A (x - y) = J x - A x - (J y - A y) by rw [map_sub]; abel]

/-- On a convex set a map of class `C²` differs from its derivative at a point by a term of second
order. -/
theorem exists_norm_sub_le_sq (hK : Convex ℝ K) {A : E →L[ℝ] F} (hz₀ : z₀ ∈ K)
    (hJ : ContDiffWithinAt ℝ 2 J K z₀) (hA : fderivWithin ℝ J K z₀ = A)
    (hu : UniqueDiffWithinAt ℝ K z₀) :
    ∃ C : ℝ≥0, ∀ᶠ z in 𝓝[K] z₀, ‖J z - J z₀ - A (z - z₀)‖ ≤ C * ‖z - z₀‖ ^ 2 := by
  obtain ⟨u, hu', -, -, f', hf', hc⟩ := (contDiffWithinAt_succ_iff_hasFDerivWithinAt'
    (n := 1) (by simp)).1 (by simpa [one_add_one_eq_two] using hJ)
  rw [insert_eq_of_mem hz₀] at hu'
  have hf'A : f' z₀ = A := by
    rw [← hA]
    exact ((hf' z₀ (mem_of_mem_nhdsWithin hz₀ hu')).fderivWithin hu).symm
  obtain ⟨C, W, hW, hlip⟩ := hc.exists_lipschitzOnWith hK
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem hu' hW)
  refine ⟨C, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds z₀ hr)] with z hz hzr
  have hsub : K ∩ closedBall z₀ (dist z z₀) ⊆ u ∩ W := fun y hy =>
    hrW ⟨(mem_closedBall.1 hy.2).trans_lt hzr, hy.1⟩
  have h := (hK.inter (convex_closedBall z₀ (dist z z₀)))
    |>.norm_image_sub_le_of_norm_hasFDerivWithin_le' (φ := A) (C := C * dist z z₀)
      (fun y hy => (hf' y (hsub hy).1).mono inter_subset_left) (fun y hy => ?_)
      ⟨hz₀, mem_closedBall_self dist_nonneg⟩ ⟨hz, mem_closedBall.2 le_rfl⟩
  · rwa [dist_eq_norm, mul_assoc, ← sq] at h
  · have h := hlip.dist_le_mul y (hsub hy).2 z₀ (mem_of_mem_nhdsWithin hz₀ hW)
    rw [dist_eq_norm, hf'A] at h
    exact h.trans (by gcongr; exact hy.2)

/-- A map of class `C²` of a convex set carries a supporting half-space to a half-space up to a term
of second order. -/
theorem exists_neg_sq_le (hK : Convex ℝ K) {A : E ≃L[ℝ] F} (hz₀ : z₀ ∈ K)
    (hJ : ContDiffWithinAt ℝ 2 J K z₀) (hA : fderivWithin ℝ J K z₀ = A)
    (hu : UniqueDiffWithinAt ℝ K z₀) {ℓ : E →L[ℝ] ℝ} (hℓ : ∀ z ∈ K, ℓ z₀ ≤ ℓ z) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ z in 𝓝[K] z₀, -(C * ‖J z - J z₀‖ ^ 2) ≤ ℓ (A.symm (J z - J z₀)) := by
  obtain ⟨C, hC⟩ := exists_norm_sub_le_sq hK hz₀ hJ hA hu
  set a := ‖(A.symm : F →L[ℝ] E)‖
  refine ⟨‖ℓ‖ * (a * (C * (2 * a) ^ 2)), by positivity, ?_⟩
  have h1 : ∀ᶠ z in 𝓝[K] z₀, a * (C * ‖z - z₀‖) ≤ 1 / 2 := by
    refine nhdsWithin_le_nhds ?_
    have h : Tendsto (fun z => a * (C * ‖z - z₀‖)) (𝓝 z₀) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact h.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [hC, h1, self_mem_nhdsWithin] with z hz hz1 hzK
  set w := J z - J z₀
  have h2 : A.symm w = (z - z₀) + A.symm (w - A (z - z₀)) := by simp
  have h3 : ‖A.symm (w - A (z - z₀))‖ ≤ a * (C * ‖z - z₀‖ ^ 2) :=
    ((A.symm : F →L[ℝ] E).le_opNorm _).trans (by gcongr; exact hz)
  have h4 : ‖z - z₀‖ ≤ 2 * a * ‖w‖ := by
    have h5 : ‖A.symm w‖ ≤ a * ‖w‖ := (A.symm : F →L[ℝ] E).le_opNorm _
    have h6 : ‖z - z₀‖ ≤ ‖A.symm w‖ + ‖A.symm (w - A (z - z₀))‖ :=
      (congrArg norm (eq_sub_of_add_eq h2.symm)).trans_le (norm_sub_le _ _)
    have h7 : a * (C * ‖z - z₀‖ ^ 2) ≤ 1 / 2 * ‖z - z₀‖ := by
      calc a * (C * ‖z - z₀‖ ^ 2) = a * (C * ‖z - z₀‖) * ‖z - z₀‖ := by ring
        _ ≤ _ := by gcongr
    linarith
  have h8 : ‖ℓ (A.symm (w - A (z - z₀)))‖ ≤ ‖ℓ‖ * (a * (C * (2 * a) ^ 2)) * ‖w‖ ^ 2 :=
    calc ‖ℓ (A.symm (w - A (z - z₀)))‖ ≤ ‖ℓ‖ * (a * (C * ‖z - z₀‖ ^ 2)) :=
          (ℓ.le_opNorm _).trans (by gcongr)
      _ ≤ ‖ℓ‖ * (a * (C * (2 * a * ‖w‖) ^ 2)) := by gcongr
      _ = _ := by ring
  rw [h2, map_add, map_sub]
  linarith [hℓ z hzK, neg_abs_le (ℓ (A.symm (w - A (z - z₀)))),
    Real.norm_eq_abs (ℓ (A.symm (w - A (z - z₀))))]

/-- **Steps into the interior.**  From the points of the image of a convex set near the image of a
point one gets into the interior of the image by short steps in the directions near that of an
interior point. -/
theorem eventually_add_smul_mem_interior_image [CompleteSpace E] [Nontrivial E] (hK : Convex ℝ K)
    {A : E ≃L[ℝ] F} (hz₀ : z₀ ∈ K) (hJ : ContDiffWithinAt ℝ 1 J K z₀)
    (hA : fderivWithin ℝ J K z₀ = A) (hu : UniqueDiffWithinAt ℝ K z₀) {k : E}
    (hk : k ∈ interior K) {U : Set E} (hU : U ∈ 𝓝[K] z₀) :
    ∀ᶠ q : E × F × ℝ in 𝓝[K] z₀ ×ˢ (𝓝 (A (k - z₀)) ×ˢ 𝓝[>] 0),
      J q.1 + q.2.2 • q.2.1 ∈ interior (J '' U) := by
  obtain ⟨ρ, hρ, hρK⟩ : ∃ ρ > 0, ball k (2 * ρ) ⊆ K := by
    obtain ⟨ρ, hρ, h⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hk)
    exact ⟨ρ / 2, by positivity, by rwa [mul_div_cancel₀ _ two_ne_zero]⟩
  set w := k - z₀
  set B := A.toNonlinearRightInverse
  have hB : 0 < B.nnnorm := A.nnnorm_symm_pos
  obtain ⟨ε, hε, hεB, hε1⟩ : ∃ ε : ℝ≥0, 0 < ε ∧ ε < B.nnnorm⁻¹ ∧
      ε * (‖w‖ + 1) ≤ ((B.nnnorm : ℝ)⁻¹ - ε) * (ρ / 2) := by
    have h : Tendsto (fun ε : ℝ≥0 => ((B.nnnorm : ℝ)⁻¹ - ε) * (ρ / 2) - ε * (‖w‖ + 1)) (𝓝[>] 0)
        (𝓝 (((B.nnnorm : ℝ)⁻¹ - (0 : ℝ≥0)) * (ρ / 2) - (0 : ℝ≥0) * (‖w‖ + 1))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    obtain ⟨ε, ⟨h1, h2⟩, h3⟩ := ((h.eventually (lt_mem_nhds (a := 0) (by simp; positivity))).and
      (nhdsWithin_le_nhds (gt_mem_nhds (inv_pos.2 hB)))).and self_mem_nhdsWithin |>.exists
    exact ⟨ε, h3, h2, by linarith⟩
  obtain ⟨W, hW, happ⟩ := exists_approximatesLinearOn hK hz₀ hJ hA hu hε
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem hU hW)
  have h1 : ∀ᶠ z in 𝓝[K] z₀, z ∈ K ∧ dist z z₀ < ρ ∧ dist z z₀ < r / 2 :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds ((eventually_mem_set.2
      (ball_mem_nhds z₀ hρ)).and (ball_mem_nhds z₀ (half_pos hr))))
  have h2 : ∀ᶠ v in 𝓝 (A w), dist v (A w) < ε := ball_mem_nhds _ hε
  have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 ∧ t * (‖w‖ + ρ) < r / 2 := by
    refine eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds ((gt_mem_nhds one_pos).and ?_))
    exact (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually (gt_mem_nhds (half_pos hr))
  filter_upwards [h1.prod_mk (h2.prod_mk h3)] with q hq
  obtain ⟨⟨hzK, hzρ, hzr⟩, hv, ht, ht1, htr⟩ := hq
  obtain ⟨z, v, t⟩ := q
  simp only at hzK hzρ hzr hv ht ht1 htr ⊢
  set c := z + t • w
  have hsub : ball c (t * ρ) ⊆ U ∩ W := by
    intro y hy
    refine hrW ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm] at hy ⊢
      have h : y - z₀ = (y - c) + (z - z₀) + t • w := by simp only [c]; abel
      rw [dist_eq_norm] at hzr
      calc ‖y - z₀‖ ≤ ‖y - c‖ + ‖z - z₀‖ + ‖t • w‖ := h ▸ norm_add₃_le
        _ < t * ρ + r / 2 + t * ‖w‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht.le]
          gcongr
        _ ≤ r := by linarith
    · have hk' : k + (z - z₀) + t⁻¹ • (y - c) ∈ K := by
        refine hρK ?_
        rw [mem_ball, dist_eq_norm] at hy ⊢
        rw [dist_eq_norm] at hzρ
        have h : ‖t⁻¹ • (y - c)‖ < ρ := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_lt_iff₀ ht]
          exact hy
        calc ‖k + (z - z₀) + t⁻¹ • (y - c) - k‖ = ‖(z - z₀) + t⁻¹ • (y - c)‖ := by
              congr 1; abel
          _ ≤ ‖z - z₀‖ + ‖t⁻¹ • (y - c)‖ := norm_add_le _ _
          _ < 2 * ρ := by linarith
      have h := hK hzK hk' (sub_nonneg.2 ht1.le) ht.le (by ring)
      convert h using 1
      rw [smul_add, smul_inv_smul₀ ht.ne']
      simp only [c, w]
      module
  have hcb : closedBall c (t * (ρ / 2)) ⊆ ball c (t * ρ) := closedBall_subset_ball (by nlinarith)
  have hcW : closedBall c (t * (ρ / 2)) ⊆ W := fun y hy => (hsub (hcb hy)).2
  have hO : J '' ball c (t * ρ) ⊆ interior (J '' U) :=
    interior_maximal (image_mono fun y hy => (hsub hy).1)
      ((happ.mono_set fun y hy => (hsub hy).2).open_image B isOpen_ball (Or.inr hεB))
  refine hO (image_mono hcb ?_)
  refine happ.surjOn_closedBall_of_nonlinearRightInverse B (b := c) (by positivity) hcW ?_
  have hz : z ∈ W := (hrW ⟨hzr.trans (half_lt_self hr), hzK⟩).2
  have hc : c ∈ W := hcW (mem_closedBall_self (by positivity))
  have h4 := happ c hc z hz
  have h5 : c - z = t • w := by simp [c]
  rw [h5, norm_smul, Real.norm_of_nonneg ht.le] at h4
  rw [mem_closedBall, dist_eq_norm]
  rw [dist_eq_norm] at hv
  have h6 : J z + t • v - J c = t • (v - A w) - (J c - J z - A (t • w)) := by
    rw [map_smul]
    module
  calc ‖J z + t • v - J c‖ ≤ ‖t • (v - A w)‖ + ‖J c - J z - A (t • w)‖ := h6 ▸ norm_sub_le _ _
    _ ≤ t * ε + ε * (t * ‖w‖) := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      gcongr
      exact h4
    _ = t * (ε * (‖w‖ + 1)) := by ring
    _ ≤ t * (((B.nnnorm : ℝ)⁻¹ - ε) * (ρ / 2)) := by gcongr
    _ = ((B.nnnorm : ℝ)⁻¹ - ε) * (t * (ρ / 2)) := by ring

end FurtherProofs.ClosedPositivity
