/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.InvariantSubspaces

/-!
# Contractions that converge strongly to the identity

On a compact operator such contractions converge in norm.

## Main results

* `KTheory.eventually_norm_compress_lt`: the compressions of a compact operator converge to it.
-/

open Filter Topology

namespace KTheory

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {F : Filter ι}
  {P : ι → E →L[ℂ] E}

/-- Contractions that converge strongly to the identity on a set with dense span do so on the
whole space. -/
theorem tendsto_apply_of_dense_span (hP : ∀ i, ‖P i‖ ≤ 1) {s : Set E}
    (hs : (Submodule.span ℂ s).topologicalClosure = ⊤)
    (h : ∀ x ∈ s, Tendsto (fun i => P i x) F (𝓝 x)) (x : E) :
    Tendsto (fun i => P i x) F (𝓝 x) := by
  have hspan : ∀ y ∈ Submodule.span ℂ s, Tendsto (fun i => P i y) F (𝓝 y) := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy => exact h y hy
    | zero => simpa using tendsto_const_nhds
    | add y z _ _ hy hz => simpa using hy.add hz
    | smul c y _ hy => simpa using hy.const_smul c
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1
    ((Submodule.dense_iff_topologicalClosure_eq_top.2 hs) x) (ε / 3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 (hspan y hy) (ε / 3) (by positivity)] with i hi
  have h₁ : dist (P i x) (P i y) ≤ dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact ((P i).le_of_opNorm_le (hP i) _).trans_eq (one_mul _)
  calc dist (P i x) x ≤ dist (P i x) (P i y) + dist (P i y) y + dist y x := dist_triangle4 _ _ _ _
    _ < ε := by rw [dist_comm y x]; linarith

/-- Contractions that converge strongly to the identity converge in norm on the left of a compact
operator. -/
theorem eventually_norm_mul_sub_le (hP : ∀ i, ‖P i‖ ≤ 1)
    (h : ∀ x, Tendsto (fun i => P i x) F (𝓝 x)) {T : E →L[ℂ] E} (hT : IsCompactOperator T) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ i in F, ‖P i * T - T‖ ≤ ε := by
  obtain ⟨t, -, ht, hcover⟩ := finite_cover_balls_of_compact
    (hT.isCompact_closure_image_closedBall (f := (T : E →ₗ[ℂ] E)) 1) (e := ε / 3) (by positivity)
  filter_upwards [(eventually_all_finite ht).2 fun y _ =>
    Metric.tendsto_nhds.1 (h y) (ε / 3) (by positivity)] with i hi
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hε.le fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcover (subset_closure ⟨x, by simp [hx], rfl⟩))
  have h₁ : dist (P i (T x)) (P i y) ≤ dist (T x) y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact ((P i).le_of_opNorm_le (hP i) _).trans_eq (one_mul _)
  have h₂ : dist (T x) y < ε / 3 := hxy
  calc ‖(P i * T - T) x‖ = dist (P i (T x)) (T x) := (dist_eq_norm _ _).symm
    _ ≤ dist (P i (T x)) (P i y) + dist (P i y) y + dist y (T x) := dist_triangle4 _ _ _ _
    _ ≤ ε := by rw [dist_comm y]; linarith [hi y hy]

/-- Self-adjoint contractions that converge strongly to the identity compress a compact operator
to one near it. -/
theorem eventually_norm_compress_lt [CompleteSpace E] (hP : ∀ i, ‖P i‖ ≤ 1)
    (hPs : ∀ i, star (P i) = P i) (h : ∀ x, Tendsto (fun i => P i x) F (𝓝 x)) {T : E →L[ℂ] E}
    (hT : IsCompactOperator T) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in F, ‖P i * T * P i - T‖ < ε := by
  -- a finite-dimensional subspace that nearly contains the operator
  obtain ⟨U, hU⟩ := exists_forall_norm_compress_lt (E := ℤˣ) (W := 1)
    (fun v => continuous_const) (fun _ _ => rfl) hT (ε := ε / 4) (by positivity)
  set Q : E →L[ℂ] E := U.1.starProjection
  have hQ : IsCompactOperator Q :=
    (isCompactOperator_of_locallyCompactSpace_rng (T := U.1.subtypeL)).comp_clm
      U.1.orthogonalProjectionOnto
  have hQs : star Q = Q := (isSelfAdjoint_starProjection U.1).star_eq
  have hQ1 : ‖Q‖ ≤ 1 := Submodule.starProjection_norm_le _
  have hδ : 0 < ε / (8 * (‖T‖ + 1)) := by positivity
  filter_upwards [eventually_norm_mul_sub_le hP h hQ hδ] with i hi
  have hi' : ‖Q * P i - Q‖ ≤ ε / (8 * (‖T‖ + 1)) := by
    rw [← norm_star, star_sub, star_mul, hQs, hPs]
    exact hi
  have hT' : ε / (8 * (‖T‖ + 1)) * ‖T‖ ≤ ε / 8 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg T]
  have h₁ : ‖P i * (T - Q * T * Q) * P i‖ ≤ ε / 4 := by
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hP i)).trans
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hP i)).trans ?_)))
    rw [norm_sub_rev]
    exact (hU U le_rfl).le
  have h₂ : ‖(P i * Q - Q) * T * (Q * P i)‖ ≤ ε / 8 := by
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans
      ((norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hi (norm_nonneg _)).trans hT')))
    exact (norm_mul_le _ _).trans (mul_le_one₀ hQ1 (norm_nonneg _) (hP i))
  have h₃ : ‖Q * T * (Q * P i - Q)‖ ≤ ε / 8 := by
    refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hQ1)) hi' (norm_nonneg _) (norm_nonneg _)).trans ?_)
    rw [mul_comm]
    exact hT'
  calc ‖P i * T * P i - T‖ = ‖P i * (T - Q * T * Q) * P i + (P i * Q - Q) * T * (Q * P i) +
        Q * T * (Q * P i - Q) + (Q * T * Q - T)‖ := by congr 1; noncomm_ring
    _ ≤ ε / 4 + ε / 8 + ε / 8 + ‖Q * T * Q - T‖ :=
        (norm_add_le _ _).trans
          (add_le_add_left ((norm_add₃_le).trans (add_le_add_three h₁ h₂ h₃)) _)
    _ < ε := by linarith [hU U le_rfl]

end KTheory
