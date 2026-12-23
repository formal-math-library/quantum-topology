/-
Distances with derivatives of maps under the cotangent lift of a diffeomorphism of space.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.PulledBackCurves
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Neck

/-!
# Distances under cotangent lifts

The cotangent lift of a diffeomorphism of space commutes with the scalings of the covectors, so it
changes the distances of maps and of their derivatives in the cylindrical metric by a bounded
factor.

## Main result

* `KnotContact.Gluing.exists_jetDist_cotangentLift_le`
-/

open Set Metric
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact.Gluing

open Compactness (fderivWithin_scaleFibre fibreScaling gradientSize)

variable (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space)

theorem norm_fibreScaling_le (c : ℝ) : ‖fibreScaling c‖ ≤ 1 + |c| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => max_le ?_ ?_
  · refine (norm_fst_le v).trans (le_mul_of_one_le_left (norm_nonneg v) ?_)
    linarith [abs_nonneg c]
  · change ‖c • v.2‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (by linarith) (norm_snd_le v) (norm_nonneg _) (by positivity)

/-- Cotangent lifts shorten covectors by at most a bounded factor. -/
theorem exists_norm_snd_le_mul (B : ℝ) : ∃ N > 0, ∀ x : Phase, ‖x.1‖ ≤ B →
    ‖x.2‖ ≤ N * ‖(cotangentLift φ x).2‖ := by
  have hK : IsCompact (closedBall (0 : Space) B ×ˢ sphere (0 : Space) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  obtain ⟨m, hm, h⟩ := hK.exists_forall_le'
    (contDiff_cotangentLift φ).continuous.snd.norm.continuousOn (a := 0) fun x hx =>
      norm_pos_iff.2 (cotangentLift_snd_ne_zero φ (ne_zero_of_mem_unit_sphere ⟨x.2, hx.2⟩))
  refine ⟨m⁻¹, inv_pos.2 hm, fun x hx => ?_⟩
  rcases eq_or_ne x.2 0 with h0 | h0
  · rw [h0, norm_zero]
    positivity
  have hx0 : 0 < ‖x.2‖ := norm_pos_iff.2 h0
  have h1 := h (scaleFibre ‖x.2‖⁻¹ x) ⟨mem_closedBall_zero_iff.2 hx,
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) h0)⟩
  rw [cotangentLift_scaleFibre, scaleFibre, norm_smul, norm_inv, norm_norm,
    le_inv_mul_iff₀ hx0] at h1
  rwa [le_inv_mul_iff₀ hm, mul_comm]

/-- **Distances under cotangent lifts.**  If two maps are near each other at a point, then so are
their images. -/
theorem exists_jetDist_cotangentLift_le (B A : ℝ) : ∃ ρ > 0, ∃ M : ℝ, ∀ (r : ℝ) (y u : ℂ → Phase)
    (z : ℂ), 0 ≤ r → z ∈ upperHalf → (y z).2 ≠ 0 → ‖(y z).1‖ ≤ B →
      r * gradientSize upperHalf y z ≤ A → DifferentiableWithinAt ℝ y upperHalf z →
        DifferentiableWithinAt ℝ u upperHalf z → jetDist r y u z ≤ ρ →
          jetDist r (cotangentLift φ ∘ y) (cotangentLift φ ∘ u) z ≤ M * jetDist r y u z := by
  have hφ := contDiff_cotangentLift φ
  have hK : IsCompact (closedBall (0 : Space) B ×ˢ sphere (0 : Space) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  obtain ⟨ρ, hρ, M, hM⟩ := exists_norm_comp_sub_le isOpen_univ hφ.contDiffOn hK (subset_univ _) A
  obtain ⟨N, hN0, hN⟩ := exists_norm_snd_le_mul φ B
  refine ⟨ρ, hρ, 2 * ((1 + N) * M + (1 + N) * M), fun r y u z hr hz hy0 hyB hA hy hu hd => ?_⟩
  have hS : UniqueDiffWithinAt ℝ upperHalf z := uniqueDiffWithinAt_upper hz
  set c := ‖(y z).2‖⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have e1 := norm_fibreScaling_le_jetDist hr (u := u) hy0
  have e2 : r * ‖(fibreScaling c).comp (fderivWithin ℝ y upperHalf z)‖ ≤ A := by
    have h := norm_fibreScaling_le_jetDist hr (y := fun _ => y z) (u := y) (z := z) hy0
    refine le_trans ?_ (h.trans (le_of_eq ?_ |>.trans hA))
    · simp [hc]
    · simp [jetDist, Compactness.relDist, gradientSize]
  have hg0 : ‖(scaleFibre c (y z)).2‖ = 1 := by
    rw [scaleFibre, norm_smul, Real.norm_of_nonneg hc0.le, hc,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hy0)]
  have hgK : scaleFibre c (y z) ∈ closedBall (0 : Space) B ×ˢ sphere (0 : Space) 1 :=
    ⟨mem_closedBall_zero_iff.2 hyB, mem_sphere_zero_iff_norm.2 hg0⟩
  obtain ⟨-, h1, h2⟩ := hM upperHalf z (fun w => scaleFibre c (u w)) (fun w => scaleFibre c (y w)) r
    (jetDist r y u z) hS ((fibreScaling c).differentiableAt.comp_differentiableWithinAt z hu)
    ((fibreScaling c).differentiableAt.comp_differentiableWithinAt z hy) hgK hr
    (by rwa [fderivWithin_scaleFibre hc0 hS]) hd ((le_add_of_nonneg_right (by positivity)).trans e1)
    (by
      rw [fderivWithin_scaleFibre hc0 hS, fderivWithin_scaleFibre hc0 hS]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans e1)
  have hinv : jetDist r (cotangentLift φ ∘ y) (cotangentLift φ ∘ u) z =
      jetDist r (fun w => cotangentLift φ (scaleFibre c (y w)))
        (fun w => cotangentLift φ (scaleFibre c (u w))) z := by
    have hd {v : ℂ → Phase} (hv : DifferentiableWithinAt ℝ v upperHalf z) :
        DifferentiableWithinAt ℝ (cotangentLift φ ∘ v) upperHalf ((z - (0 : ℝ)) / (1 : ℝ)) := by
      simpa using (Compactness.differentiableAt_cotangentLift φ _).comp_differentiableWithinAt z hv
    simpa [cotangentLift_scaleFibre] using
      (jetDist_comp_affine (r := r) hc0 one_pos 0 hz (hd hy) (hd hu)).symm
  rw [hinv]
  have hg1 := cotangentLift_snd_ne_zero φ (norm_ne_zero_iff.1 (hg0.trans_ne one_ne_zero))
  set d := ‖(cotangentLift φ (scaleFibre c (y z))).2‖⁻¹ with hd'
  have hdN : ‖fibreScaling d‖ ≤ 1 + N := by
    refine (norm_fibreScaling_le d).trans (add_le_add_right ?_ 1)
    rw [hd', abs_inv, abs_norm, inv_le_iff_one_le_mul₀ (norm_pos_iff.2 hg1)]
    exact hg0.symm.trans_le (hN _ hyB)
  have hN0 : 0 ≤ 1 + N := (norm_nonneg _).trans hdN
  refine (jetDist_le_norm_fibreScaling hr hg1).trans ?_
  rw [mul_assoc, add_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) two_pos.le
  · rw [← map_sub, mul_assoc]
    exact ((fibreScaling d).le_opNorm _).trans (mul_le_mul hdN h1 (norm_nonneg _) hN0)
  · rw [← ContinuousLinearMap.comp_sub, mul_assoc]
    refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hdN (norm_nonneg _))) hr).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h2 hN0

end KnotContact.Gluing
