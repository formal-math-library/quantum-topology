/-
Injective functions with a simple pole.
-/
import Canon.Lemmas.Kleinian.Univalent.Koebe

/-!
# Injective functions with a simple pole

If the function `r / u + k u` is injective on the punctured unit disc and omits a value, then `k` is
nearly constant near the centre, up to a multiple of `r`.

## Main result

* `Kleinian.Univalent.norm_sub_le_of_pole`: the function is near its principal part.
-/

open Metric Set

namespace Kleinian.Univalent

/-- **An injective function with a simple pole** that omits a value is near its principal part. -/
theorem norm_sub_le_of_pole {k : ℂ → ℂ} {r : ℝ} {a : ℂ} (hr : 0 < r)
    (hk : DifferentiableOn ℂ k (ball 0 1))
    (hinj : InjOn (fun u => r / u + k u) (ball 0 1 \ {0}))
    (ha : ∀ u ∈ ball (0 : ℂ) 1 \ {0}, r / u + k u ≠ a) {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖k u - k 0‖ ≤ 1284 * r := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  set D : ℂ → ℂ := fun u => r + u * (k u - a)
  have hDu (u : ℂ) (hu : u ≠ 0) : D u = u * (r / u + k u - a) := by
    simp only [D]
    field_simp
    ring
  have hD (u : ℂ) (hu : u ∈ ball (0 : ℂ) 1) : D u ≠ 0 := by
    rcases eq_or_ne u 0 with rfl | h0
    · simpa [D] using hr0
    · rw [hDu u h0]
      exact mul_ne_zero h0 (sub_ne_zero.2 (ha u ⟨hu, h0⟩))
  set g : ℂ → ℂ := fun u => r * u / D u
  have hg0 : g 0 = 0 := by simp [g]
  have hDd : DifferentiableOn ℂ D (ball 0 1) :=
    (differentiableOn_id.mul (hk.sub_const a)).const_add _
  have hgd : DifferentiableOn ℂ g (ball 0 1) := (differentiableOn_id.const_mul _).div hDd hD
  have hgu (u : ℂ) (hu : u ≠ 0) : g u = r / (r / u + k u - a) := by
    simp only [g]
    rw [hDu u hu, mul_comm (r : ℂ), mul_div_mul_left _ _ hu]
  have hgi : InjOn g (ball 0 1) := by
    intro u hu v hv h
    have hz (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) (h : g w = 0) : w = 0 := by
      simpa [g, hr0, hD w hw] using h
    rcases eq_or_ne u 0 with rfl | hu0
    · exact (hz v hv (h.symm.trans hg0)).symm
    · rcases eq_or_ne v 0 with rfl | hv0
      · exact hz u hu (h.trans hg0)
      · rw [hgu u hu0, hgu v hv0, div_eq_mul_inv, div_eq_mul_inv] at h
        exact hinj ⟨hu, hu0⟩ ⟨hv, hv0⟩ (sub_left_injective (inv_injective (mul_left_cancel₀ hr0 h)))
  have hg1 : deriv g 0 = 1 := by
    have h1 : HasDerivAt (fun u : ℂ => (r : ℂ) * u) r 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)
    have h2 := (hDd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have h3 : D 0 = r := by simp [D]
    have h4 := (h1.div h2 (hD 0 (mem_ball_self one_pos))).deriv
    rw [h3] at h4
    refine h4.trans ?_
    field_simp
    ring
  have hbd (u : ℂ) (hu : ‖u‖ = 1 / 2) : ‖k u - a‖ ≤ 642 * r := by
    have h0 : u ≠ 0 := norm_pos_iff.1 (by rw [hu]; norm_num)
    have h1 : u ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by rw [hu]; norm_num)
    have h2 := mul_norm_le_norm_sub hgd hgi h1
    rw [hg1, hg0, sub_zero, norm_one, one_mul, hgu u h0, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hr.le, hu] at h2
    have h3 : 0 < ‖(r : ℂ) / u + k u - a‖ := norm_pos_iff.2 (sub_ne_zero.2 (ha u ⟨h1, h0⟩))
    have h4 : ‖(r : ℂ) / u + k u - a‖ ≤ 640 * r := by
      rw [← mul_div_assoc, le_div_iff₀ h3] at h2
      linarith
    have h5 : ‖(r : ℂ) / u‖ = 2 * r := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, hu]
      ring
    calc ‖k u - a‖ = ‖((r : ℂ) / u + k u - a) - r / u‖ := by congr 1; ring
      _ ≤ 640 * r + 2 * r := (norm_sub_le _ _).trans (by rw [h5]; gcongr)
      _ = 642 * r := by ring
  have hmax (u : ℂ) (hu : ‖u‖ ≤ 1 / 2) : ‖k u - a‖ ≤ 642 * r := by
    have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball 0 (1 / 2)) isBounded_ball
      (((hk.sub_const a).mono hsub).diffContOnCl_ball subset_rfl) (fun z hz => hbd z ?_) ?_
    · rwa [frontier_ball _ (by norm_num), mem_sphere_zero_iff_norm] at hz
    · rwa [closure_ball _ (by norm_num), mem_closedBall_zero_iff]
  calc ‖k u - k 0‖ = ‖(k u - a) - (k 0 - a)‖ := by congr 1; ring
    _ ≤ 642 * r + 642 * r := (norm_sub_le _ _).trans (add_le_add (hmax u hu) (hmax 0 (by simp)))
    _ = 1284 * r := by ring

end Kleinian.Univalent
