/-
Growth and distortion of holomorphic injections of the disc.
-/
import Canon.Lemmas.Kleinian.Univalent.Koebe
import Canon.Lemmas.Port.Topology.Plane.RiemannMap
import Mathlib.Analysis.ODE.Gronwall

/-!
# Growth and distortion on smaller discs

By the Koebe bound the derivative at `z` of a holomorphic injection `f` of the unit disc is at most
`320 ‖f z - w‖ / (1 - ‖z‖)` for every omitted value `w`, and one such value is within `2 ‖f' 0‖` of
`f 0`.  Grönwall's inequality along radii turns this into bounds on every smaller disc which depend
on the disc only; the automorphisms of the disc give the bounds from below.

## Main results

* `Kleinian.Univalent.one_sub_norm_mul_norm_deriv_le`: the derivative against an omitted value.
* `Kleinian.Univalent.exists_forall_le`: growth and distortion on a smaller disc.
-/

open Complex Metric Set Filter Topology
open scoped ComplexConjugate

namespace Kleinian.Univalent

variable {f : ℂ → ℂ} {r : ℝ} {z w : ℂ}

/-- The derivative of a holomorphic injection of the disc is bounded by the distance to an omitted
value. -/
theorem one_sub_norm_mul_norm_deriv_le (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) (hw : w ∉ f '' ball 0 1) :
    (1 - ‖z‖) * ‖deriv f z‖ ≤ 320 * ‖w - f z‖ := by
  have hsub : ball z (1 - ‖z‖) ⊆ ball 0 1 := ball_subset_ball' (by simp)
  by_contra! h
  refine hw (image_mono hsub (ball_subset_image (hf.mono hsub) (hinj.mono hsub) ?_))
  rw [mem_ball_iff_norm]
  linarith

/-- Some value near the image of the centre is omitted. -/
theorem exists_notMem_image (hf : DifferentiableOn ℂ f (ball 0 1)) (hinj : InjOn f (ball 0 1)) :
    ∃ w, w ∉ f '' ball 0 1 ∧ ‖w - f 0‖ ≤ 2 * ‖deriv f 0‖ := by
  by_contra! h
  have hd := le_mul_norm_deriv one_pos hf hinj (d := 2 * ‖deriv f 0‖) fun v hv =>
    by_contra fun hv' => (h v hv').not_ge (mem_ball_iff_norm.1 hv).le
  have hpos : 0 < ‖deriv f 0‖ := norm_pos_iff.2
    (StableMappingClass.Moduli.deriv_ne_zero_of_injOn isOpen_ball hf hinj (mem_ball_self one_pos))
  linarith

/-- The upper growth bound on a smaller disc, with a constant depending on the disc only. -/
theorem exists_forall_norm_deriv_le (hr : r < 1) :
    ∃ C > 0, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → InjOn f (ball 0 1) →
      ∀ z ∈ closedBall (0 : ℂ) r, ‖deriv f z‖ ≤ C * ‖deriv f 0‖ := by
  set K : ℝ := 320 / (1 - r)
  have hK : 0 < K := div_pos (by norm_num) (sub_pos.2 hr)
  refine ⟨2 * K * Real.exp K, by positivity, fun f hf hinj z hz => ?_⟩
  obtain ⟨w, hw, hwd⟩ := exists_notMem_image hf hinj
  have hz1 : ‖z‖ ≤ r := mem_closedBall_zero_iff.1 hz
  have hb : ∀ y : ℂ, ‖y‖ ≤ r →
      ‖deriv f y‖ ≤ K * ‖f y - f 0‖ + K * (2 * ‖deriv f 0‖) := fun y hy => by
    have h1 := one_sub_norm_mul_norm_deriv_le (z := y) hf hinj hw
    have h2 : (1 - r) * ‖deriv f y‖ ≤ (1 - ‖y‖) * ‖deriv f y‖ := by gcongr
    have h3 : ‖w - f y‖ ≤ ‖f y - f 0‖ + 2 * ‖deriv f 0‖ := by
      linarith [norm_sub_le_norm_sub_add_norm_sub w (f 0) (f y), norm_sub_rev (f 0) (f y)]
    rw [← mul_add, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 hr)]
    linarith
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ‖(t : ℂ) * z‖ ≤ r := fun t ht => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hz1
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => f ((t : ℂ) * z) - f 0)
      (deriv f ((t : ℂ) * z) * z) t := fun t ht => by
    have h1 : HasDerivAt (fun s : ℂ => f (s * z)) (deriv f ((t : ℂ) * z) * z) (t : ℂ) := by
      refine ((hf.differentiableAt (isOpen_ball.mem_nhds ?_)).hasDerivAt).comp (t : ℂ) ?_
      · exact mem_ball_zero_iff.2 ((hseg t ht).trans_lt hr)
      · simpa using (hasDerivAt_id (t : ℂ)).mul_const z
    exact h1.comp_ofReal.sub_const (f 0)
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := K)
    (ε := K * (2 * ‖deriv f 0‖))
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hderiv t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp)
    (fun t ht => by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hz1.trans hr.le)).trans
        (hb _ (hseg t (Ico_subset_Icc_self ht)))) 1 (right_mem_Icc.2 zero_le_one)
  rw [gronwallBound_of_K_ne_0 hK.ne'] at hg
  simp only [ofReal_one, one_mul, zero_mul, zero_add, sub_zero, mul_one,
    mul_div_cancel_left₀ _ hK.ne'] at hg
  calc ‖deriv f z‖ ≤ K * ‖f z - f 0‖ + K * (2 * ‖deriv f 0‖) := hb z hz1
    _ ≤ K * (2 * ‖deriv f 0‖ * (Real.exp K - 1)) + K * (2 * ‖deriv f 0‖) := by gcongr
    _ = 2 * K * Real.exp K * ‖deriv f 0‖ := by ring

/-- Growth and distortion of the holomorphic injections of the unit disc: on a smaller disc the
derivative is comparable with that at the centre, and the values are Lipschitz in that scale, with
constants depending on the disc only. -/
theorem exists_forall_le (hr : r < 1) :
    ∃ C > 0, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → InjOn f (ball 0 1) →
      ∀ z ∈ closedBall (0 : ℂ) r, ‖deriv f z‖ ≤ C * ‖deriv f 0‖ ∧
        ‖deriv f 0‖ ≤ C * ‖deriv f z‖ ∧ ‖f z - f 0‖ ≤ C * ‖deriv f 0‖ * ‖z‖ := by
  obtain ⟨C, hC, h⟩ := exists_forall_norm_deriv_le hr
  refine ⟨C, hC, fun f hf hinj z hz => ⟨h f hf hinj z hz, ?_, ?_⟩⟩
  · have hz1 : ‖z‖ < 1 := (mem_closedBall_zero_iff.1 hz).trans_lt hr
    have hw : ‖-z‖ < 1 := by rwa [norm_neg]
    have hT : ∀ ζ ∈ ball (0 : ℂ) 1, HasDerivAt (f ∘ Port.discShift (-z))
        (deriv f (Port.discShift (-z) ζ) *
          ((1 - conj (-z) * -z) / (1 - conj (-z) * ζ) ^ 2)) ζ := fun ζ hζ =>
      (hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2
        (Port.norm_discShift_lt_one hw (mem_ball_zero_iff.1 hζ))))).hasDerivAt.comp ζ
          (Port.hasDerivAt_discShift hw (mem_ball_zero_iff.1 hζ))
    have hg := h (f ∘ Port.discShift (-z))
      (fun ζ hζ => (hT ζ hζ).differentiableAt.differentiableWithinAt)
      (hinj.comp (Port.injOn_discShift hw) fun ζ hζ =>
        mem_ball_zero_iff.2 (Port.norm_discShift_lt_one hw (mem_ball_zero_iff.1 hζ)))
      (-z) (by rwa [mem_closedBall_zero_iff, norm_neg, ← mem_closedBall_zero_iff])
    rw [(hT _ (mem_ball_zero_iff.2 hw)).deriv, (hT 0 (mem_ball_self one_pos)).deriv] at hg
    have hs : (1 : ℂ) - conj (-z) * -z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [map_neg, neg_mul_neg, ← normSq_eq_conj_mul_self, normSq_eq_norm_sq]
      push_cast
      ring
    simp only [Port.discShift, sub_self, zero_div, mul_zero, sub_zero, one_pow, div_one,
      sub_neg_eq_add, zero_add] at hg hs
    rw [hs, norm_mul, norm_mul, norm_div, norm_pow, norm_real] at hg
    have hpos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    rw [Real.norm_of_nonneg hpos.le] at hg
    have he : (1 - ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 = (1 - ‖z‖ ^ 2)⁻¹ := by field_simp
    rw [he, ← div_eq_mul_inv, div_le_iff₀ hpos] at hg
    refine hg.trans (le_of_le_of_eq ?_ (by ring : C * (‖deriv f z‖ * 1) * 1 = C * ‖deriv f z‖))
    have h1 : 1 - ‖z‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖z‖]
    gcongr
  · have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr
    simpa using (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_deriv_le
      (fun y hy => hf.differentiableAt (isOpen_ball.mem_nhds (hsub hy))) (h f hf hinj)
      (mem_closedBall_self ((norm_nonneg z).trans (mem_closedBall_zero_iff.1 hz))) hz

end Kleinian.Univalent
