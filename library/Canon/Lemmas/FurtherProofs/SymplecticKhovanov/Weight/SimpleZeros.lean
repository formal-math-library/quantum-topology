/-
Simple zeros of holomorphic functions close to a given one.
-/
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Simple zeros of nearby functions

A holomorphic function on a closed disc whose only zero is the centre, a simple one, is stable: a
function close to it has one zero, which is simple and close to the centre.  The inverse has a
simple pole there, and its integrals over the circle, with weights, are those of a residue.

## Main results

* `SymplecticKhovanov.exists_simple_zero_near`: the zero of a nearby function.
* `SymplecticKhovanov.circleIntegral_div_eq`: the residue of the inverse.
-/

open Set Metric Complex
open scoped Real Topology

namespace SymplecticKhovanov

/-- **A simple zero is stable**: close to a function whose only zero in the disc is the centre, a
simple one, a function has one zero there, close to the centre and with a close derivative. -/
theorem exists_simple_zero_near {F₀ : ℂ → ℂ} {a c : ℂ} {R : ℝ} (hR : 0 < R)
    (hF₀ : DiffContOnCl ℂ F₀ (ball a R)) (hc : HasDerivAt F₀ c a) (hc0 : c ≠ 0)
    (hzero : ∀ z ∈ closedBall a R, F₀ z = 0 ↔ z = a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ F : ℂ → ℂ, DiffContOnCl ℂ F (ball a R) →
      (∀ z ∈ closedBall a R, ‖F z - F₀ z‖ < δ) → ∃ b ∈ ball a ε, b ∈ ball a R ∧
        (∀ z ∈ closedBall a R, F z = 0 ↔ z = b) ∧ deriv F b ≠ 0 ∧ ‖deriv F b - c‖ < ε := by
  have hcl : closure (ball a R) = closedBall a R := closure_ball a hR.ne'
  have hcont : ContinuousAt (deriv F₀) a := (hF₀.differentiableOn.deriv
    isOpen_ball).continuousOn.continuousAt (ball_mem_nhds a hR)
  set η : ℝ := min (‖c‖ / 8) (ε / 4) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨ρ₁, hρ₁, hnear⟩ := Metric.continuousAt_iff.1 hcont η hη0
  set ρ : ℝ := min (R / 4) (min (ρ₁ / 2) (ε / 2)) with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hρR : ρ ≤ R / 4 := min_le_left _ _
  have hρ1 : ρ ≤ ρ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρε : ρ ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨m, hm0, hm⟩ : ∃ m, 0 < m ∧ ∀ z ∈ closedBall a R \ ball a ρ, m ≤ ‖F₀ z‖ := by
    refine ((isCompact_closedBall a R).diff isOpen_ball).exists_forall_le'
      ((hcl ▸ hF₀.continuousOn).norm.mono sdiff_subset) fun z hz => norm_pos_iff.2 fun h => hz.2 ?_
    rw [(hzero z hz.1).1 h]
    exact mem_ball_self hρ0
  refine ⟨min (η * R / 2) (m / 2), lt_min (by positivity) (by positivity), fun F hF hFF => ?_⟩
  have hδη : ∀ z ∈ closedBall a R, ‖F z - F₀ z‖ ≤ η * R / 2 := fun z hz =>
    ((hFF z hz).trans_le (min_le_left _ _)).le
  have hδm : ∀ z ∈ closedBall a R, ‖F z - F₀ z‖ < m / 2 := fun z hz =>
    (hFF z hz).trans_le (min_le_right _ _)
  have hsub : closedBall a ρ ⊆ ball a R := closedBall_subset_ball (by linarith)
  -- the derivative
  have hder : ∀ z ∈ closedBall a ρ, ‖deriv F z - c‖ ≤ 2 * η := fun z hz => by
    have hz' : closedBall z (R / 2) ⊆ ball a R := fun w hw => by
      rw [mem_ball]
      linarith [dist_triangle w z a, mem_closedBall.1 hz, mem_closedBall.1 hw]
    have hG : DiffContOnCl ℂ (fun w => F w - F₀ w) (ball z (R / 2)) :=
      (hF.sub hF₀).mono (ball_subset_closedBall.trans hz')
    have h1 := norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hR) hG fun w hw =>
      hδη w (ball_subset_closedBall (hz' (sphere_subset_closedBall hw)))
    have hd := fun {G : ℂ → ℂ} (hG : DiffContOnCl ℂ G (ball a R)) =>
      hG.differentiableAt isOpen_ball (hsub hz)
    rw [deriv_fun_sub (hd hF) (hd hF₀), show η * R / 2 / (R / 2) = η by field_simp] at h1
    have h2 := (hnear (lt_of_le_of_lt (mem_closedBall.1 hz) (by linarith : ρ < ρ₁))).le
    rw [hc.deriv, dist_eq_norm] at h2
    calc ‖deriv F z - c‖ = ‖(deriv F z - deriv F₀ z) + (deriv F₀ z - c)‖ := by ring_nf
      _ ≤ 2 * η := (norm_add_le _ _).trans (by linarith)
  have hη1 : 2 * η ≤ ‖c‖ / 4 := by linarith [min_le_left (‖c‖ / 8) (ε / 4)]
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc0
  -- two zeros near the centre are equal
  have hinj : ∀ z ∈ closedBall a ρ, ∀ w ∈ closedBall a ρ, F z = 0 → F w = 0 → z = w :=
    fun z hz w hw hFz hFw => by
      have h1 := (convex_closedBall a ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun z => F z - c * z) (f' := fun z => deriv F z - c) (C := 2 * η) (fun x hx =>
          ((hF.differentiableAt isOpen_ball (hsub hx)).hasDerivAt.sub
            ((hasDerivAt_id x).const_mul c |>.congr_deriv (mul_one c))).hasDerivWithinAt) hder hz hw
      rw [hFz, hFw, zero_sub, zero_sub, neg_sub_neg, ← mul_sub, norm_mul, norm_sub_rev z w] at h1
      by_contra hne
      have h2 : 0 < ‖w - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
      nlinarith
  have hout : ∀ z ∈ closedBall a R \ ball a ρ, m / 2 < ‖F z‖ := fun z hz => by
    have h1 := norm_sub_norm_le (F₀ z) (F z)
    rw [norm_sub_rev] at h1
    linarith [hm z hz, hδm z hz.1]
  have haR : a ∈ closedBall a R := mem_closedBall_self hR.le
  obtain ⟨b, hb, hFb⟩ : ∃ b ∈ closedBall a ρ, F b = 0 := by
    by_contra! hne
    have hF' : DiffContOnCl ℂ F (ball a ρ) := hF.mono (ball_subset_closedBall.trans hsub)
    have h1 := norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hF'.inv fun z hz => hne z (closure_ball_subset_closedBall hz)) (C := (m / 2)⁻¹)
      (fun z hz => by
        rw [frontier_ball a hρ0.ne'] at hz
        rw [Pi.inv_apply, norm_inv]
        exact inv_anti₀ (by positivity) (hout z ⟨ball_subset_closedBall
          (hsub (sphere_subset_closedBall hz)), fun h => (mem_ball.1 h).ne hz⟩).le)
      (subset_closure (mem_ball_self hρ0))
    rw [Pi.inv_apply, norm_inv, inv_le_inv₀ (norm_pos_iff.2 (hne a (mem_closedBall_self hρ0.le)))
      (by positivity)] at h1
    have h2 := hδm a haR
    rw [(hzero a haR).2 rfl, sub_zero] at h2
    linarith
  refine ⟨b, lt_of_le_of_lt (mem_closedBall.1 hb) (by linarith), hsub hb,
    fun z hz => ⟨fun h => ?_, fun h => h ▸ hFb⟩, fun h => ?_, ?_⟩
  · refine hinj z (ball_subset_closedBall ?_) b hb h hFb
    by_contra hz'
    have := hout z ⟨hz, hz'⟩
    rw [h, norm_zero] at this
    linarith
  · have := hder b hb
    rw [h, zero_sub, norm_neg] at this
    linarith
  · exact (hder b hb).trans_lt (by linarith [min_le_right (‖c‖ / 8) (ε / 4)])

/-- **The residue of the inverse** of a function with one zero in the disc, a simple one, times the
value of the weight `p` there. -/
theorem circleIntegral_div_eq {F p : ℂ → ℂ} {a b : ℂ} {R : ℝ} (hF : DiffContOnCl ℂ F (ball a R))
    (hp : DiffContOnCl ℂ p (ball a R)) (hb : b ∈ ball a R)
    (hzero : ∀ z ∈ closedBall a R, F z = 0 ↔ z = b) (hd : deriv F b ≠ 0) :
    (∮ z in C(a, R), p z / F z) = 2 * π * I * (p b / deriv F b) := by
  have hR : 0 < R := dist_nonneg.trans_lt hb
  have hcl : closure (ball a R) = closedBall a R := closure_ball a hR.ne'
  have hFb : F b = 0 := (hzero b (ball_subset_closedBall hb)).2 rfl
  have hval : ∀ z ≠ b, dslope F b z = (z - b)⁻¹ * F z := fun z hz => by
    rw [dslope_of_ne _ hz, slope_def_field, hFb, sub_zero, div_eq_inv_mul]
  have hG : DiffContOnCl ℂ (dslope F b) (ball a R) := by
    refine ⟨(differentiableOn_dslope (isOpen_ball.mem_nhds hb)).2 hF.differentiableOn, ?_⟩
    rw [hcl, continuousOn_dslope (closedBall_mem_nhds_of_mem hb)]
    exact ⟨hcl ▸ hF.continuousOn, hF.differentiableAt isOpen_ball hb⟩
  have hG0 : ∀ z ∈ closure (ball a R), dslope F b z ≠ 0 := fun z hz => by
    rcases eq_or_ne z b with rfl | hzb
    · rwa [dslope_same]
    · rw [hval z hzb]
      exact mul_ne_zero (inv_ne_zero (sub_ne_zero.2 hzb)) fun h => hzb ((hzero z (hcl ▸ hz)).1 h)
  have h1 := ((hG.inv hG0).smul hp).circleIntegral_sub_inv_smul hb
  simp only [Pi.inv_apply, smul_eq_mul, dslope_same] at h1
  rw [div_eq_inv_mul, ← h1]
  refine circleIntegral.integral_congr hR.le fun z hz => ?_
  have hzb : z ≠ b := by
    rintro rfl
    exact (mem_ball.1 hb).ne hz
  simp only [hval z hzb]
  rw [mul_inv, inv_inv, div_eq_inv_mul, mul_assoc, inv_mul_cancel_left₀ (sub_ne_zero.2 hzb)]

end SymplecticKhovanov
