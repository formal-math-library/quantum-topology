/-
Derivatives of functions of a cylinder near its middle disc.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.RimChart

/-!
# Functions near the middle disc of a cylinder

A function which is positive inside a cylinder and vanishes on it decreases outwards near the rim of
the middle disc. A function which vanishes on the middle disc decreases towards it where it is
positive, also along vectors which point outwards as well.

## Main results

* `FurtherProofs.KuperbergFramed.eventually_fderiv_neg_of_cylinder`
* `FurtherProofs.KuperbergFramed.eventually_mul_fderiv_neg_of_disc`
-/

open Set Metric Filter Function Topology
open scoped ContDiff

namespace FurtherProofs.KuperbergFramed

/-- **Near the rim of a disc** a function which is positive inside a cylinder and vanishes on it
decreases outwards. -/
theorem eventually_fderiv_neg_of_cylinder {κ : ℂ × ℝ → ℝ} {w₀ : ℂ} (hw₀ : ‖w₀‖ = 1)
    (hκ : ContDiffAt ℝ 1 κ (w₀, 0)) (hd : fderiv ℝ κ (w₀, 0) ≠ 0)
    (hpos : ∀ᶠ q in 𝓝 (w₀, (0 : ℝ)), ‖q.1‖ ≤ 1 → 0 ≤ κ q)
    (hzero : ∀ᶠ q in 𝓝 (w₀, (0 : ℝ)), ‖q.1‖ = 1 → κ q = 0) :
    ∀ᶠ z in 𝓝 (w₀, (0 : ℝ)), ∀ s ∈ Icc (-1 : ℝ) 1, fderiv ℝ κ z (z.1, s) < 0 := by
  have hD := (hκ.differentiableAt one_ne_zero).hasFDerivAt
  set D := fderiv ℝ κ (w₀, 0)
  have h0 : κ (w₀, 0) = 0 := hzero.self_of_nhds hw₀
  have h1 : D (0, 1) = 0 := by
    have hc : HasDerivAt (fun t : ℝ => (w₀, t)) (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) w₀).prodMk (hasDerivAt_id (0 : ℝ))
    have h3 : κ ∘ (fun t : ℝ => (w₀, t)) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hc.continuousAt.eventually hzero] with t ht using ht hw₀
    exact (hD.comp_hasDerivAt (0 : ℝ) hc).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h3)
  have h2 : D (w₀, 0) < 0 := by
    refine lt_of_le_of_ne ?_ fun h => hd (eq_zero_of_cylinder hw₀ hD hzero h)
    have hmin : IsLocalMinOn κ (closedBall 0 1 ×ˢ univ) (w₀, 0) := by
      filter_upwards [hpos.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hq1
      rw [h0]
      exact hq (mem_closedBall_zero_iff.1 hq1.1)
    have h3 := hmin.hasFDerivWithinAt_nonneg hD.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset (y := 0) (((convex_closedBall (0 : ℂ) 1).prod
        convex_univ).segment_subset ⟨mem_closedBall_zero_iff.2 hw₀.le, mem_univ _⟩
          ⟨mem_closedBall_self zero_le_one, mem_univ _⟩))
    rw [zero_sub, map_neg] at h3
    exact neg_nonneg.1 h3
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
  have h3 : D (w₀, s) < 0 := by
    have h4 : (w₀, s) = (w₀, (0 : ℝ)) + s • ((0 : ℂ), (1 : ℝ)) := by simp
    rw [h4, map_add, map_smul, h1, smul_zero, add_zero]
    exact h2
  have h5 : ContinuousAt (fderiv ℝ κ) (w₀, 0) := (hκ.fderiv_right (m := 0) le_rfl).continuousAt
  have h6 : ContinuousAt (fun x : (ℂ × ℝ) × ℝ => fderiv ℝ κ x.1 (x.1.1, x.2)) ((w₀, 0), s) :=
    (h5.comp (f := fun x : (ℂ × ℝ) × ℝ => x.1) continuousAt_fst).clm_apply (by fun_prop)
  exact h6.eventually (gt_mem_nhds h3)

/-- **Near a disc** a function which vanishes on it decreases towards it where it is positive, and
increases where it is negative. -/
theorem eventually_mul_fderiv_neg_of_disc {φ : ℂ × ℝ → ℝ} {w₀ : ℂ} (hw₀ : ‖w₀‖ ≤ 1)
    (hφ : ContDiffAt ℝ 1 φ (w₀, 0)) (hd : fderiv ℝ φ (w₀, 0) ≠ 0)
    (hzero : ∀ᶠ q in 𝓝 (w₀, (0 : ℝ)), ‖q.1‖ < 1 → q.2 = 0 → φ q = 0) :
    ∀ᶠ z in 𝓝 (w₀, (0 : ℝ)), ‖z.1‖ < 1 → z.2 ≠ 0 →
      φ z * fderiv ℝ φ z (z.1, -SignType.sign z.2) < 0 := by
  have hD := (hφ.differentiableAt one_ne_zero).hasFDerivAt
  set D := fderiv ℝ φ (w₀, 0)
  -- the derivatives along the disc vanish
  have hcl : w₀ ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.2 hw₀
  have hin : Continuous fun w : ℂ => (w, (0 : ℝ)) := by fun_prop
  have hev : ∀ᶠ w in 𝓝[ball (0 : ℂ) 1] w₀, φ (w, 0) = 0 := by
    filter_upwards [(hin.continuousAt.eventually hzero).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with w hw hw1 using hw (mem_ball_zero_iff.1 hw1) rfl
  have := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have h0 : φ (w₀, 0) = 0 := tendsto_nhds_unique
    (((hφ.continuousAt.comp (f := fun w : ℂ => (w, (0 : ℝ))) hin.continuousAt).tendsto).mono_left
      nhdsWithin_le_nhds) (tendsto_const_nhds.congr' (hev.mono fun w hw => hw.symm))
  have h1 : D ∘L ContinuousLinearMap.inl ℝ ℂ ℝ = 0 := by
    refine (uniqueDiffWithinAt_convex (convex_ball (0 : ℂ) 1) (by
      rw [interior_eq_iff_isOpen.2 isOpen_ball]
      exact ⟨0, mem_ball_self one_pos⟩) hcl).eq
      ((hD.comp w₀ ((hasFDerivAt_id w₀).prodMk (hasFDerivAt_const (0 : ℝ) w₀))).hasFDerivWithinAt)
      ((hasFDerivWithinAt_const (0 : ℝ) w₀ _).congr_of_eventuallyEq hev h0)
  have h2 : ∀ w, D (w, 0) = 0 := fun w => congrArg (fun L : ℂ →L[ℝ] ℝ => L w) h1
  set a := D (0, 1)
  have ha : a ≠ 0 := fun ha => hd (ContinuousLinearMap.ext fun q => by
    have h3 : q = (q.1, (0 : ℝ)) + q.2 • ((0 : ℂ), (1 : ℝ)) := by simp
    rw [h3, map_add, map_smul, h2]
    simp [a, ha])
  have ha2 : 0 < a * a := mul_self_pos.2 ha
  have hcont : ContinuousAt (fderiv ℝ φ) (w₀, 0) := (hφ.fderiv_right (m := 0) le_rfl).continuousAt
  have hA : ContinuousAt (fun z : ℂ × ℝ => a * fderiv ℝ φ z (0, 1)) (w₀, 0) :=
    continuousAt_const.mul (hcont.clm_apply continuousAt_const)
  have hB : ContinuousAt (fun z : ℂ × ℝ => |a * fderiv ℝ φ z (z.1, 0)|) (w₀, 0) :=
    (continuousAt_const.mul (hcont.clm_apply (by fun_prop))).abs
  have hB0 : |a * fderiv ℝ φ (w₀, 0) (w₀, 0)| < a * a / 2 := by
    rw [show fderiv ℝ φ (w₀, 0) (w₀, 0) = 0 from h2 w₀, mul_zero, abs_zero]
    exact half_pos ha2
  have hdiff : ∀ᶠ z in 𝓝 (w₀, (0 : ℝ)), DifferentiableAt ℝ φ z := by
    filter_upwards [hφ.eventually (by simp)] with z hz using hz.differentiableAt one_ne_zero
  obtain ⟨r, hr, hball⟩ := eventually_nhds_iff_ball.1
    ((hA.eventually (lt_mem_nhds (half_lt_self ha2))).and (hdiff.and hzero))
  filter_upwards [hB.eventually (gt_mem_nhds hB0), ball_mem_nhds _ hr] with z hzB hzr hz1 hz2
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (z.1, t * z.2) ∈ ball (w₀, (0 : ℝ)) r := fun t ht => by
    rw [mem_ball, Prod.dist_eq] at hzr ⊢
    refine (max_le_max le_rfl ?_).trans_lt hzr
    rw [Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_mul, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => φ (z.1, t * z.2))
      (fderiv ℝ φ (z.1, t * z.2) (0, z.2)) t := fun t ht =>
    (hball _ (hseg t ht)).2.1.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t z.1).prodMk (by simpa using (hasDerivAt_id t).mul_const z.2))
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope _ _ one_pos
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt) fun t ht =>
      hder t (Ioo_subset_Icc_self ht)
  rw [one_mul, zero_mul,
    (hball (z.1, 0) (by simpa using hseg 0 (left_mem_Icc.2 zero_le_one))).2.2 hz1 rfl,
    sub_zero, sub_zero, div_one] at hslope
  have h3 := (hball _ (hseg t (Ioo_subset_Icc_self ht))).1
  have h4 := (hball z hzr).1
  have h5 : fderiv ℝ φ (z.1, t * z.2) (0, z.2) = z.2 * fderiv ℝ φ (z.1, t * z.2) (0, 1) := by
    have h9 : ((0 : ℂ), z.2) = z.2 • ((0 : ℂ), (1 : ℝ)) := by simp
    rw [h9, map_smul, smul_eq_mul]
  have h6 : fderiv ℝ φ z (z.1, -SignType.sign z.2) = fderiv ℝ φ z (z.1, 0) -
      SignType.sign z.2 * fderiv ℝ φ z (0, 1) := by
    rw [← smul_eq_mul, ← map_smul, ← map_sub]
    simp
  rw [← hslope, h5, h6]
  have h7 : ∀ x y : ℝ, 0 < a * x → a * y < 0 → x * y < 0 := fun x y hx hy => by
    have h8 := mul_neg_of_pos_of_neg hx hy
    rw [mul_mul_mul_comm] at h8
    exact (mul_neg_iff.1 h8).resolve_right (fun h => h.1.not_gt ha2) |>.2
  have h8 := abs_lt.1 hzB
  rcases hz2.lt_or_gt with hs | hs
  · have h9 := h7 (fderiv ℝ φ (z.1, t * z.2) (0, 1))
      (-(fderiv ℝ φ z (z.1, 0) + fderiv ℝ φ z (0, 1))) (by linarith) (by linarith)
    rw [sign_neg hs, SignType.coe_neg_one, neg_one_mul, sub_neg_eq_add, mul_assoc]
    exact mul_neg_of_neg_of_pos hs (by linarith)
  · have h9 := h7 (fderiv ℝ φ (z.1, t * z.2) (0, 1))
      (fderiv ℝ φ z (z.1, 0) - fderiv ℝ φ z (0, 1)) (by linarith) (by linarith)
    rw [sign_pos hs, SignType.coe_one, one_mul, mul_assoc]
    exact mul_neg_of_pos_of_neg hs h9

end FurtherProofs.KuperbergFramed
