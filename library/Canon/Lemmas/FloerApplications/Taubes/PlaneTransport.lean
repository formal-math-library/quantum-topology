/-
Dependence of the solutions of the plane equations on the switch.
-/
import Canon.Lemmas.FloerApplications.Taubes.PlaneSolver

/-!
# Changing the switch of the plane equations

The bound of the cylinder turns a change of the switch into a change of the solution.  For a
switch that is complete below `R - ℓ` and zero above `R` the constant depends on `ℓ` alone: the
kernel is then compared with that of a radial switch, and a solution with the solution of the
Cauchy-Riemann equation.

## Main results

* `FarFloer.Taubes.HyperboloidPlane.exists_continuity_bound`: switches below one height.
* `FarFloer.Taubes.HyperboloidPlane.exists_kernel_close`: the kernel for switches far out.
* `FarFloer.Taubes.HyperboloidPlane.exists_response_bound`: solutions for switches far out.
-/

open scoped ContDiff Topology ComplexConjugate
open Set Filter MeasureTheory EmbeddedContact.Hyperboloid

noncomputable section

namespace FarFloer.Taubes.HyperboloidPlane

/-- A switch that is complete below `R - ℓ`. -/
structure IsFarSwitch (β : ℂ → ℝ) (R ℓ : ℝ) : Prop extends IsSwitch β R where
  length_nonneg : 0 ≤ ℓ
  length_le : ℓ ≤ R
  eq_one_of_le : ∀ s t, s ≤ R - ℓ → β (phase (-s) (-t)) = 1

theorem switchedEquation_sub_switch (β β' : ℂ → ℝ) (h : ℂ → ℂ) (w : ℂ) :
    switchedEquation β h w - switchedEquation β' h w =
      ((β' w - β w : ℝ) : ℂ) * (coupling w * conj (h w)) := by
  simp only [switchedEquation]
  push_cast
  ring

theorem switchedEquation_sub (β : ℂ → ℝ) {h k : ℂ → ℂ} (hh : IsPlaneSection h)
    (hk : IsPlaneSection k) (w : ℂ) :
    switchedEquation β (fun x => h x - k x) w =
      switchedEquation β h w - switchedEquation β k w := by
  rw [show (fun x => h x - k x) = fun x => h x + ((-1 : ℝ) : ℂ) * k x by funext x; simp; ring,
    switchedEquation_combination β (hh.1.differentiable (by simp)) (hk.1.differentiable (by simp))]
  simp
  ring

theorem IsPlaneSection.sub {h k : ℂ → ℂ} (hh : IsPlaneSection h) (hk : IsPlaneSection k) :
    IsPlaneSection fun w => h w - k w := by
  rw [show (fun w => h w - k w) = fun w => h w + ((-1 : ℝ) : ℂ) * k w by funext w; simp; ring]
  exact hh.combination hk (-1)

/-- The size of the coupled term on the cylinder. -/
theorem norm_cylinder_coupling (s t d : ℝ) (z : ℂ) :
    2 * Real.pi * ‖phase (-s) (-t)‖ *
        ‖(d : ℂ) * (coupling (phase (-s) (-t)) * conj z)‖ =
      2 * Real.pi * endWeight s ^ 2 * |d| * ‖z‖ := by
  have h := congrArg (fun x : ℂ => ‖x‖) (conj_cylinderPoint_mul_coupling s t)
  simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le,
    norm_pow, Real.norm_eq_abs, abs_of_pos (endWeight_mem s).1] at h
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
  linear_combination |d| * ‖z‖ * h

/-- Below `R` only the band of width `ℓ` has mass. -/
theorem IsFarSwitch.mass_le {β : ℂ → ℝ} {R ℓ : ℝ} (hβ : IsFarSwitch β R ℓ) {τ s₀ s₁ : ℝ}
    (h₀ : s₀ ≤ s₁) (h₁ : s₁ ≤ R) :
    (∫ s in s₀..s₁, ∫ t in (0 : ℝ)..1,
      2 * Real.pi * (1 - β (phase (-s) (-(t + τ)))) * endWeight s ^ 2) ≤ 2 * Real.pi * ℓ := by
  set F := fun s => ∫ t in (0 : ℝ)..1,
    2 * Real.pi * (1 - β (phase (-s) (-(t + τ)))) * endWeight s ^ 2
  have hc : Continuous fun q : ℝ × ℝ =>
      2 * Real.pi * (1 - β (phase (-q.1) (-(q.2 + τ)))) * endWeight q.1 ^ 2 :=
    (continuous_const.mul (continuous_const.sub (hβ.contDiff.continuous.comp
      (contDiff_cylinderPoint.continuous.comp
        (continuous_fst.prodMk (continuous_snd.add continuous_const)))))).mul
      ((contDiff_endWeight.continuous.comp continuous_fst).pow 2)
  have hFc : Continuous F := continuous_circleIntegral hc
  have hle : ∀ s, F s ≤ 2 * Real.pi := fun s => by
    refine (intervalIntegral.integral_mono_on zero_le_one
      ((hc.comp (Continuous.prodMk_right s)).intervalIntegrable _ _)
      intervalIntegrable_const (g := fun _ => 2 * Real.pi) fun t _ => ?_).trans_eq (by simp)
    obtain ⟨g0, g1⟩ := hβ.mem (phase (-s) (-(t + τ)))
    obtain ⟨e0, e1⟩ := endWeight_mem s
    show 2 * Real.pi * (1 - β (phase (-s) (-(t + τ)))) * endWeight s ^ 2 ≤ _
    rw [mul_assoc (2 * Real.pi)]
    exact mul_le_of_le_one_right Real.two_pi_pos.le
      (mul_le_one₀ (by linarith) (sq_nonneg _) (pow_le_one₀ e0.le e1.le))
  have hzero : ∀ s, s ≤ R - ℓ → F s = 0 := fun s hs => by
    simp only [F, hβ.eq_one_of_le s _ hs, sub_self, mul_zero, zero_mul,
      intervalIntegral.integral_zero]
  have hi := fun x y => hFc.intervalIntegrable (μ := volume) x y
  have hband : ∀ x y, R - ℓ ≤ x → x ≤ y → y ≤ R → ∫ s in x..y, F s ≤ 2 * Real.pi * ℓ :=
    fun x y hx hxy hy => by
      refine (intervalIntegral.integral_mono_on hxy (hi x y) intervalIntegrable_const
        fun s _ => hle s).trans ?_
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) Real.two_pi_pos.le
  have hfree : ∀ x y, x ≤ y → y ≤ R - ℓ → ∫ s in x..y, F s = 0 := fun x y hxy hy => by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun z hz => hzero z
      ((uIcc_of_le hxy ▸ hz).2.trans hy), intervalIntegral.integral_zero]
  show ∫ s in s₀..s₁, F s ≤ _
  rcases le_total s₁ (R - ℓ) with h | h
  · rw [hfree _ _ h₀ h]
    exact mul_nonneg Real.two_pi_pos.le hβ.length_nonneg
  rcases le_total (R - ℓ) s₀ with h' | h'
  · exact hband _ _ h' h₀ h₁
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi s₀ (R - ℓ)) (hi _ s₁),
      hfree _ _ h' le_rfl, zero_add]
    exact hband _ _ le_rfl h h₁

/-- **The bound for a right-hand side below a bump.** -/
theorem exists_bump_bound {B : ℝ} (hB : 0 < B) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {β : ℂ → ℝ} {R a A : ℝ} {h : ℂ → ℂ}, IsSwitch β R →
      (∀ τ s₀ s₁, s₀ ≤ s₁ → s₁ ≤ R → (∫ s in s₀..s₁, ∫ t in (0 : ℝ)..1,
        2 * Real.pi * (1 - β (phase (-s) (-(t + τ)))) * endWeight s ^ 2) ≤ B) →
      IsPlaneSection h → (h 0).re = 0 →
      (∀ s t, 2 * Real.pi * ‖phase (-s) (-t)‖ *
        ‖switchedEquation β h (phase (-s) (-t))‖ ≤ A / (1 + (s - a) ^ 2)) →
      ∀ w, ‖h w‖ ≤ K * A := by
  obtain ⟨K, hK, hKb⟩ := exists_plane_bound hB
  refine ⟨K * (Real.pi + 1), by positivity, fun {β R a A h} hβ hmass hh h0 hsrc w => ?_⟩
  have hA : 0 ≤ A := by
    have := hsrc a 0
    rw [sub_self] at this
    norm_num at this
    exact le_trans (by positivity) this
  have hc : Continuous fun s => A / (1 + (s - a) ^ 2) :=
    continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
      fun s => by positivity
  refine (hKb hβ.contDiff.continuous hβ.mem hβ.nonneg hβ.eq_zero_of_le hmass hh h0
    (f₁ := A * Real.pi) (f₂ := A) ⟨fun s => A / (1 + (s - a) ^ 2), hc,
      fun s => div_le_self hA (le_add_of_nonneg_right (sq_nonneg _)), fun s₀ s₁ _ => ?_,
      hsrc⟩ w).trans_eq (by ring)
  simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_sub_right (fun x => (1 + x ^ 2)⁻¹),
    integral_inv_one_add_sq]
  refine mul_le_mul_of_nonneg_left ?_ hA
  linarith [(Real.arctan_mem_Ioo (s₁ - a)).2, (Real.arctan_mem_Ioo (s₀ - a)).1]

/-- **Switches below one height**: a change of the switch changes the solution in proportion. -/
theorem exists_continuity_bound {T : ℝ} (hT : 0 ≤ T) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {β β' : ℂ → ℝ} {h h' : ℂ → ℂ} {ε A : ℝ}, IsSwitch β T → IsSwitch β' T →
      IsPlaneSection h → IsPlaneSection h' → (h 0).re = (h' 0).re →
      (∀ w, switchedEquation β h w = switchedEquation β' h' w) → (∀ w, |β w - β' w| ≤ ε) →
      (∀ w, ‖h' w‖ ≤ A) → ∀ w, ‖h w - h' w‖ ≤ K * (ε * A) := by
  obtain ⟨K, hK, hKb⟩ := exists_bump_bound (B := 2 * Real.pi * (1 + T)) (by positivity)
  refine ⟨K * (2 * Real.pi * (1 + T ^ 2)), by positivity,
    fun {β β' h h' ε A} hβ hβ' hh hh' h0 heq hε hA w => ?_⟩
  refine (hKb hβ (fun τ s₀ s₁ h₀ h₁ => mass_le hβ.contDiff.continuous hβ.mem h₀ h₁ hT)
    (hh.sub hh') (a := 0) (A := 2 * Real.pi * (1 + T ^ 2) * (ε * A)) (by simp [h0])
    (fun s t => ?_) w).trans_eq (by ring)
  have hε0 := (abs_nonneg _).trans (hε 0)
  have hA0 := (norm_nonneg _).trans (hA 0)
  rw [switchedEquation_sub β hh hh', heq, switchedEquation_sub_switch, norm_cylinder_coupling,
    sub_zero]
  set x := phase (-s) (-t)
  rcases le_or_gt T s with hs | hs
  · rw [hβ.eq_zero_of_le s t hs, hβ'.eq_zero_of_le s t hs]
    simp
    positivity
  · have hq : endWeight s ^ 2 * (1 + s ^ 2) ≤ 1 + T ^ 2 := by
      obtain ⟨e0, e1⟩ := endWeight_mem s
      rcases le_total 0 s with h | h
      · nlinarith [pow_le_one₀ e0.le e1.le (n := 2)]
      · have h1 : endWeight s ≤ Real.exp (4 * Real.pi * s) :=
          div_le_self (Real.exp_pos _).le (le_add_of_nonneg_right (Real.exp_pos _).le)
        have h2 := Real.quadratic_le_exp_of_nonneg
          (show 0 ≤ -(8 * Real.pi * s) by nlinarith [Real.pi_pos])
        have h3 : 1 + s ^ 2 ≤ Real.exp (-(8 * Real.pi * s)) := by
          nlinarith [Real.pi_gt_three, sq_nonneg s, mul_le_mul_of_nonneg_right
            (show 2 ≤ (8 * Real.pi) ^ 2 by nlinarith [Real.pi_gt_three]) (sq_nonneg s)]
        refine le_trans ?_ (le_add_of_nonneg_right (sq_nonneg T))
        refine (mul_le_mul (pow_le_pow_left₀ e0.le h1 2) h3 (by positivity)
          (by positivity)).trans_eq ?_
        rw [sq, ← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]
        ring
    rw [le_div_iff₀ (by positivity)]
    have hd : |β x - β' x| * ‖h' x‖ ≤ ε * A :=
      mul_le_mul (hε x) (hA x) (norm_nonneg _) hε0
    calc 2 * Real.pi * endWeight s ^ 2 * |β x - β' x| * ‖h' x‖ * (1 + s ^ 2)
        = 2 * Real.pi * (endWeight s ^ 2 * (1 + s ^ 2)) * (|β x - β' x| * ‖h' x‖) := by ring
      _ ≤ 2 * Real.pi * (1 + T ^ 2) * (ε * A) := by gcongr

/-- **The kernel for a radial switch far out**: one at the origin, at most one, and bounded below
through the band. -/
theorem IsFarSwitch.exists_radial_kernel {β : ℂ → ℝ} {R ℓ : ℝ} (hβ : IsFarSwitch β R ℓ)
    (hrad : ∀ s t, β (phase (-s) (-t)) = β (phase (-s) 0)) :
    ∃ k, IsPlaneSection k ∧ (∀ w, switchedEquation β k w = 0) ∧ (k 0).re = 1 ∧
      (∀ w, ‖k w‖ ≤ 1) ∧
      ∀ s t, s ≤ R → Real.exp (-(2 * Real.pi * ℓ)) ≤ (k (phase (-s) (-t))).re := by
  obtain ⟨k, hk, hkeq, -, -, hpull⟩ := hβ.toIsSwitch.exists_kernel hrad
  set a := fun x => (1 - β (phase (-x) 0)) * endWeight x ^ 2
  have ha := hβ.toIsSwitch.isProfile
  have hac : Continuous fun x => 2 * Real.pi * a x :=
    continuous_const.mul ha.contDiff.continuous
  have hzero : ∀ x, x ≤ R - ℓ → 2 * Real.pi * a x = 0 := fun x hx => by
    have := hβ.eq_one_of_le x 0 hx
    simp only [neg_zero] at this
    simp [a, this]
  have hR : 0 ≤ R - ℓ := sub_nonneg.2 hβ.length_le
  have hm : ∀ x, 0 ≤ 2 * Real.pi * a x ∧ 2 * Real.pi * a x ≤ 2 * Real.pi := fun x =>
    ⟨mul_nonneg Real.two_pi_pos.le (ha.mem x).1,
      mul_le_of_le_one_right Real.two_pi_pos.le (ha.mem x).2⟩
  have hlow : ∀ s, 1 ≤ Hyperbolic.factor a s ∧
      (s ≤ R - ℓ → Hyperbolic.factor a s = 1) := fun s => by
    have hs0 : s ≤ R - ℓ → Hyperbolic.factor a s = 1 := fun hs => by
      rw [Hyperbolic.factor, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx =>
        hzero x (hx.2.trans (max_le hR hs)), intervalIntegral.integral_zero, Real.exp_zero]
    refine ⟨?_, hs0⟩
    rcases le_total s (R - ℓ) with hs | hs
    · exact (hs0 hs).ge
    · exact Real.one_le_exp (intervalIntegral.integral_nonneg (hR.trans hs) fun x _ => (hm x).1)
  have hval : ∀ s t, k (phase (-s) (-t)) = (((Hyperbolic.factor a s)⁻¹ : ℝ) : ℂ) := fun s t =>
    congrFun (congrFun hpull s) t
  have h0 : k 0 = 1 := by
    refine tendsto_nhds_unique hk.limits.1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [tendsto_fst.eventually (eventually_le_atBot (R - ℓ))] with q hq
    simp [pullback, hval, (hlow q.1).2 hq]
  refine ⟨k, hk, hkeq, by rw [h0, Complex.one_re], fun w => ?_, fun s t hs => ?_⟩
  · rcases eq_or_ne w 0 with rfl | hw
    · simp [h0]
    · obtain ⟨s, t, rfl⟩ := exists_cylinderPoint hw
      rw [hval, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 (Hyperbolic.factor_pos a s)).le]
      exact inv_le_one_of_one_le₀ (hlow s).1
  · rw [hval, Complex.ofReal_re, Real.exp_neg]
    refine inv_anti₀ (Hyperbolic.factor_pos a s) (Real.exp_le_exp.2 ?_)
    rcases le_total s (R - ℓ) with h | h
    · rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx =>
        hzero x (hx.2.trans (max_le hR h)), intervalIntegral.integral_zero]
      exact mul_nonneg Real.two_pi_pos.le hβ.length_nonneg
    · rw [← intervalIntegral.integral_add_adjacent_intervals (b := R - ℓ)
        (hac.intervalIntegrable _ _) (hac.intervalIntegrable _ _),
        intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx =>
          hzero x (hx.2.trans (max_le hR le_rfl)), intervalIntegral.integral_zero, zero_add]
      refine (intervalIntegral.integral_mono_on h (hac.intervalIntegrable _ _)
        intervalIntegrable_const fun x _ => (hm x).2).trans ?_
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) Real.two_pi_pos.le

/-- **The kernel for a switch far out** is that of a radial switch near it. -/
theorem exists_kernel_close {ℓ : ℝ} (hℓ : 0 < ℓ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {β β' : ℂ → ℝ} {R ε : ℝ} {k : ℂ → ℂ}, IsFarSwitch β R ℓ → IsFarSwitch β' R ℓ →
      (∀ s t, β' (phase (-s) (-t)) = β' (phase (-s) 0)) → (∀ w, |β w - β' w| ≤ ε) →
      IsPlaneSection k → (k 0).re = 1 → (∀ w, switchedEquation β k w = 0) →
      (∀ w, ‖k w‖ ≤ 1 + K * ε) ∧
        ∀ s t, s ≤ R → Real.exp (-(2 * Real.pi * ℓ)) - K * ε ≤ (k (phase (-s) (-t))).re := by
  obtain ⟨K, hK, hKb⟩ := exists_bump_bound (B := 2 * Real.pi * ℓ) (by positivity)
  refine ⟨K * (2 * Real.pi * (1 + ℓ ^ 2)), by positivity,
    fun {β β' R ε k} hβ hβ' hrad hε hk h0 heq => ?_⟩
  obtain ⟨k', hk', hk'eq, h0', hle, hge⟩ := hβ'.exists_radial_kernel hrad
  have hε0 := (abs_nonneg _).trans (hε 0)
  have hd : ∀ w, ‖k w - k' w‖ ≤ K * (2 * Real.pi * (1 + ℓ ^ 2)) * ε := fun w => by
    refine (hKb hβ.toIsSwitch (fun τ s₀ s₁ h₀ h₁ => hβ.mass_le h₀ h₁) (hk.sub hk')
      (a := R) (A := 2 * Real.pi * (1 + ℓ ^ 2) * ε) (by simp [h0, h0']) (fun s t => ?_)
      w).trans_eq (by ring)
    rw [switchedEquation_sub β hk hk', heq, zero_sub, norm_neg,
      show switchedEquation β k' (phase (-s) (-t)) = switchedEquation β k' (phase (-s) (-t)) -
        switchedEquation β' k' (phase (-s) (-t)) by rw [hk'eq, sub_zero],
      switchedEquation_sub_switch, norm_cylinder_coupling]
    by_cases hs : R - ℓ ≤ s ∧ s ≤ R
    · rw [le_div_iff₀ (by positivity)]
      obtain ⟨e0, e1⟩ := endWeight_mem s
      have h1 : endWeight s ^ 2 * (1 + (s - R) ^ 2) ≤ 1 + ℓ ^ 2 := by
        nlinarith [pow_le_one₀ e0.le e1.le (n := 2), hs.1, hs.2]
      calc 2 * Real.pi * endWeight s ^ 2 * |β' _ - β _| * ‖k' (phase (-s) (-t))‖ *
            (1 + (s - R) ^ 2)
          = 2 * Real.pi * (endWeight s ^ 2 * (1 + (s - R) ^ 2)) *
            (|β' _ - β _| * ‖k' (phase (-s) (-t))‖) := by ring
        _ ≤ _ := by
          gcongr
          exact (mul_le_of_le_one_right (abs_nonneg _) (hle _)).trans
            (abs_sub_comm (β _) _ ▸ hε _)
    · have e : β (phase (-s) (-t)) = β' (phase (-s) (-t)) := by
        rcases not_and_or.1 hs with h | h
        · rw [hβ.eq_one_of_le s t (le_of_not_ge h), hβ'.eq_one_of_le s t (le_of_not_ge h)]
        · rw [hβ.eq_zero_of_le s t (le_of_not_ge h), hβ'.eq_zero_of_le s t (le_of_not_ge h)]
      simp [e]
      positivity
  refine ⟨fun w => ?_, fun s t hs => ?_⟩
  · linarith [norm_le_norm_add_norm_sub' (k w) (k' w), hle w, hd w]
  · have h := abs_le.1 ((Complex.abs_re_le_norm _).trans (hd (phase (-s) (-t))))
    simp only [Complex.sub_re] at h
    linarith [hge s t hs, h.1]

/-- **Solutions for a switch far out** are near those of the Cauchy-Riemann equation, up to the
kernel. -/
theorem exists_response_bound {ℓ c : ℝ} (hℓ : 0 < ℓ) (hc : 0 < c) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {β : ℂ → ℝ} {R C : ℝ} {h h' k : ℂ → ℂ}, IsFarSwitch β R ℓ → IsPlaneSection h →
      IsPlaneSection h' → IsPlaneSection k → (k 0).re = 1 →
      (∀ w, switchedEquation β k w = 0) →
      (∀ w, switchedEquation β h w = switchedEquation (fun _ => 1) h' w) →
      (∀ s t, ‖h' (phase (-s) (-t))‖ ≤ C * Real.exp (-c * s)) →
      ∀ w, ‖h w - h' w - (((h 0).re - (h' 0).re : ℝ) : ℂ) * k w‖ ≤
        K * (C * Real.exp (-(c / 2) * (R - ℓ))) := by
  obtain ⟨K, hK, hKb⟩ := exists_bump_bound (B := 2 * Real.pi * ℓ) (by positivity)
  refine ⟨K * (2 * Real.pi * (1 + 8 / c ^ 2)), by positivity,
    fun {β R C h h' k} hβ hh hh' hk hk0 hkeq heq hC w => ?_⟩
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0 0)
  set r := (h 0).re - (h' 0).re
  have hv : IsPlaneSection fun x => (h x - h' x) + ((-r : ℝ) : ℂ) * k x :=
    (hh.sub hh').combination hk _
  have e : h w - h' w - (r : ℂ) * k w = (h w - h' w) + ((-r : ℝ) : ℂ) * k w := by
    push_cast; ring
  rw [e]
  refine (hKb hβ.toIsSwitch (fun τ s₀ s₁ h₀ h₁ => hβ.mass_le h₀ h₁) hv
    (a := 0) (A := 2 * Real.pi * (1 + 8 / c ^ 2) * (C * Real.exp (-(c / 2) * (R - ℓ))))
    (by simp [r, hk0]) (fun s t => ?_) w).trans_eq (by ring)
  rw [switchedEquation_combination β ((hh.sub hh').1.differentiable (by simp))
      (hk.1.differentiable (by simp)), hkeq, mul_zero, add_zero, switchedEquation_sub β hh hh',
    heq, switchedEquation_sub_switch, norm_cylinder_coupling, sub_zero]
  set x := phase (-s) (-t)
  rcases le_or_gt s (R - ℓ) with hs | hs
  · rw [hβ.eq_one_of_le s t hs]
    simp
    positivity
  · rw [le_div_iff₀ (by positivity)]
    have hs0 : 0 ≤ s := (sub_nonneg.2 hβ.length_le).trans hs.le
    obtain ⟨g0, g1⟩ := hβ.mem x
    obtain ⟨e0, e1⟩ := endWeight_mem s
    have h1 : Real.exp (-c * s) * (1 + s ^ 2) ≤
        (1 + 8 / c ^ 2) * Real.exp (-(c / 2) * (R - ℓ)) := by
      have h2 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ c / 2 * s by positivity)
      have h3 : 1 + s ^ 2 ≤ (1 + 8 / c ^ 2) * Real.exp (c / 2 * s) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
        have : 8 / c ^ 2 * ((c / 2 * s) ^ 2 / 2) = s ^ 2 := by field_simp; ring
        nlinarith [show 0 ≤ c / 2 * s by positivity, show 0 ≤ 8 / c ^ 2 by positivity,
          mul_nonneg (show 0 ≤ 8 / c ^ 2 by positivity) (show 0 ≤ c / 2 * s by positivity)]
      refine (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans ?_
      rw [mul_left_comm, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity)
    have hd : endWeight s ^ 2 * |β x - 1| ≤ 1 :=
      mul_le_one₀ (pow_le_one₀ e0.le e1.le) (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
    calc 2 * Real.pi * endWeight s ^ 2 * |β x - 1| * ‖h' x‖ * (1 + s ^ 2)
        ≤ 2 * Real.pi * (1 * (C * Real.exp (-c * s))) * (1 + s ^ 2) := by
          rw [mul_assoc (2 * Real.pi) (endWeight s ^ 2), mul_assoc (2 * Real.pi)]
          gcongr
          exact hC s t
      _ ≤ 2 * Real.pi * (1 + 8 / c ^ 2) * (C * Real.exp (-(c / 2) * (R - ℓ))) := by
          rw [one_mul, show 2 * Real.pi * (C * Real.exp (-c * s)) * (1 + s ^ 2) =
            2 * Real.pi * C * (Real.exp (-c * s) * (1 + s ^ 2)) by ring]
          refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
          ring

end FarFloer.Taubes.HyperboloidPlane

end
