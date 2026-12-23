/-
Solutions of the plane equations of the hyperboloid.
-/
import Canon.Lemmas.FloerApplications.Taubes.HyperbolicEquation
import Canon.Lemmas.FloerApplications.Taubes.PlanePullback
import Canon.Lemmas.FloerApplications.Taubes.PlaneRegularity
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.Liouville

/-!
# Solving the plane equations

For a switch that vanishes far out, the equation and the real part at the origin have at most one
solution, and exactly one where the switch depends on `|w|` alone: the cylinder solver gives a
solution with a weight, which extends smoothly over the origin.  The Cauchy-Riemann equation has
exactly one decaying solution.

## Main results

* `FarFloer.Taubes.HyperboloidPlane.IsSwitch.eq_zero`: uniqueness.
* `FarFloer.Taubes.HyperboloidPlane.IsSwitch.exists_solution`: existence for radial switches.
* `FarFloer.Taubes.HyperboloidPlane.IsSwitch.exists_kernel`: the kernel for radial switches.
* `FarFloer.Taubes.HyperboloidPlane.exists_dbar_solution`: the Cauchy-Riemann equation.
-/

open scoped ContDiff Topology ComplexConjugate
open Set Filter MeasureTheory EmbeddedContact.Hyperboloid

noncomputable section

namespace FarFloer.Taubes.HyperboloidPlane

/-- The left side of the equation deformed by `β`. -/
def switchedEquation (β : ℂ → ℝ) (h : ℂ → ℂ) (w : ℂ) : ℂ :=
  planeEquation h w - (β w : ℂ) * (coupling w * conj (h w))

/-- A smooth switch with values in `[0, 1]` that vanishes above the height `T` of the cylinder. -/
structure IsSwitch (β : ℂ → ℝ) (T : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ β
  mem : ∀ w, 0 ≤ β w ∧ β w ≤ 1
  nonneg : 0 ≤ T
  eq_zero_of_le : ∀ s t, T ≤ s → β (phase (-s) (-t)) = 0

theorem switchedEquation_one (h : ℂ → ℂ) (w : ℂ) :
    switchedEquation (fun _ => 1) h w = fderiv ℝ h w 1 + Complex.I * fderiv ℝ h w Complex.I := by
  simp [switchedEquation, planeEquation]

theorem contDiff_coupling : ContDiff ℝ ∞ coupling := by
  have hn : ContDiff ℝ ∞ Complex.normSq := by
    simp only [funext Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact contDiff_id.mul (Complex.ofRealCLM.contDiff.comp
    (hn.div ((contDiff_const.add hn).pow 2) fun w =>
      pow_ne_zero 2 (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg w)).ne'))

/-- The equation is linear over the reals. -/
theorem switchedEquation_combination (β : ℂ → ℝ) {h k : ℂ → ℂ} (hh : Differentiable ℝ h)
    (hk : Differentiable ℝ k) (r : ℝ) (w : ℂ) :
    switchedEquation β (fun x => h x + (r : ℂ) * k x) w =
      switchedEquation β h w + (r : ℂ) * switchedEquation β k w := by
  have e : fderiv ℝ (fun x => h x + (r : ℂ) * k x) w = fderiv ℝ h w + (r : ℂ) • fderiv ℝ k w :=
    ((hh w).hasFDerivAt.fun_add ((hk w).hasFDerivAt.const_mul _)).fderiv
  simp only [switchedEquation, planeEquation, e, add_apply, smul_apply, smul_eq_mul, map_add,
    map_mul, Complex.conj_ofReal]
  ring

theorem IsPlaneSection.combination {h k : ℂ → ℂ} (hh : IsPlaneSection h) (hk : IsPlaneSection k)
    (r : ℝ) : IsPlaneSection fun w => h w + (r : ℂ) * k w := by
  obtain ⟨hs, δ, hδ, C, hC⟩ := hh
  obtain ⟨ks, ε, hε, D, hD⟩ := hk
  refine ⟨hs.add (contDiff_const.mul ks), min δ ε, lt_min hδ hε, |C| + |r| * |D|, fun w => ?_⟩
  have hl := log_size_nonneg w
  have h1 : ∀ {a : ℝ}, min δ ε ≤ a →
      Real.exp (-a * Real.log (size w)) ≤ Real.exp (-min δ ε * Real.log (size w)) := fun ha =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg ha) hl)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, add_mul, mul_assoc |r|]
  exact add_le_add ((hC w).trans (mul_le_mul (le_abs_self C) (h1 (min_le_left _ _))
      (Real.exp_pos _).le (abs_nonneg C)))
    (mul_le_mul_of_nonneg_left ((hD w).trans (mul_le_mul (le_abs_self D) (h1 (min_le_right _ _))
      (Real.exp_pos _).le (abs_nonneg D))) (abs_nonneg r))

/-- The right-hand side on the cylinder. -/
def pullbackTarget (f : ℂ → ℂ) (s t : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ) * conj (phase (-s) (-t)) * f (phase (-s) (-t))

theorem isPeriodicField_pullbackTarget {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    IsPeriodicField (pullbackTarget f) := by
  have h := isPeriodicField_pullback (h := fun w => ((2 * Real.pi : ℝ) : ℂ) * conj w * f w)
    ((contDiff_const.mul Complex.conjCLE.contDiff).mul hf)
  exact h

/-- A target on the cylinder decays exponentially at both ends. -/
theorem IsPlaneTarget.exists_exp_bound {f : ℂ → ℂ} (hf : IsPlaneTarget f) :
    ∃ ε > 0, ε ≤ 1 / 2 ∧ ∀ w : ℝ, 0 < w → w ≤ ε →
      ∃ C : ℝ, ∀ s t, ‖(Real.exp (w * s) : ℂ) * pullbackTarget f s t‖ ≤ C := by
  obtain ⟨-, δ, hδ, C, hC⟩ := hf
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 0)
    simpa [size_zero] using this
  refine ⟨min (1 / 2) (2 * Real.pi * δ), lt_min (by norm_num) (by positivity), min_le_left _ _,
    fun w hw hw' => ⟨2 * Real.pi * C, fun s t => ?_⟩⟩
  set x := phase (-s) (-t)
  rw [pullbackTarget, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg Real.two_pi_pos.le, norm_cylinderPoint]
  have h1 : 2 * Real.pi * s ≤ Real.log (size x) := le_log_size s t
  have h0 := log_size_nonneg x
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC x) (by positivity))
    (Real.exp_pos _).le).trans ?_
  rw [div_eq_mul_inv, ← Real.exp_log (inv_pos.2 (size_pos x)), Real.log_inv,
    show Real.exp (w * s) * (2 * Real.pi * Real.exp (2 * Real.pi * s) *
      (C * Real.exp (-δ * Real.log (size x)) * Real.exp (-Real.log (size x)))) =
      2 * Real.pi * C * (Real.exp (w * s) * Real.exp (2 * Real.pi * s) *
        Real.exp (-δ * Real.log (size x)) * Real.exp (-Real.log (size x))) by ring,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  have hw2 : w ≤ 2 * Real.pi * δ := hw'.trans (min_le_right _ _)
  rcases le_total s 0 with hs | hs
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hw.le hs,
      mul_nonpos_of_nonneg_of_nonpos Real.two_pi_pos.le hs, mul_nonneg hδ.le h0]
  · nlinarith [mul_le_mul_of_nonneg_right hw2 hs, mul_le_mul_of_nonneg_left h1 hδ.le]

/-- **A solution with a weight on the cylinder comes from the plane.** -/
theorem exists_planeSection_of_cylinder {β : ℂ → ℝ} (hβ : ContDiff ℝ ∞ β) {f : ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f) {u : ℝ → ℝ → ℂ} (hu : IsPeriodicField u) {w C : ℝ} (hw : 0 < w)
    (hw' : w ≤ 1 / 2) (hb : ∀ s t, ‖u s t‖ ≤ C * Real.exp (-w * s))
    (heq : ∀ s t, dbarField u s t + ((2 * Real.pi * (1 - β (phase (-s) (-t))) * endWeight s ^ 2 :
      ℝ) : ℂ) * conj (u s t) = pullbackTarget f s t) :
    ∃ h, IsPlaneSection h ∧ (∀ x, switchedEquation β h x = f x) ∧ pullback h = u := by
  obtain ⟨h, hh, hpull, heqh⟩ := exists_contDiff_of_cylinder hf
    (μ := fun x => ((1 - β x : ℝ) : ℂ) * coupling x)
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hβ)).mul contDiff_coupling) hu hw.le hw'
    (fun s t _ => hb s t) fun s t => by
      have e := heq s t
      rw [pullbackTarget] at e
      have h1 := conj_cylinderPoint_mul_coupling s t
      push_cast at h1 e ⊢
      linear_combination e + (1 - (β (phase (-s) (-t)) : ℂ)) * conj (u s t) * h1
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb 0 0)
    simpa using this
  refine ⟨h, ⟨hh, ?_⟩, fun x => ?_, funext₂ hpull⟩
  · obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hh.continuous.continuousOn
    have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by simp))
    refine ⟨w / (2 * Real.pi), by positivity, (A + C) * 2, fun x => ?_⟩
    have hl := log_size_nonneg x
    have hlog : Real.log 2 ≤ 1 :=
      (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
    have hk : w / (2 * Real.pi) ≤ 1 / 2 :=
      (div_le_self hw.le (by linarith [Real.pi_gt_three])).trans hw'
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · refine (hA x (by simpa using hx)).trans ?_
      have h2 : Real.exp (-Real.log 2) ≤ Real.exp (-(w / (2 * Real.pi)) * Real.log (size x)) := by
        refine Real.exp_le_exp.2 ?_
        have : size x ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by
          rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg x]⟩
        nlinarith [Real.log_le_log (size_pos x) this]
      rw [Real.exp_neg, Real.exp_log two_pos] at h2
      nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ (A + C) * 2 by positivity)]
    · obtain ⟨s, t, rfl⟩ := exists_cylinderPoint (norm_pos_iff.1 (zero_lt_one.trans hx))
      rw [hpull]
      refine (hb s t).trans ?_
      have hs : Real.log (size (phase (-s) (-t))) ≤ Real.log 2 + 2 * Real.pi * s := by
        rw [← Real.log_exp (2 * Real.pi * s), ← Real.log_mul two_ne_zero (Real.exp_pos _).ne',
          ← norm_cylinderPoint s t]
        exact Real.log_le_log (size_pos _) (Real.sqrt_le_iff.2 ⟨by positivity, by
          rw [Complex.normSq_eq_norm_sq]; nlinarith⟩)
      have h2 : Real.exp (-w * s) ≤ Real.exp (Real.log 2 +
          -(w / (2 * Real.pi)) * Real.log (size (phase (-s) (-t)))) := by
        refine Real.exp_le_exp.2 ?_
        have e : w / (2 * Real.pi) * (2 * Real.pi * s) = w * s := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ w / (2 * Real.pi) by positivity),
          Real.log_nonneg one_le_two]
      rw [Real.exp_add, Real.exp_log two_pos] at h2
      refine (mul_le_mul_of_nonneg_left h2 hC0).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA0) (by positivity)
  · rw [switchedEquation, planeEquation, ← heqh x]
    push_cast
    ring

/-! ### Switches -/

namespace IsSwitch

variable {β : ℂ → ℝ} {T : ℝ} (hβ : IsSwitch β T)

include hβ

/-- The bound for a switch. -/
theorem exists_bound : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {h : ℂ → ℂ} {f₁ f₂ : ℝ}, IsPlaneSection h → (h 0).re = 0 →
      (∃ φ : ℝ → ℝ, Continuous φ ∧ (∀ s, φ s ≤ f₂) ∧
        (∀ s₀ s₁, s₀ ≤ s₁ → ∫ s in s₀..s₁, φ s ≤ f₁) ∧
        ∀ s t, 2 * Real.pi * ‖phase (-s) (-t)‖ *
          ‖switchedEquation β h (phase (-s) (-t))‖ ≤ φ s) →
      ∀ w, ‖h w‖ ≤ K * (f₁ + f₂) := by
  have := hβ.nonneg
  obtain ⟨K, hK, hb⟩ := exists_plane_bound (B := 2 * Real.pi * (1 + T)) (by positivity)
  exact ⟨K, hK, fun {h f₁ f₂} hh h0 hs => hb hβ.contDiff.continuous hβ.mem hβ.nonneg
    hβ.eq_zero_of_le (fun τ s₀ s₁ h₀ h₁ =>
      mass_le hβ.contDiff.continuous hβ.mem h₀ h₁ hβ.nonneg) hh h0 hs⟩

/-- **Uniqueness.** -/
theorem eq_zero {h : ℂ → ℂ} (hh : IsPlaneSection h) (h0 : (h 0).re = 0)
    (heq : ∀ w, switchedEquation β h w = 0) : h = 0 := by
  obtain ⟨K, -, hb⟩ := hβ.exists_bound
  funext w
  have := hb hh h0 (f₁ := 0) (f₂ := 0) ⟨fun _ => 0, continuous_const, fun _ => le_rfl,
    fun _ _ _ => by simp, fun s t => by rw [heq]; simp⟩ w
  simpa using this

/-- The profile of a switch along the positive axis. -/
theorem isProfile : Hyperbolic.IsProfile
    (fun s => (1 - β (phase (-s) 0)) * endWeight s ^ 2) (1 + T + T) := by
  have hT := hβ.nonneg
  have hb : ContDiff ℝ ∞ fun s : ℝ => β (phase (-s) 0) := by
    have h := hβ.contDiff.comp (contDiff_cylinderPoint.comp
      (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ)))))
    simpa [Function.comp_def] using h
  have hm : ∀ s, 0 ≤ (1 - β (phase (-s) 0)) * endWeight s ^ 2 ∧
      (1 - β (phase (-s) 0)) * endWeight s ^ 2 ≤ endWeight s := fun s => by
    obtain ⟨e0, e1⟩ := endWeight_mem s
    obtain ⟨g0, g1⟩ := hβ.mem (phase (-s) 0)
    exact ⟨mul_nonneg (by linarith) (sq_nonneg _),
      (mul_le_of_le_one_left (sq_nonneg _) (by linarith)).trans (by nlinarith)⟩
  refine ⟨(contDiff_const.sub hb).mul (contDiff_endWeight.pow 2), fun s =>
    ⟨(hm s).1, (hm s).2.trans (endWeight_mem s).2.le⟩, fun s => ?_⟩
  set a := fun s => (1 - β (phase (-s) 0)) * endWeight s ^ 2
  have hac : Continuous a :=
    (continuous_const.sub hb.continuous).mul (contDiff_endWeight.continuous.pow 2)
  have hqc := contDiff_endWeight.continuous
  rcases le_total s 0 with hs | hs
  · rw [max_eq_right hs, sub_zero, intervalIntegral.integral_symm, abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg hs fun x _ => (hm x).1)]
    refine (intervalIntegral.integral_mono_on hs (hac.intervalIntegrable _ _)
      (hqc.intervalIntegrable _ _) fun x _ => (hm x).2).trans ((integral_endWeight_le hs).trans ?_)
    simp
    linarith
  · rw [max_eq_left hs, abs_le]
    have hup : ∫ x in (0 : ℝ)..s, a x ≤ s := by
      refine (intervalIntegral.integral_mono_on hs (hac.intervalIntegrable _ _)
        (intervalIntegrable_const (c := (1 : ℝ))) fun x _ =>
          (hm x).2.trans (endWeight_mem x).2.le).trans_eq (by simp)
    refine ⟨?_, by linarith⟩
    -- `1 - a ≤ b + 2 (1 - q)`
    have hlow : ∫ x in (0 : ℝ)..s, (1 - a x) ≤ 1 + T + T := by
      have hd : ∀ x, HasDerivAt
          (fun x => -(Real.log (1 + Real.exp (-(4 * Real.pi * x))) / (2 * Real.pi)))
          (2 * (1 - endWeight x)) x := fun x => by
        refine (((((hasDerivAt_id' x).const_mul (4 * Real.pi)).fun_neg.exp).const_add 1).log
          (by positivity) |>.div_const (2 * Real.pi)).fun_neg.congr_deriv ?_
        have : Real.exp (-(4 * Real.pi * x)) = (Real.exp (4 * Real.pi * x))⁻¹ := Real.exp_neg _
        rw [endWeight, this]
        field_simp
        ring
      have hbi : Continuous fun x => β (phase (-x) 0) := hb.continuous
      have h2i : Continuous fun x => 2 * (1 - endWeight x) :=
        continuous_const.mul (continuous_const.sub hqc)
      refine (intervalIntegral.integral_mono_on hs
        ((continuous_const.sub hac).intervalIntegrable _ _)
        ((hbi.intervalIntegrable _ _).add (h2i.intervalIntegrable _ _))
        fun x _ => ?_).trans ?_
      · obtain ⟨e0, e1⟩ := endWeight_mem x
        obtain ⟨g0, g1⟩ := hβ.mem (phase (-x) 0)
        have : (1 - β (phase (-x) 0)) * endWeight x ^ 2 ≥
            endWeight x ^ 2 - β (phase (-x) 0) := by
          nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ e0.le e1.le (n := 2)) g0]
        show 1 - (1 - β (phase (-x) 0)) * endWeight x ^ 2 ≤
          β (phase (-x) 0) + 2 * (1 - endWeight x)
        nlinarith [sq_nonneg (1 - endWeight x)]
      rw [intervalIntegral.integral_add (hbi.intervalIntegrable _ _)
        (h2i.intervalIntegrable _ _), add_comm (1 + T),
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ => hd x) (h2i.intervalIntegrable _ _)]
      refine add_le_add ?_ ?_
      · rw [← intervalIntegral.integral_add_adjacent_intervals (b := min s T)
          (hbi.intervalIntegrable _ _) (hbi.intervalIntegrable _ _)]
        have h1 : ∫ x in (0 : ℝ)..min s T, β (phase (-x) 0) ≤ T := by
          refine (intervalIntegral.integral_mono_on (le_min hs hT) (hbi.intervalIntegrable _ _)
            (intervalIntegrable_const (c := (1 : ℝ))) fun x _ => (hβ.mem _).2).trans ?_
          simp
        have h2 : ∫ x in min s T..s, β (phase (-x) 0) = 0 := by
          rcases le_total s T with h | h
          · rw [min_eq_left h, intervalIntegral.integral_same]
          · rw [min_eq_right h, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))
              fun x hx => ?_]
            · simp
            · rw [uIcc_of_le h] at hx
              show β (phase (-x) 0) = 0
              simpa using hβ.eq_zero_of_le x 0 hx.1
        linarith
      · have h1 : (0 : ℝ) ≤ Real.log (1 + Real.exp (-(4 * Real.pi * s))) / (2 * Real.pi) :=
          div_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (-(4 * Real.pi * s))]))
            Real.two_pi_pos.le
        have h2 : Real.log 2 / (2 * Real.pi) ≤ 1 := (div_le_one Real.two_pi_pos).2
          ((Real.log_le_sub_one_of_pos two_pos).trans (by linarith [Real.pi_gt_three]))
        norm_num at h2 ⊢
        linarith
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hac.intervalIntegrable _ _)] at hlow
    simp at hlow
    linarith

variable (hrad : ∀ s t, β (phase (-s) (-t)) = β (phase (-s) 0))

include hrad

/-- **The kernel.** -/
theorem exists_kernel : ∃ k, IsPlaneSection k ∧ (∀ w, switchedEquation β k w = 0) ∧
    0 < (k 0).re ∧ (∀ w, w ≠ 0 → 0 < (k w).re) ∧ pullback k = fun s _ =>
      (((Hyperbolic.factor (fun x => (1 - β (phase (-x) 0)) * endWeight x ^ 2) s)⁻¹ : ℝ) : ℂ) := by
  have ha := hβ.isProfile
  set a := fun s => (1 - β (phase (-s) 0)) * endWeight s ^ 2
  set u : ℝ → ℝ → ℂ := fun s _ => (((Hyperbolic.factor a s)⁻¹ : ℝ) : ℂ)
  have hu : IsPeriodicField u := ⟨Complex.ofRealCLM.contDiff.comp
    ((ha.contDiff_factor.comp contDiff_fst).inv fun q => (Hyperbolic.factor_pos a q.1).ne'),
    fun _ _ => rfl⟩
  set D := Real.exp (2 * Real.pi * (1 + T + T))
  have hbd : ∀ s t, ‖u s t‖ ≤ D * Real.exp (-(1 / 2) * s) ∧ (s ≤ 0 → D⁻¹ ≤ (u s t).re) :=
    fun s t => by
      obtain ⟨h1, h2⟩ := ha.factor_mem s
      have hp := Hyperbolic.factor_pos a s
      refine ⟨?_, fun hs => ?_⟩
      · rw [show u s t = (((Hyperbolic.factor a s)⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real,
          Real.norm_of_nonneg (inv_pos.2 hp).le, inv_le_iff_one_le_mul₀ hp]
        refine le_trans ?_ (le_of_eq (show Real.exp (-(1 / 2) * s) *
          (D * Hyperbolic.factor a s) = _ by ring))
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        rcases le_total 0 s with hs | hs
        · rw [max_eq_left hs]; nlinarith [Real.pi_gt_three]
        · rw [max_eq_right hs]; nlinarith
      · rw [max_eq_right hs, mul_zero, Real.exp_zero, mul_one] at h2
        exact inv_anti₀ hp h2
  obtain ⟨k, hk, hkeq, hpull⟩ := exists_planeSection_of_cylinder hβ.contDiff
    (contDiff_const (c := (0 : ℂ))) hu (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
    (fun s t => (hbd s t).1) fun s t => by
      have e1 : timeDerivative u s t = _ :=
        ((ha.hasDerivAt_factor s).fun_inv (Hyperbolic.factor_pos a s).ne').ofReal_comp.deriv
      have e2 : circleDerivative u s t = 0 := deriv_const _ _
      rw [dbarField, e1, e2, hrad s t, pullbackTarget, mul_zero, mul_zero, add_zero,
        show u s t = (((Hyperbolic.factor a s)⁻¹ : ℝ) : ℂ) from rfl, Complex.conj_ofReal,
        ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_eq_zero]
      simp only [a]
      field_simp
      ring
  refine ⟨k, hk, hkeq, ?_, fun w hw => ?_, hpull⟩
  · refine lt_of_lt_of_le (inv_pos.2 (Real.exp_pos (2 * Real.pi * (1 + T + T)))) (ge_of_tendsto
      ((Complex.continuous_re.tendsto _).comp hk.limits.1) ?_)
    filter_upwards [tendsto_fst.eventually (eventually_le_atBot (0 : ℝ))] with q hq
    simp only [Function.comp_apply, hpull]
    exact (hbd q.1 q.2).2 hq
  · obtain ⟨s, t, rfl⟩ := exists_cylinderPoint hw
    have h := congrFun (congrFun hpull s) t
    simp only [pullback] at h
    rw [h]
    simpa [u] using Hyperbolic.factor_pos a s

/-- **Existence.** -/
theorem exists_solution {f : ℂ → ℂ} (hf : IsPlaneTarget f) (y : ℝ) :
    ∃ h, IsPlaneSection h ∧ (h 0).re = y ∧ ∀ w, switchedEquation β h w = f w := by
  have ha := hβ.isProfile
  obtain ⟨ε, hε, hε', hb⟩ := hf.exists_exp_bound
  obtain ⟨C, hC⟩ := hb ε hε le_rfl
  have hF := isPeriodicField_pullbackTarget hf.1
  obtain ⟨v, hv, ⟨B, hB⟩, hv'⟩ := Hyperbolic.exists_bounded_solution ha hε hε'
    (operator_exp_mul hF ε 0 0 0).1 hC
  have hx := fun s t => operator_exp_mul hv (-ε) 0 s t
  obtain ⟨h₀, hh₀, heq₀, -⟩ := exists_planeSection_of_cylinder hβ.contDiff hf.1
    (u := fun s t => (Real.exp (-ε * s) : ℂ) * v s t) (hx 0 0).1 hε hε' (C := B)
    (fun s t => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB s t) (Real.exp_pos _).le) fun s t => by
      have h := (hx s t).2
      have h2 := hv' s t
      have e : (Real.exp (-ε * s) : ℂ) * (Real.exp (ε * s) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
          Complex.ofReal_one]
      rw [dbarField, hrad s t]
      simp only [map_mul, Complex.conj_ofReal] at h h2 ⊢
      push_cast [-Complex.ofReal_exp] at h h2 ⊢
      linear_combination h + (Real.exp (-ε * s) : ℂ) * h2 + pullbackTarget f s t * e
  obtain ⟨k, hk, hkeq, hk0, -⟩ := hβ.exists_kernel hrad
  set r := (y - (h₀ 0).re) / (k 0).re
  refine ⟨fun w => h₀ w + (r : ℂ) * k w, hh₀.combination hk r, ?_, fun w => ?_⟩
  · simp only [Complex.add_re, Complex.re_ofReal_mul, r]
    field_simp
    ring
  · rw [switchedEquation_combination β (hh₀.1.differentiable (by simp))
      (hk.1.differentiable (by simp)), heq₀, hkeq, mul_zero, add_zero]

end IsSwitch

/-- **The Cauchy-Riemann equation has a decaying solution.** -/
theorem exists_dbar_solution {f : ℂ → ℂ} (hf : IsPlaneTarget f) :
    ∃ h, IsPlaneSection h ∧ ∀ w, switchedEquation (fun _ => 1) h w = f w := by
  obtain ⟨ε, hε, hε', hb⟩ := hf.exists_exp_bound
  obtain ⟨C, hC⟩ := hb ε hε le_rfl
  have hF := isPeriodicField_pullbackTarget hf.1
  have hne : ∀ n : ℤ, -ε ≠ 2 * Real.pi * n := fun n h => by
    rcases le_or_gt 0 n with h0 | h0
    · have : (0 : ℝ) ≤ n := Int.cast_nonneg h0
      nlinarith [Real.pi_pos]
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      nlinarith [Real.pi_gt_three]
  obtain ⟨v, hv, ⟨B, hB⟩, hv'⟩ := Taubes.exists_bounded_solution hne
    (operator_exp_mul hF ε 0 0 0).1 hC
  have hx := fun s t => operator_exp_mul hv (-ε) 0 s t
  obtain ⟨h, hh, heq, -⟩ := exists_planeSection_of_cylinder (β := fun _ => 1) contDiff_const hf.1
    (u := fun s t => (Real.exp (-ε * s) : ℂ) * v s t) (hx 0 0).1 hε hε' (C := B)
    (fun s t => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB s t) (Real.exp_pos _).le) fun s t => by
      have h := (hx s t).2
      have h2 := hv' s t
      have e : (Real.exp (-ε * s) : ℂ) * (Real.exp (ε * s) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
          Complex.ofReal_one]
      rw [dbarField]
      push_cast [-Complex.ofReal_exp] at h h2 ⊢
      linear_combination h + (Real.exp (-ε * s) : ℂ) * h2 + pullbackTarget f s t * e
  exact ⟨h, hh, heq⟩

/-- The only decaying solution without a right-hand side is zero. -/
theorem eq_zero_of_dbar {h : ℂ → ℂ} (hh : IsPlaneSection h)
    (heq : ∀ w, switchedEquation (fun _ => 1) h w = 0) : h = 0 := by
  obtain ⟨hbot, htop, M, hM⟩ := hh.limits
  have hd : Differentiable ℂ h := fun w => by
    refine differentiableAt_complex_iff_differentiableAt_real.2
      ⟨hh.1.differentiable (by simp) w, ?_⟩
    have e := heq w
    rw [switchedEquation_one] at e
    rw [smul_eq_mul]
    linear_combination -Complex.I * e + (fderiv ℝ h w Complex.I) * Complex.I_mul_I
  have hbd : Bornology.IsBounded (range h) := by
    refine (isBounded_iff_forall_norm_le (E := ℂ)).2 ⟨max M ‖h 0‖, ?_⟩
    rintro _ ⟨w, rfl⟩
    rcases eq_or_ne w 0 with rfl | hw
    · exact le_max_right _ _
    · obtain ⟨s, t, rfl⟩ := exists_cylinderPoint hw
      exact (hM s t).trans (le_max_left _ _)
  funext w
  have h0 : Tendsto (fun q : ℝ × ℝ => h w) (atTop ×ˢ ⊤) (𝓝 0) :=
    htop.congr' (Eventually.of_forall fun q => hd.apply_eq_apply_of_bounded hbd _ _)
  exact tendsto_nhds_unique tendsto_const_nhds h0

end FarFloer.Taubes.HyperboloidPlane

end
