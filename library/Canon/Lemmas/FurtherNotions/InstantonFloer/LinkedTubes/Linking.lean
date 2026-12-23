/-
The two tubes in the flat three-torus are linked.
-/
import Canon.Lemmas.FurtherNotions.InstantonFloer.LinkedTubes.Datum
import Canon.Lemmas.FurtherNotions.InstantonFloer.LinkedTubes.Waves

/-!
# Linked tubes

A one-form on the space `ℝ³` changes its sign along the second period.  If its curl is a density on
the circles of the two tubes, then its integral round each circle of the one tube is the total
density on the other: the circles are linked once.

## Main definition

* `FurtherNotions.InstantonFloer.LinkedTubes.testForm`: one-forms with their curl near one circle.

## Main result

* `FurtherNotions.InstantonFloer.LinkedTubes.loopIntegral_eq_of_curl`: the linking of the tubes.
-/

open scoped Manifold ContDiff
open Set MeasureTheory InstantonWeb InstantonWeb.FlatModel GaugeAnalysis

noncomputable section

namespace FurtherNotions.InstantonFloer.LinkedTubes

/-- **An integral over the unit cube** as three integrals over the unit interval. -/
theorem setIntegral_cube {f : Coord 3 → ℝ} (hf : Continuous f) :
    ∫ x in {x : Coord 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, f x =
      ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, f !₂[a, b, c] := by
  let e : ℝ × ℝ × ℝ ≃ᵐ Coord 3 :=
    (((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo fun _ => ℝ).symm).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm).trans
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have he : MeasurePreserving e := 
    (((MeasurePreserving.id volume).prod ((volume_preserving_piFinTwo fun _ => ℝ).symm _)).trans
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm _)).trans
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  have h1 (a b c : ℝ) : e (a, b, c) = !₂[a, b, c] := by
    ext i
    fin_cases i <;> rfl
  have h2 : e ⁻¹' {x : Coord 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1} = Ico 0 1 ×ˢ Ico 0 1 ×ˢ Ico 0 1 := by
    ext ⟨a, b, c⟩
    simp [h1, Fin.forall_fin_succ]
  have h3 := he.setIntegral_preimage_emb e.measurableEmbedding f
    {x : Coord 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}
  rw [← h3, h2]
  have h4 : Continuous fun q : ℝ × ℝ × ℝ => f !₂[q.1, q.2.1, q.2.2] := by fun_prop
  have h5 (g : ℝ → ℝ) : ∫ a in Ico (0 : ℝ) 1, g a = ∫ a in (0 : ℝ)..1, g a := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ico_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
  have h6 : IntegrableOn (fun q : ℝ × ℝ × ℝ => f (e q)) (Ico 0 1 ×ˢ Ico 0 1 ×ˢ Ico 0 1) := by
    refine ((h4.continuousOn.integrableOn_compact (K := Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1)
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set ?_).congr_fun
        (fun q _ => congrArg f (h1 _ _ _).symm) (by measurability)
    gcongr <;> exact Ico_subset_Icc_self
  refine (setIntegral_prod _ h6).trans ?_
  rw [← h5]
  refine setIntegral_congr_fun measurableSet_Ico fun a _ => ?_
  have h7 : IntegrableOn (fun q : ℝ × ℝ => f (e (a, q))) (Ico 0 1 ×ˢ Ico 0 1) := by
    refine (((h4.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (a, q))).continuousOn
      |>.integrableOn_compact (K := Icc 0 1 ×ˢ Icc 0 1) (isCompact_Icc.prod isCompact_Icc)).mono_set
        ?_).congr_fun (fun q _ => congrArg f (h1 _ _ _).symm) (by measurability)
    gcongr <;> exact Ico_subset_Icc_self
  refine (setIntegral_prod _ h7).trans ?_
  rw [← h5]
  refine setIntegral_congr_fun measurableSet_Ico fun b _ => ?_
  simp only [h1]
  exact h5 fun c => f !₂[a, b, c]

open TwistedTorus (IsSignPeriodic componentSign)

/-- The curl of a one-form on the space. -/
def curl (c : Fin 3 → Coord 3 → ℝ) (μ : Fin 3) (x : Coord 3) : ℝ :=
  pderiv (μ + 1) (c (μ + 2)) x - pderiv (μ + 2) (c (μ + 1)) x

section TestForms

variable (k : Fin 2) (ε : ℝ) (p : ℝ × ℝ)

/-- A wave and a pulse about the circle through the point `p`. -/
def wall (x : Coord 3) : ℝ :=
  wave ε (x 1 - k / 4 * Real.cos (2 * Real.pi * x 0) - p.1) *
    pulse ε (x 2 - k / 4 * Real.sin (2 * Real.pi * x 0) - p.2)

/-- A one-form whose curl is concentrated on the circle through the point `p` and is parallel to
the circles. -/
def testForm : Fin 3 → Coord 3 → ℝ :=
  ![fun x => -(Real.pi * k / 2 * Real.cos (2 * Real.pi * x 0)) * wall k ε p x, 0, wall k ε p]

private theorem contDiff_apply' (i : Fin 3) : ContDiff ℝ ∞ fun x : Coord 3 => x i :=
  contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := i)

theorem contDiff_wall : ContDiff ℝ ∞ (wall k ε p) := by
  have h := contDiff_apply'
  exact (contDiff_wave.comp (((h 1).sub (contDiff_const.mul (Real.contDiff_cos.comp
    (contDiff_const.mul (h 0))))).sub contDiff_const)).mul (contDiff_pulse.comp
      (((h 2).sub (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul (h 0))))).sub
        contDiff_const))

theorem contDiff_testForm (μ : Fin 3) : ContDiff ℝ ∞ (testForm k ε p μ) := by
  have h := contDiff_wall k ε p
  fin_cases μ
  · exact (contDiff_const.mul (Real.contDiff_cos.comp
      (contDiff_const.mul (contDiff_apply' 0)))).neg.mul h
  · exact contDiff_const
  · exact h

private theorem wall_periodic : IsSignPeriodic (componentSign 0) (wall k ε p) := by
  intro z j
  have h0 : (2 : ℝ) * Real.pi * (z 0 + 1) = 2 * Real.pi * z 0 + 2 * Real.pi := by ring
  have h1 (a b c : ℝ) : wave ε (a + 1 - b - c) = -wave ε (a - b - c) := by
    rw [← wave_add_one]
    ring_nf
  have h2 (a b c : ℝ) : pulse ε (a + 1 - b - c) = pulse ε (a - b - c) := by
    rw [← pulse_add_one (s := a - b - c)]
    ring_nf
  fin_cases j <;> simp [wall, componentSign, h0, h1, h2]

theorem isSignPeriodic_testForm (μ : Fin 3) :
    IsSignPeriodic (componentSign 0) (testForm k ε p μ) := by
  intro z j
  have h := wall_periodic k ε p z j
  have h0 : (2 : ℝ) * Real.pi * (z 0 + 1) = 2 * Real.pi * z 0 + 2 * Real.pi := by ring
  have h1 : Real.cos (2 * Real.pi * (z + EuclideanSpace.single j (1 : ℝ)) 0) =
      Real.cos (2 * Real.pi * z 0) := by
    fin_cases j <;> simp [h0]
  fin_cases μ
  · show -(Real.pi * k / 2 * Real.cos (2 * Real.pi * (z + EuclideanSpace.single j (1 : ℝ)) 0)) *
      wall k ε p _ = _ * (-(Real.pi * k / 2 * Real.cos (2 * Real.pi * z 0)) * wall k ε p z)
    rw [h, h1]
    ring
  · exact (mul_zero _).symm
  · exact h

/-- **The curl of a test form.** -/
theorem curl_testForm (μ : Fin 3) (x : Coord 3) :
    curl (testForm k ε p) μ x =
      deriv (wave ε) (x 1 - k / 4 * Real.cos (2 * Real.pi * x 0) - p.1) *
        pulse ε (x 2 - k / 4 * Real.sin (2 * Real.pi * x 0) - p.2) *
          (2 * Real.pi * velocity k (2 * Real.pi * x 0) μ) := by
  have c (j : Fin 3) : HasFDerivAt (fun x : Coord 3 => x j)
      (EuclideanSpace.proj j : Coord 3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj j : Coord 3 →L[ℝ] ℝ).hasFDerivAt
  have h0 := (c 0).const_mul (2 * Real.pi)
  have hw : HasDerivAt (wave ε) _ (x 1 - k / 4 * Real.cos (2 * Real.pi * x 0) - p.1) :=
    ((contDiff_wave (ε := ε)).differentiable (by simp) _).hasDerivAt
  have hp : HasDerivAt (pulse ε) _ (x 2 - k / 4 * Real.sin (2 * Real.pi * x 0) - p.2) :=
    ((contDiff_pulse (ε := ε)).differentiable (by simp) _).hasDerivAt
  have ha : HasFDerivAt (fun x : Coord 3 => x 1 - k / 4 * Real.cos (2 * Real.pi * x 0) - p.1) _ x :=
    ((c 1).sub (h0.cos.const_mul (k / 4 : ℝ))).sub_const p.1
  have hb : HasFDerivAt (fun x : Coord 3 => x 2 - k / 4 * Real.sin (2 * Real.pi * x 0) - p.2) _ x :=
    ((c 2).sub (h0.sin.const_mul (k / 4 : ℝ))).sub_const p.2
  have hwa : HasFDerivAt (fun x : Coord 3 =>
      wave ε (x 1 - k / 4 * Real.cos (2 * Real.pi * x 0) - p.1)) _ x := (hw.comp_hasFDerivAt x ha :)
  have hpb : HasFDerivAt (fun x : Coord 3 =>
      pulse ε (x 2 - k / 4 * Real.sin (2 * Real.pi * x 0) - p.2)) _ x :=
    (hp.comp_hasFDerivAt x hb :)
  have h1 : HasFDerivAt (wall k ε p) _ x := hwa.mul hpb
  have h2 : HasFDerivAt (testForm k ε p 0) _ x := ((h0.cos.const_mul (Real.pi * k / 2)).neg).mul h1
  have h3 : HasFDerivAt (testForm k ε p 1) (0 : Coord 3 →L[ℝ] ℝ) x := hasFDerivAt_const 0 x
  have h4 : HasFDerivAt (testForm k ε p 2) _ x := h1
  have hπ := Real.pi_ne_zero
  fin_cases μ
  · simp [curl, pderiv, h3.fderiv, h4.fderiv, velocity]
    field_simp
  · simp [curl, pderiv, h2.fderiv, h4.fderiv, velocity]
    ring
  · simp [curl, pderiv, h2.fderiv, h3.fderiv, velocity]
    ring

/-- The integral of a test form round the circles of its own tube. -/
theorem loopIntegral_testForm_self (y : EuclideanSpace ℝ (Fin 2)) :
    loopIntegral k (testForm k ε p) y = 0 := by
  have hπ := Real.pi_ne_zero
  refine (intervalIntegral.integral_congr fun t _ => ?_).trans intervalIntegral.integral_zero
  have h1 : 2 * Real.pi * (t / (2 * Real.pi)) = t := by field_simp
  simp [Fin.sum_univ_three, testForm, velocity, point, h1]
  field_simp
  ring

variable {ε}

/-- **The integral of a test form** round the circles of the other tube. -/
theorem loopIntegral_testForm (hε : 0 < ε) (hε' : ε ≤ 1 / 32) {y z : EuclideanSpace ℝ (Fin 2)}
    (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    loopIntegral (k + 1) (testForm k ε (1 / 2 + z 0 / 16, 1 / 2 + z 1 / 16)) y =
      ∫ s in (-(1 / 2) : ℝ)..1 / 2, pulse ε s := by
  have hπ := Real.pi_ne_zero
  have hi (i : Fin 2) : |(y i - z i) / 16| ≤ 1 / 8 := by
    have h1 := (PiLp.norm_apply_le y i).trans hy
    have h2 := (PiLp.norm_apply_le z i).trans hz
    rw [Real.norm_eq_abs] at h1 h2
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    linarith [abs_sub (y i) (z i)]
  rw [← integral_wave_mul_pulse hε hε' (hi 0) (hi 1)]
  fin_cases k
  · refine intervalIntegral.integral_congr fun t _ => ?_
    simp [Fin.sum_univ_three, testForm, wall, velocity, point]
    ring_nf
  · set f : ℝ → ℝ := fun t => wave ε ((y 0 - z 0) / 16 + Real.cos t / 4) *
      pulse ε ((y 1 - z 1) / 16 + Real.sin t / 4) * (Real.cos t / 4)
    have h1 : Function.Periodic f (2 * Real.pi) := fun t => by
      simp only [f, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have h2 : ∫ t in (0 : ℝ)..2 * Real.pi, f t = ∫ t in (0 : ℝ)..2 * Real.pi, f (t + Real.pi) := by
      rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * Real.pi)]
      simpa using h1.intervalIntegral_add_eq 0 Real.pi
    rw [h2]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have h3 : 2 * Real.pi * (t / (2 * Real.pi)) = t := by field_simp
    simp [Fin.sum_univ_three, testForm, wall, velocity, point, h3, f]
    rw [show 2⁻¹ + y 0 / 16 - 4⁻¹ * Real.cos t - (2⁻¹ + z 0 / 16) =
        (y 0 - z 0) / 16 + -Real.cos t / 4 by ring,
      show 2⁻¹ + y 1 / 16 - 4⁻¹ * Real.sin t - (2⁻¹ + z 1 / 16) =
        (y 1 - z 1) / 16 + -Real.sin t / 4 by ring]
    field_simp
    ring

end TestForms

/-- The integral of a periodic function from any point on. -/
private theorem integral_eq_of_periodic {f : ℝ → ℝ} (hf : ∀ s, f (s + 1) = f s) (c : ℝ) :
    ∫ s in (0 : ℝ)..1, f s = ∫ s in (-(1 / 2) : ℝ)..1 / 2, f (s + c) := by
  have h := Function.Periodic.intervalIntegral_add_eq (f := f) (T := 1) hf 0 (-(1 / 2) + c)
  rw [intervalIntegral.integral_comp_add_right]
  convert h using 2 <;> ring

/-- A mean with a non-negative weight. -/
private theorem abs_integral_sub_le {a b δ : ℝ} (hab : a ≤ b) {φ f g : ℝ → ℝ} (hφ : Continuous φ)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ s ∈ Icc a b, 0 ≤ φ s ∧ (φ s ≠ 0 → |f s - g s| ≤ δ)) :
    |(∫ s in a..b, φ s * f s) - ∫ s in a..b, φ s * g s| ≤ (∫ s in a..b, φ s) * δ := by
  have hi {g : ℝ → ℝ} (hg : Continuous g) : IntervalIntegrable (fun s => φ s * g s) volume a b :=
    Continuous.intervalIntegrable (hφ.mul hg) a b
  rw [← intervalIntegral.integral_sub (hi hf) (hi hg), ← intervalIntegral.integral_mul_const,
    ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ fun s hs => ?_)
    (hi continuous_const)
  obtain ⟨h0, h1⟩ := h s (Ioc_subset_Icc_self hs)
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  by_cases h2 : φ s = 0
  · simp [h2]
  · exact mul_le_mul_of_nonneg_left (h1 h2) h0

/-- **The curl determines the integrals round the circles of a tube**: if the curl of a one-form is
a density on the two tubes, its integrals round the circles of one tube are the total density on the
other. -/
theorem loopIntegral_eq_of_curl {v : Fin 3 → Coord 3 → ℝ} (hv : ∀ μ, Continuous (v μ))
    (pv : ∀ μ, IsSignPeriodic (componentSign 0) (v μ))
    {d : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ} (hd : ∀ j y, 1 < ‖y‖ → d j y = 0)
    (h : ∀ c : Fin 3 → Coord 3 → ℝ, (∀ μ, ContDiff ℝ ∞ (c μ)) →
      (∀ μ, IsSignPeriodic (componentSign 0) (c μ)) →
        ∫ x in {x : Coord 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ∑ μ, v μ x * curl c μ x =
          ∑ j, ∫ y, d j y * loopIntegral j c y)
    (k : Fin 2) {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ ≤ 1) :
    loopIntegral k v z = ∫ y, d (k + 1) y := by
  have hπ := Real.pi_ne_zero
  set p : ℝ × ℝ := (1 / 2 + z 0 / 16, 1 / 2 + z 1 / 16) with hp
  let q (a b c : ℝ) : ℝ := ∑ μ, v μ !₂[a, b + (k / 4 * Real.cos (2 * Real.pi * a) + p.1),
      c + (k / 4 * Real.sin (2 * Real.pi * a) + p.2)] *
    (2 * Real.pi * velocity k (2 * Real.pi * a) μ)
  have hvel (μ : Fin 3) : Continuous fun t => velocity k t μ := by
    fin_cases μ <;> simp only [velocity] <;> fun_prop
  have hq : Continuous fun r : (ℝ × ℝ) × ℝ => q r.2 r.1.1 r.1.2 :=
    continuous_finsetSum _ fun μ _ => ((hv μ).comp (by fun_prop)).mul
      (continuous_const.mul ((hvel μ).comp (by fun_prop)))
  have hq0 : ∫ a in (0 : ℝ)..1, q a 0 0 = loopIntegral k v z := by
    have h1 := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
      (fun t => ∑ μ, velocity k t μ * v μ (point k t z)) (c := 2 * Real.pi) (by positivity)
    rw [mul_zero, mul_one, smul_eq_mul, inv_mul_eq_div, eq_div_iff (by positivity),
      ← intervalIntegral.integral_mul_const] at h1
    refine (intervalIntegral.integral_congr fun a _ => ?_).trans h1
    have h2 : 2 * Real.pi * a / (2 * Real.pi) = a := by field_simp
    simp only [q, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [point, h2, show 0 + (k / 4 * Real.cos (2 * Real.pi * a) + p.1) =
      1 / 2 + k / 4 * Real.cos (2 * Real.pi * a) + z 0 / 16 by rw [hp]; ring,
      show 0 + (k / 4 * Real.sin (2 * Real.pi * a) + p.2) =
      1 / 2 + k / 4 * Real.sin (2 * Real.pi * a) + z 1 / 16 by rw [hp]; ring]
    ring
  refine eq_of_forall_dist_le fun δ hδ => ?_
  obtain ⟨ε, hε, hε', hb⟩ : ∃ ε > 0, ε ≤ 1 / 32 ∧ ∀ a ∈ Icc (0 : ℝ) 1, ∀ b c, |b| < ε → |c| < ε →
      |q a b c - q a 0 0| ≤ δ := by
    have h1 := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
      (x₀ := ((0 : ℝ), (0 : ℝ))) (P := fun w a => |q a w.1 w.2 - q a 0 0| ≤ δ) fun a _ => by
        have h2 : Continuous fun r : (ℝ × ℝ) × ℝ => |q r.2 r.1.1 r.1.2 - q r.2 0 0| :=
          (hq.sub (hq.comp (by fun_prop : Continuous fun r : (ℝ × ℝ) × ℝ =>
            (((0 : ℝ), (0 : ℝ)), r.2)))).abs
        exact (h2.tendsto _).eventually_le_const (by simpa using hδ)
    obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min r (1 / 32), by positivity, min_le_right _ _, fun a ha b c hb hc => ?_⟩
    refine h1 (y := (b, c)) ?_ a ha
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact ⟨hb.trans_le (min_le_left _ _), hc.trans_le (min_le_left _ _)⟩
  set m := ∫ s in (-(1 / 2) : ℝ)..1 / 2, pulse ε s
  have hm : 0 < m := integral_pulse_pos
  have h1 := h (testForm k ε p) (contDiff_testForm k ε p) (isSignPeriodic_testForm k ε p)
  have h2 : ∑ j, ∫ y, d j y * loopIntegral j (testForm k ε p) y = m * ∫ y, d (k + 1) y := by
    rw [Finset.sum_eq_single_of_mem (k + 1) (Finset.mem_univ _) fun j _ hj => ?_, mul_comm,
      ← integral_mul_const]
    · refine integral_congr_ae (ae_of_all _ fun y => ?_)
      by_cases hy : ‖y‖ ≤ 1
      · simp only [loopIntegral_testForm k hε hε' hy hz, hp, m]
      · simp only [hd _ _ (not_le.1 hy), zero_mul]
    · obtain rfl : j = k := by omega
      simp [loopIntegral_testForm_self]
  have hw' : Continuous (deriv (wave ε)) := contDiff_wave.continuous_deriv (by simp)
  have hp' := (contDiff_pulse (ε := ε)).continuous
  have hJ (a : ℝ) : Continuous fun b => ∫ c in (-(1 / 2) : ℝ)..1 / 2, pulse ε c * q a b c := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    exact (hp'.comp continuous_snd).mul (hq.comp (by fun_prop : Continuous fun r : ℝ × ℝ => (r, a)))
  have h3 : ∫ x in {x : Coord 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1},
      ∑ μ, v μ x * curl (testForm k ε p) μ x =
        ∫ a in (0 : ℝ)..1, ∫ b in (-(1 / 2) : ℝ)..1 / 2, deriv (wave ε) b *
          ∫ c in (-(1 / 2) : ℝ)..1 / 2, pulse ε c * q a b c := by
    let G (x : Coord 3) : ℝ := ∑ μ, v μ x * (deriv (wave ε) (x 1 - k / 4 *
      Real.cos (2 * Real.pi * x 0) - p.1) * pulse ε (x 2 - k / 4 * Real.sin (2 * Real.pi * x 0) -
        p.2) * (2 * Real.pi * velocity k (2 * Real.pi * x 0) μ))
    have hG : Continuous G := continuous_finsetSum _ fun μ _ => (hv μ).mul
      (((hw'.comp (by fun_prop)).mul (hp'.comp (by fun_prop))).mul
        (continuous_const.mul ((hvel μ).comp (by fun_prop))))
    have hv1 (a b c : ℝ) (μ : Fin 3) : v μ !₂[a, b + 1, c] = -v μ !₂[a, b, c] := by
      have h4 := pv μ !₂[a, b, c] 1
      rw [show !₂[a, b, c] + EuclideanSpace.single 1 (1 : ℝ) = !₂[a, b + 1, c] by
        ext i; fin_cases i <;> simp] at h4
      simpa [componentSign] using h4
    have hv2 (a b c : ℝ) (μ : Fin 3) : v μ !₂[a, b, c + 1] = v μ !₂[a, b, c] := by
      have h4 := pv μ !₂[a, b, c] 2
      rw [show !₂[a, b, c] + EuclideanSpace.single 2 (1 : ℝ) = !₂[a, b, c + 1] by
        ext i; fin_cases i <;> simp] at h4
      simpa [componentSign] using h4
    have hw1 (s : ℝ) : deriv (wave ε) (s + 1) = -deriv (wave ε) s := by
      rw [← deriv_comp_add_const, ← deriv.fun_neg]
      exact congrArg (deriv · s) (funext fun _ => wave_add_one)
    simp only [curl_testForm]
    refine (setIntegral_cube hG).trans (intervalIntegral.integral_congr fun a _ => ?_)
    have h4 (b : ℝ) : ∫ c in (0 : ℝ)..1, G !₂[a, b, c] = ∫ c in (-(1 / 2) : ℝ)..1 / 2,
        G !₂[a, b, c + (k / 4 * Real.sin (2 * Real.pi * a) + p.2)] := by
      refine integral_eq_of_periodic (fun c => Finset.sum_congr rfl fun μ _ => ?_) _
      have h4 := pulse_add_one (ε := ε) (s := c - k / 4 * Real.sin (2 * Real.pi * a) - p.2)
      rw [hv2, ← show c + 1 - k / 4 * Real.sin (2 * Real.pi * a) - p.2 =
        c - k / 4 * Real.sin (2 * Real.pi * a) - p.2 + 1 by ring] at *
      simp [h4]
    simp only [h4]
    refine (integral_eq_of_periodic (fun b => ?_) (k / 4 * Real.cos (2 * Real.pi * a) + p.1)).trans
      (intervalIntegral.integral_congr fun b _ => ?_)
    · refine intervalIntegral.integral_congr fun c _ => Finset.sum_congr rfl fun μ _ => ?_
      have h5 := hw1 (b - k / 4 * Real.cos (2 * Real.pi * a) - p.1)
      rw [← show b + 1 - k / 4 * Real.cos (2 * Real.pi * a) - p.1 =
        b - k / 4 * Real.cos (2 * Real.pi * a) - p.1 + 1 by ring] at h5
      rw [hv1]
      simp [h5]
    · rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun c _ => ?_
      simp only [G, q, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp
      ring_nf
  have h4 (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) : |(∫ b in (-(1 / 2) : ℝ)..1 / 2, deriv (wave ε) b *
      ∫ c in (-(1 / 2) : ℝ)..1 / 2, pulse ε c * q a b c) - m * q a 0 0| ≤ m * δ := by
    have h5 : ∫ b in (-(1 / 2) : ℝ)..1 / 2, deriv (wave ε) b = 1 := by
      rw [intervalIntegral.integral_deriv_eq_sub' (wave ε) rfl
        (fun x _ => (contDiff_wave (ε := ε)).differentiable (by simp) x) hw'.continuousOn, wave_neg,
        wave_eq_half hε (by linarith) le_rfl]
      norm_num
    have h6 := abs_integral_sub_le (a := -(1 / 2)) (b := 1 / 2) (δ := m * δ) (by norm_num) hw'
      (hJ a) (continuous_const (y := m * q a 0 0)) fun b hb' =>
        ⟨deriv_wave_nonneg hε (abs_le.2 hb'), fun hb0 => ?_⟩
    · rwa [intervalIntegral.integral_mul_const, h5, one_mul, one_mul] at h6
    · have h7 : |b| < ε := by
        by_contra h8
        exact hb0 (deriv_wave_eq_zero hε (not_lt.1 h8) (abs_le.2 hb'))
      have h8 := abs_integral_sub_le (a := -(1 / 2)) (b := 1 / 2) (δ := δ) (by norm_num) hp'
        (hq.comp (by fun_prop : Continuous fun c : ℝ => ((b, c), a)))
        (continuous_const (y := q a 0 0)) fun c hc => ⟨pulse_nonneg, fun hc0 => hb a ha b c h7 ?_⟩
      · rwa [intervalIntegral.integral_mul_const] at h8
      · by_contra h9
        exact hc0 (pulse_eq_zero hε (not_lt.1 h9) (abs_le.2 hc))
  have hI : Continuous fun a => ∫ b in (-(1 / 2) : ℝ)..1 / 2, deriv (wave ε) b *
      ∫ c in (-(1 / 2) : ℝ)..1 / 2, pulse ε c * q a b c := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    refine (hw'.comp continuous_snd).mul ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (r : ℝ × ℝ) c => pulse ε c * q r.1 r.2 c) ?_ _ _
    exact (hp'.comp continuous_snd).mul (hq.comp (by fun_prop : Continuous
      fun r : (ℝ × ℝ) × ℝ => ((r.1.2, r.2), r.1.1)))
  have h5 := abs_integral_sub_le (a := 0) (b := 1) (δ := m * δ) zero_le_one continuous_one hI
    (continuous_const.mul (hq.comp (by fun_prop : Continuous fun a : ℝ => (((0 : ℝ), (0 : ℝ)), a))))
    (g := fun a => m * q a 0 0) fun a ha => ⟨zero_le_one, fun _ => h4 a ha⟩
  simp only [Pi.one_apply, one_mul, intervalIntegral.integral_const_mul, hq0] at h5
  rw [← h3, h1, h2, ← mul_sub, abs_mul, abs_of_pos hm] at h5
  rw [dist_comm, Real.dist_eq]
  exact le_of_mul_le_mul_left (by simpa using h5) hm

end FurtherNotions.InstantonFloer.LinkedTubes
