/-
Exponential decay of paths in an inner product space.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PathBound

/-!
# Exponential decay of paths

Let `D` be a normal operator on an inner product space whose symmetric part is bounded below. Paths
which solve `u' = - D u` up to a small multiple of `u` and are square integrable decay exponentially
in the mean. The lower bound for `d/dt + D` on paths with compact support is applied to the path
multiplied by a function of the time that grows exponentially up to a given time.

## Main results

* `FurtherProofs.InstantonKnot.exists_weight`: the function of the time.
* `FurtherProofs.InstantonKnot.IsNormalPair.sq_mul_setIntegral_le`: the bound where the function
  is large.
* `FurtherProofs.InstantonKnot.IsNormalPair.exists_integral_le_exp`: the decay.
-/

open Filter Module MeasureTheory Set

namespace FurtherProofs.InstantonKnot

/-- Functions of the time with compact support which grow like `exp (a * t)` until this is `ε⁻¹`,
and then are constant for a long time. -/
theorem exists_weight {a ε N : ℝ} (ha : 0 < a) (hε : 0 < ε) (hN : 0 < N) (hN' : 1 ≤ N * ε) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ (∀ s, 0 ≤ f s) ∧ (∀ s ≤ 0, f s = 0) ∧
      (∀ s, f s ≤ Real.exp (a * s)) ∧ (∀ s, |deriv f s| ≤ a * f s + 4 * Real.exp a) ∧
      ∀ s ∈ Icc 1 N, Real.exp (-a * s) ≤ ε → (2 * ε)⁻¹ ≤ f s := by
  have hσ : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  let g (s : ℝ) : ℝ := (Real.exp (-a * s) + ε)⁻¹
  have hg0 (s : ℝ) : 0 < Real.exp (-a * s) + ε := by positivity
  have hg : ContDiff ℝ 1 g := by
    refine ContDiff.inv (by fun_prop) fun s => (hg0 s).ne'
  let f (s : ℝ) : ℝ := Real.smoothTransition s * Real.smoothTransition (2 - s / N) * g s
  have hf0 (s : ℝ) : 0 ≤ f s := mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.nonneg _)) (inv_nonneg.2 (hg0 s).le)
  have hf1 (s : ℝ) (hs : s ≤ 0) : f s = 0 := by
    simp only [f, Real.smoothTransition.zero_of_nonpos hs, zero_mul]
  refine ⟨f, (hσ.mul (hσ.comp (by fun_prop))).mul hg, ?_, hf0, hf1, fun s => ?_, fun s => ?_,
    fun s hs he => ?_⟩
  · refine .intro (isCompact_Icc (a := 0) (b := 2 * N)) fun s hs => ?_
    rcases le_or_gt s 0 with h | h
    · exact hf1 s h
    · have h' : 2 * N < s := not_le.1 fun h' => hs ⟨h.le, h'⟩
      have : 2 - s / N ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hN]
        exact h'.le
      simp only [f, Real.smoothTransition.zero_of_nonpos this, mul_zero, zero_mul]
  · have h₁ := inv_anti₀ (Real.exp_pos (-a * s)) (le_add_of_nonneg_right hε.le)
    rw [neg_mul, ← Real.exp_neg, neg_neg] at h₁
    exact (mul_le_of_le_one_left (inv_nonneg.2 (hg0 s).le) (mul_le_one₀
      (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _))).trans (by simpa only [neg_mul] using h₁)
  · have hd (x : ℝ) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
      (hσ.differentiable one_ne_zero x).hasDerivAt
    have h₁ : HasDerivAt (fun s => Real.smoothTransition (2 - s / N))
        (deriv Real.smoothTransition (2 - s / N) * -(1 / N)) s :=
      (hd _).comp s (((hasDerivAt_id s).div_const N).const_sub 2)
    have h₂ : HasDerivAt g (a * (Real.exp (-a * s) * g s) * g s) s := by
      have h := ((((hasDerivAt_id s).const_mul (-a)).exp).add_const ε).inv (hg0 s).ne'
      refine h.congr_deriv ?_
      simp only [g, id]
      field_simp
    have h₃ : HasDerivAt f _ s := ((hd s).mul h₁).mul h₂
    have hG : 0 ≤ g s := (inv_pos.2 (hg0 s)).le
    have hE : Real.exp (-a * s) * g s ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (hg0 s)]
      linarith
    have hσ0 (x : ℝ) : 0 ≤ deriv Real.smoothTransition x :=
      Real.smoothTransition.monotone.deriv_nonneg
    -- the slope at the beginning, where the function is still bounded
    have hA : deriv Real.smoothTransition s * g s ≤ 2 * Real.exp a := by
      rcases le_or_gt s 1 with hs | hs
      · refine mul_le_mul (Real.deriv_smoothTransition_le_two s) ?_ hG zero_le_two
        refine (inv_anti₀ (Real.exp_pos (-a * s)) (by linarith)).trans ?_
        rw [← Real.exp_neg]
        exact Real.exp_le_exp.2 (by nlinarith)
      · rw [Real.deriv_smoothTransition_of_one_le hs.le, zero_mul]
        positivity
    -- the slope at the end
    have hQ : deriv Real.smoothTransition (2 - s / N) * (1 / N) * g s ≤ 2 * Real.exp a := by
      have h₄ : 1 / N * g s ≤ 1 := by
        refine (mul_le_mul_of_nonneg_left (inv_anti₀ hε (by linarith [Real.exp_pos (-a * s)]))
          (by positivity)).trans ?_
        rw [one_div, ← mul_inv]
        exact inv_le_one_of_one_le₀ hN'
      rw [mul_assoc]
      exact mul_le_mul (Real.deriv_smoothTransition_le_two _) (h₄.trans (Real.one_le_exp ha.le))
        (by positivity) zero_le_two
    have e : deriv f s = deriv Real.smoothTransition s * g s * Real.smoothTransition (2 - s / N) -
        deriv Real.smoothTransition (2 - s / N) * (1 / N) * g s * Real.smoothTransition s +
          a * f s * (Real.exp (-a * s) * g s) := by
      rw [h₃.deriv]
      simp only [f, Pi.mul_apply]
      ring
    have hQ0 := mul_nonneg (mul_nonneg (hσ0 (2 - s / N)) (one_div_nonneg.2 hN.le)) hG
    have hf2 := mul_nonneg ha.le (hf0 s)
    have t₁ := mul_le_of_le_one_right (mul_nonneg (hσ0 s) hG)
      (Real.smoothTransition.le_one (2 - s / N))
    have t₂ := mul_le_of_le_one_right hQ0 (Real.smoothTransition.le_one s)
    have t₃ := mul_le_of_le_one_right hf2 hE
    have t₄ := mul_nonneg (mul_nonneg (hσ0 s) hG) (Real.smoothTransition.nonneg (2 - s / N))
    have t₅ := mul_nonneg hQ0 (Real.smoothTransition.nonneg s)
    have t₆ := mul_nonneg hf2 (mul_nonneg (Real.exp_pos (-a * s)).le hG)
    rw [e, abs_le]
    constructor <;> linarith [Real.exp_pos a]
  · have h₁ : 1 ≤ 2 - s / N := by
      have : s / N ≤ 1 := (div_le_one hN).2 hs.2
      linarith
    simp only [f, Real.smoothTransition.one_of_one_le hs.1, Real.smoothTransition.one_of_one_le h₁,
      one_mul]
    exact inv_anti₀ (hg0 s) (by linarith)

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- The bound on a set of times where a weight of the path is large. -/
theorem IsNormalPair.sq_mul_setIntegral_le {D D' : End ℝ S} {c : ℝ} (h : IsNormalPair D D' c)
    (hc : 0 < c) {u u' : ℝ → S} {T₀ : ℝ} (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : Continuous u')
    (hDu : Continuous fun t => D (u t)) (hDu' : Continuous fun t => D' (u t))
    (hle : ∀ t > T₀, ‖u' t + D (u t)‖ ≤ c / 4 * ‖u t‖)
    (hi : IntegrableOn (fun t => ‖u t‖ ^ 2) (Ioi T₀)) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfs : HasCompactSupport f) (hf0 : ∀ s, 0 ≤ f s) (hf1 : ∀ s ≤ T₀, f s = 0)
    (hf' : ∀ s, |deriv f s| ≤ c / 4 * f s + 4 * Real.exp (c / 4)) {A : Set ℝ}
    (hA : MeasurableSet A) {δ : ℝ} (hδ : 0 ≤ δ) (hfA : ∀ s ∈ A, δ ≤ f s) :
    δ ^ 2 * ∫ s in A, ‖u s‖ ^ 2 ≤ 64 * Real.exp (c / 2) / c ^ 2 * ∫ s in Ioi T₀, ‖u s‖ ^ 2 := by
  have hcu : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  have hfd (s : ℝ) : HasDerivAt f (deriv f s) s := (hf.differentiable one_ne_zero s).hasDerivAt
  have hs : HasCompactSupport fun s => f s • u s := hfs.smul_right
  have h₁ := h.mul_integral_norm_sq_le hc.le (u := fun s => f s • u s)
    (u' := fun s => f s • u' s + deriv f s • u s) (fun s => (hfd s).smul (hu s))
    ((hf.continuous.smul hu').add ((hf.continuous_deriv le_rfl).smul hcu))
    ((hf.continuous.smul hDu).congr fun s => (map_smul D (f s) (u s)).symm)
    ((hf.continuous.smul hDu').congr fun s => (map_smul D' (f s) (u s)).symm) hs
  have hn : Continuous fun s => ‖f s • u s‖ ^ 2 := (hf.continuous.smul hcu).norm.pow 2
  have hns : HasCompactSupport fun s => ‖f s • u s‖ ^ 2 :=
    hs.comp_left (g := fun x : S => ‖x‖ ^ 2) (by simp)
  have h₂ := hn.integrable_of_hasCompactSupport (μ := volume) hns
  have h₃ : Integrable ((Ioi T₀).indicator fun s => ‖u s‖ ^ 2) :=
    (integrable_indicator_iff measurableSet_Ioi).2 hi
  have h₄ : ∫ s, ‖f s • u' s + deriv f s • u s + D (f s • u s)‖ ^ 2 ≤
      ∫ s, (c ^ 2 / 2 * ‖f s • u s‖ ^ 2 +
        32 * Real.exp (c / 2) * (Ioi T₀).indicator (fun s => ‖u s‖ ^ 2) s) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun s => sq_nonneg _)
      ((h₂.const_mul _).add (h₃.const_mul _)) (ae_of_all _ fun s => ?_)
    rcases le_or_gt s T₀ with hs | hs
    · have h₅ : IsLocalMin f s := .of_forall fun s' => (hf1 s hs).trans_le (hf0 s')
      simp [hf1 s hs, h₅.deriv_eq_zero, indicator_of_notMem (notMem_Ioi.2 hs)]
    · have e : Real.exp (c / 2) = Real.exp (c / 4) ^ 2 := by
        rw [← Real.exp_nat_mul]
        ring_nf
      have h₅ : ‖f s • u' s + deriv f s • u s + D (f s • u s)‖ ≤
          (c / 2 * f s + 4 * Real.exp (c / 4)) * ‖u s‖ := by
        rw [map_smul, add_right_comm, ← smul_add]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (hf0 s), Real.norm_eq_abs]
        nlinarith [mul_le_mul_of_nonneg_left (hle s hs) (hf0 s),
          mul_le_mul_of_nonneg_right (hf' s) (norm_nonneg (u s))]
      beta_reduce
      rw [indicator_of_mem (mem_Ioi.2 hs), norm_smul, Real.norm_of_nonneg (hf0 s), e]
      refine (pow_le_pow_left₀ (norm_nonneg _) h₅ 2).trans ?_
      nlinarith [mul_nonneg (sq_nonneg (c / 2 * f s - 4 * Real.exp (c / 4))) (sq_nonneg ‖u s‖)]
  rw [integral_add (h₂.const_mul _) (h₃.const_mul _), integral_const_mul, integral_const_mul,
    integral_indicator measurableSet_Ioi] at h₄
  have h₅ : δ ^ 2 * ∫ s in A, ‖u s‖ ^ 2 ≤ ∫ s, ‖f s • u s‖ ^ 2 := by
    rw [← integral_const_mul]
    refine (integral_mono_of_nonneg (ae_of_all _ fun s => by positivity) h₂.integrableOn
      (ae_restrict_of_forall_mem hA fun s hs => ?_)).trans
        (setIntegral_le_integral h₂ (ae_of_all _ fun s => by positivity))
    beta_reduce
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (hf0 s)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ (hfA s hs) 2) (sq_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [h₁.trans h₄, mul_le_mul_of_nonneg_right h₅ (sq_nonneg c)]

/-- **Exponential decay** of paths which nearly solve `u' = - D u`. -/
theorem IsNormalPair.exists_integral_le_exp {D D' : End ℝ S} {c : ℝ} (h : IsNormalPair D D' c)
    (hc : 0 < c) : ∃ C : ℝ, ∀ (u u' : ℝ → S) (T₀ : ℝ), (∀ t, HasDerivAt u (u' t) t) →
      Continuous u' → (Continuous fun t => D (u t)) → (Continuous fun t => D' (u t)) →
      (∀ t > T₀, ‖u' t + D (u t)‖ ≤ c / 4 * ‖u t‖) →
      IntegrableOn (fun t => ‖u t‖ ^ 2) (Ioi T₀) → ∀ t ≥ T₀ + 1,
        ∫ s in Ioi t, ‖u s‖ ^ 2 ≤
          C * Real.exp (-(c / 2) * (t - T₀)) * ∫ s in Ioi T₀, ‖u s‖ ^ 2 := by
  refine ⟨256 * Real.exp (c / 2) / c ^ 2, fun u u' T₀ hu hu' hDu hDu' hle hi t ht => ?_⟩
  have hcu : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  set ε := Real.exp (-(c / 4) * (t - T₀)) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have e : Real.exp (-(c / 2) * (t - T₀)) = ε ^ 2 := by
    rw [hε, ← Real.exp_nat_mul]
    ring_nf
  refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi t
    (hi.mono_set (Ioi_subset_Ioi (by linarith))) (tendsto_atTop_add_const_left atTop T₀ tendsto_id))
    ((eventually_ge_atTop (max (t - T₀) ε⁻¹)).mono fun N hN => ?_)
  have hN₁ : t - T₀ ≤ N := (le_max_left _ _).trans hN
  have hN₂ : 1 ≤ N * ε := by
    rw [← inv_mul_cancel₀ hε0.ne']
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hN) hε0.le
  obtain ⟨f, hf, hfs, hf0, hf1, -, hf', hf2⟩ := exists_weight (a := c / 4) (by positivity) hε0
    (show 0 < N by linarith) hN₂
  have h₁ := h.sq_mul_setIntegral_le hc hu hu' hDu hDu' hle hi (f := fun s => f (s - T₀))
    (hf.comp (contDiff_id.sub contDiff_const)) (hfs.comp_homeomorph (Homeomorph.subRight T₀))
    (fun s => hf0 _) (fun s hs => hf1 _ (sub_nonpos.2 hs))
    (fun s => by simpa only [deriv_comp_sub_const] using hf' (s - T₀))
    (measurableSet_Ioc (a := t) (b := T₀ + N)) (δ := (2 * ε)⁻¹) (by positivity) fun s hs =>
      hf2 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ (Real.exp_le_exp.2 (by nlinarith [hs.1]))
  rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at h₁
  rw [intervalIntegral.integral_of_le (by simp only [id]; linarith), e]
  refine h₁.trans_eq ?_
  ring

end FurtherProofs.InstantonKnot
