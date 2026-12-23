/-
How the orbits of the space model turn about the axis.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Threshold

/-!
# Turning about the axis

The function `c` of the space model is constant along rays outside a small disc.  The half planes
over its zeros are invariant, so an orbit stays in one sector between them, and an orbit that comes
to the invariant circle tends to a zero of `c` on it.

## Main definitions

* `RimField.IsTurning`: the functions `c` that are used;
* `RimField.rimZeros`: their zeros on the unit circle with a given slope;
* `RimField.arc`: the arc of the unit circle between two zeros of `c`.

## Main results

* `RimField.mem_arc`: an orbit outside the small cylinder stays over one arc;
* `RimField.exists_tendsto_rim`: an orbit that comes to the invariant circle tends to a zero on it.
-/

noncomputable section

open Set Filter Topology Complex
open scoped ContDiff

namespace FurtherProofs.TautFoliation.RimField

/-- A smooth function on the plane which vanishes near the origin, is constant along rays from the
radius one half on, and vanishes on finitely many of these rays, at least one, with speed one or
minus one in the angle. -/
structure IsTurning (c : ℂ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ c
  eventually_eq_zero : ∀ᶠ z in 𝓝 0, c z = 0
  apply_mul : ∀ (z : ℂ) (r : ℝ), 1 / 2 ≤ ‖z‖ → 1 ≤ r → c (r * z) = c z
  finite : {w : ℂ | ‖w‖ = 1 ∧ c w = 0}.Finite
  nonempty : {w : ℂ | ‖w‖ = 1 ∧ c w = 0}.Nonempty
  linear : ∀ w : ℂ, ‖w‖ = 1 → c w = 0 →
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ θ : ℝ in 𝓝 0, c (w * exp (θ * I)) = σ * θ

/-- The points of the unit circle near which a function is `σ` times the angle. -/
def rimZeros (c : ℂ → ℝ) (σ : ℝ) : Set ℂ :=
  {w | ‖w‖ = 1 ∧ ∀ᶠ θ : ℝ in 𝓝 0, c (w * exp (θ * I)) = σ * θ}

/-- The arc of the unit circle about `w` on which `c` vanishes exactly if it does at `w`. -/
def arc (c : ℂ → ℝ) (w : ℂ) : Set ℂ :=
  connectedComponentIn {v | ‖v‖ = 1 ∧ (c v = 0 ↔ c w = 0)} w

variable {c : ℂ → ℝ}

theorem eq_zero_of_mem_rimZeros {σ : ℝ} {w : ℂ} (h : w ∈ rimZeros c σ) : c w = 0 := by
  simpa using h.2.self_of_nhds

theorem rimZeros_neg (c : ℂ → ℝ) (σ : ℝ) : rimZeros (fun z => -c z) σ = rimZeros c (-σ) := by
  ext w
  simp only [rimZeros, neg_mul, neg_eq_iff_eq_neg]

/-- Opposite functions turn the other way. -/
theorem IsTurning.neg {c : ℂ → ℝ} (hc : IsTurning c) : IsTurning fun z => -c z where
  contDiff := hc.contDiff.neg
  eventually_eq_zero := hc.eventually_eq_zero.mono fun z hz => by rw [hz, neg_zero]
  apply_mul z r hz hr := by rw [hc.apply_mul z r hz hr]
  finite := by simpa only [neg_eq_zero] using hc.finite
  nonempty := by simpa only [neg_eq_zero] using hc.nonempty
  linear w hw h0 := by
    obtain ⟨σ, hσ, h⟩ := hc.linear w hw (neg_eq_zero.1 h0)
    exact ⟨-σ, by rcases hσ with rfl | rfl <;> simp, h.mono fun θ hθ => by rw [hθ, neg_mul]⟩

theorem IsTurning.apply_mul_unit (hc : IsTurning c) {w : ℂ} (hw : ‖w‖ = 1) {r : ℝ}
    (hr : 1 / 2 ≤ r) : c (r * w) = c w := by
  have h : ‖w / 2‖ = 1 / 2 := by simp [hw]
  have h1 := hc.apply_mul (w / 2) (2 * r) h.ge (by linarith)
  have h2 := hc.apply_mul (w / 2) 2 h.ge (by norm_num)
  rw [show ((2 * r : ℝ) : ℂ) * (w / 2) = r * w by push_cast; ring] at h1
  rw [show ((2 : ℝ) : ℂ) * (w / 2) = w by push_cast; ring] at h2
  rw [h1, h2]

theorem IsTurning.apply_div_norm (hc : IsTurning c) {z : ℂ} (hz : 1 / 2 ≤ ‖z‖) :
    c (z / ‖z‖) = c z := by
  have h0 : (‖z‖ : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    linarith
  have h := hc.apply_mul_unit (w := z / ‖z‖) (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self]
    exact_mod_cast h0) hz
  rw [mul_div_cancel₀ _ h0] at h
  exact h.symm

variable {ε M : ℝ} {γ : ℝ → ℂ × ℝ}

/-- The radius along an orbit. -/
theorem hasDerivAt_norm {τ : ℝ} (hγ : HasDerivAt γ (spaceField ε M c (γ τ)) τ)
    (h : (γ τ).1 ≠ 0) : HasDerivAt (fun σ => ‖(γ σ).1‖)
      (cut ε (level (toPlane (γ τ))) * (γ τ).2 * ‖(γ τ).1‖) τ := by
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := toPlane (γ τ))).comp_hasDerivAt τ
    (hasDerivAt_plane hγ)
  have h4 : ‖(γ τ).1‖ ≠ 0 := norm_ne_zero_iff.2 h
  have h5 : (Prod.fst ∘ fun σ => toPlane (γ σ)) τ = ‖(γ τ).1‖ ^ 2 := normSq_eq_norm_sq _
  refine HasDerivAt.congr_deriv (f := fun σ => ‖(γ σ).1‖) (h1.sqrt (h5 ▸ pow_ne_zero 2 h4)) ?_
  rw [h5, Real.sqrt_sq (norm_nonneg _), div_eq_iff (mul_ne_zero two_ne_zero h4)]
  simp only [planeField, toPlane, normSq_eq_norm_sq, ContinuousLinearMap.coe_fst']
  ring

/-- The half planes over the zeros of `c` are invariant outside the small cylinder. -/
theorem fst_eq_of_turning_eq_zero (hc : IsTurning c)
    (hγ : ∀ τ, HasDerivAt γ (spaceField ε M c (γ τ)) τ) {a b : ℝ}
    (h : ∀ τ ∈ Icc a b, 1 / 2 ≤ ‖(γ τ).1‖) {σ : ℝ} (hσ : σ ∈ Icc a b) (h0 : c (γ σ).1 = 0)
    {τ : ℝ} (hτ : τ ∈ Icc a b) : (γ τ).1 = ‖(γ τ).1‖ * ((γ σ).1 / ‖(γ σ).1‖) := by
  have hne : ∀ τ ∈ Icc a b, ‖(γ τ).1‖ ≠ 0 := fun τ hτ => by linarith [h τ hτ]
  set w : ℂ := (γ σ).1 / ‖(γ σ).1‖
  have hw : ‖w‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (hne σ hσ)]
  have hcw : c w = 0 := by rw [hc.apply_div_norm (h σ hσ), h0]
  refine congrArg Prod.fst <| FlowOrbit.eqOn_of_hasDerivWithinAt
    ((contDiff_spaceField ε M hc.contDiff).of_le (by simp)) hσ
    (fun s _ => (hγ s).hasDerivWithinAt) (g := fun s => ((‖(γ s).1‖ * w : ℂ), (γ s).2))
    (fun s hs => ?_) (Prod.ext ?_ rfl) hτ
  · have h1 := (hasDerivAt_norm (hγ s) (norm_ne_zero_iff.1 (hne s hs))).ofReal_comp.mul_const w
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := γ s)).comp_hasDerivAt s (hγ s)
    refine (h1.prodMk h2).hasDerivWithinAt.congr_deriv ?_
    have h3 : toPlane ((‖(γ s).1‖ * w : ℂ), (γ s).2) = toPlane (γ s) := by
      simp [toPlane, normSq_eq_norm_sq, hw]
    have h4 := hc.apply_mul_unit hw (h s hs)
    rw [hcw] at h4
    refine Prod.ext ?_ ?_
    · simp only [spaceField, h3, h4]
      push_cast
      ring
    · simp [spaceField, h3]
  · show (γ σ).1 = ‖(γ σ).1‖ * w
    rw [mul_div_cancel₀]
    exact_mod_cast hne σ hσ

/-- **An orbit outside the small cylinder stays over one arc** between zeros of `c`. -/
theorem mem_arc (hc : IsTurning c) (hγ : ∀ τ, HasDerivAt γ (spaceField ε M c (γ τ)) τ) {a b : ℝ}
    (hab : a ≤ b) (h : ∀ τ ∈ Icc a b, 1 / 2 ≤ ‖(γ τ).1‖) :
    (γ b).1 / ‖(γ b).1‖ ∈ arc c ((γ a).1 / ‖(γ a).1‖) := by
  have hne : ∀ τ ∈ Icc a b, (‖(γ τ).1‖ : ℂ) ≠ 0 := fun τ hτ => by
    rw [Complex.ofReal_ne_zero]
    linarith [h τ hτ]
  have hc1 : Continuous fun τ => (γ τ).1 :=
    continuous_fst.comp (continuous_iff_continuousAt.2 fun τ => (hγ τ).continuousAt)
  refine ((isPreconnected_Icc (a := a) (b := b)).image (fun τ => (γ τ).1 / ‖(γ τ).1‖)
    (hc1.continuousOn.div (Complex.continuous_ofReal.comp hc1.norm).continuousOn hne)
      ).subset_connectedComponentIn ⟨a, ⟨le_rfl, hab⟩, rfl⟩ ?_ ⟨b, ⟨hab, le_rfl⟩, rfl⟩
  rintro _ ⟨τ, hτ, rfl⟩
  have hstep : ∀ σ ∈ Icc a b, ∀ τ ∈ Icc a b, c (γ σ).1 = 0 → c (γ τ).1 = 0 :=
    fun σ hσ τ hτ h0 => by
      rw [fst_eq_of_turning_eq_zero hc hγ h hσ h0 hτ, hc.apply_mul_unit ?_ (h τ hτ),
        hc.apply_div_norm (h σ hσ), h0]
      rw [norm_div, Complex.norm_real, norm_norm, div_self]
      exact_mod_cast hne σ hσ
  refine ⟨?_, ?_⟩
  · rw [norm_div, Complex.norm_real, norm_norm, div_self]
    exact_mod_cast hne τ hτ
  · rw [hc.apply_div_norm (h τ hτ), hc.apply_div_norm (h a ⟨le_rfl, hab⟩)]
    exact ⟨hstep τ hτ a ⟨le_rfl, hab⟩, hstep a ⟨le_rfl, hab⟩ τ hτ⟩

/-- **An orbit that comes to the invariant circle tends to a zero on it.** -/
theorem exists_tendsto_rim (hε : 0 < ε) (hc : IsTurning c)
    (hγ : ∀ τ, HasDerivAt γ (spaceField ε M c (γ τ)) τ)
    (h : Tendsto (fun τ => toPlane (γ τ)) atTop (𝓝 (1, 0))) :
    ∃ w, ‖w‖ = 1 ∧ c w = 0 ∧ Tendsto γ atTop (𝓝 (w, 0)) := by
  have hc1 : Continuous fun τ => (γ τ).1 :=
    continuous_fst.comp (continuous_iff_continuousAt.2 fun τ => (hγ τ).continuousAt)
  have hnorm : Tendsto (fun τ => ‖(γ τ).1‖) atTop (𝓝 1) := by
    have h1 := (Real.continuous_sqrt.tendsto _).comp ((continuous_fst.tendsto _).comp h)
    rw [Real.sqrt_one] at h1
    exact h1
  have ht : Tendsto (fun τ => (γ τ).2) atTop (𝓝 0) := (continuous_snd.tendsto _).comp h
  obtain ⟨a, ha⟩ := ((hnorm.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))).and
    (((contDiff_level.continuous.tendsto ((1 : ℝ), (0 : ℝ))).comp h).eventually
      (gt_mem_nhds (show level (1, 0) < 1 + ε by simp [level, hε])))).exists_forall_of_atTop
  have hne : ∀ τ, a ≤ τ → (‖(γ τ).1‖ : ℂ) ≠ 0 := fun τ hτ => by
    rw [Complex.ofReal_ne_zero]
    linarith [(ha τ hτ).1]
  -- it is enough that the direction converges to a zero
  suffices hs : ∃ (w : ℂ) (e : ℝ → ℂ), ‖w‖ = 1 ∧ c w = 0 ∧ Tendsto e atTop (𝓝 w) ∧
      ∀ᶠ τ in atTop, (γ τ).1 = ‖(γ τ).1‖ * e τ by
    obtain ⟨w, e, hw, hcw, he, heq⟩ := hs
    refine ⟨w, hw, hcw, Tendsto.prodMk_nhds ?_ ht⟩
    have h1 := ((Complex.continuous_ofReal.tendsto 1).comp hnorm).mul he
    rw [Complex.ofReal_one, one_mul] at h1
    exact h1.congr' (heq.mono fun τ hτ => hτ.symm)
  by_cases h0 : ∃ σ, a ≤ σ ∧ c (γ σ).1 = 0
  · obtain ⟨σ, hσ, h0⟩ := h0
    refine ⟨(γ σ).1 / ‖(γ σ).1‖, fun _ => (γ σ).1 / ‖(γ σ).1‖, ?_, ?_, tendsto_const_nhds, ?_⟩
    · rw [norm_div, Complex.norm_real, norm_norm, div_self]
      exact_mod_cast hne σ hσ
    · rw [hc.apply_div_norm (ha σ hσ).1.le, h0]
    · filter_upwards [eventually_ge_atTop σ] with τ hτ
      exact fst_eq_of_turning_eq_zero hc hγ (a := σ) (b := τ)
        (fun s hs => (ha s (hσ.trans hs.1)).1.le) ⟨le_rfl, hτ⟩ h0 ⟨hτ, le_rfl⟩
  push Not at h0
  -- the angle
  have hcc : Continuous fun τ => c (γ τ).1 := hc.contDiff.continuous.comp hc1
  set θ : ℝ → ℝ := fun τ => ∫ s in a..τ, c (γ s).1
  have hθ : ∀ τ, HasDerivAt θ (c (γ τ).1) τ := fun τ =>
    intervalIntegral.integral_hasDerivAt_right (hcc.intervalIntegrable _ _)
      (hcc.stronglyMeasurableAtFilter _ _) hcc.continuousAt
  have hθa : θ a = 0 := intervalIntegral.integral_same
  set w₀ : ℂ := (γ a).1 / ‖(γ a).1‖
  have hw₀ : ‖w₀‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self]
    exact_mod_cast hne a le_rfl
  have heq : ∀ τ, a ≤ τ → (γ τ).1 = ‖(γ τ).1‖ * (w₀ * exp (θ τ * I)) := fun τ hτ => by
    have hd : ∀ s, a ≤ s →
        HasDerivAt (fun s => (γ s).1 / ‖(γ s).1‖ * exp (-(θ s * I))) 0 s := fun s hs => by
      have h1 : HasDerivAt (fun s => (γ s).1) (spaceField ε M c (γ s)).1 s :=
        (hasFDerivAt_fst (𝕜 := ℝ) (p := γ s)).comp_hasDerivAt s (hγ s)
      have h2 := (hasDerivAt_norm (hγ s)
        (norm_ne_zero_iff.1 (by exact_mod_cast hne s hs))).ofReal_comp
      have h3 := (((hθ s).ofReal_comp.mul_const I).neg).cexp
      refine ((h1.div h2 (hne s hs)).mul h3).congr_deriv ?_
      have h4 := hne s hs
      have h5 : cut ε (level (toPlane (γ s))) = 1 := cut_eq_one hε (ha s hs).2.le
      simp only [spaceField, h5, Pi.neg_apply, Pi.div_apply]
      push_cast
      field_simp
      ring
    have h5 := constant_of_has_deriv_right_zero (a := a) (b := τ)
      (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hd s hs.1).hasDerivWithinAt) τ ⟨hτ, le_rfl⟩
    simp only [hθa, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one] at h5
    show _ = ‖(γ τ).1‖ * ((γ a).1 / ‖(γ a).1‖ * exp (θ τ * I))
    rw [← h5, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one,
      mul_div_cancel₀ _ (hne τ hτ)]
  have hf : ∀ τ, a ≤ τ → c (γ τ).1 = c (w₀ * exp (θ τ * I)) := fun τ hτ => by
    rw [heq τ hτ, hc.apply_mul_unit (by simp [hw₀, Complex.norm_exp_ofReal_mul_I]) (ha τ hτ).1.le]
  -- the angle does not pass a zero of `c`
  obtain ⟨w₁, hw₁, hcw₁⟩ := hc.nonempty
  obtain ⟨α, hα⟩ : ∃ α : ℝ, w₁ = w₀ * exp (α * I) := by
    have h1 : ‖w₁ / w₀‖ = 1 := by rw [norm_div, hw₁, hw₀, div_one]
    refine ⟨arg (w₁ / w₀), ?_⟩
    have h2 := Complex.norm_mul_exp_arg_mul_I (w₁ / w₀)
    rw [h1, Complex.ofReal_one, one_mul] at h2
    rw [h2, mul_div_cancel₀]
    exact norm_ne_zero_iff.1 (by rw [hw₀]; exact one_ne_zero)
  have hper : ∀ k : ℤ, c (w₀ * exp ((α + k * (2 * Real.pi) : ℝ) * I)) = 0 := fun k => by
    have h1 : exp ((α + k * (2 * Real.pi) : ℝ) * I) = exp (α * I) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨k, by push_cast; ring⟩
    rw [h1, ← hα, hcw₁]
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun τ => (hθ τ).continuousAt
  have hbar : ∀ k : ℤ, ∀ τ, a ≤ τ → θ τ ≠ α + k * (2 * Real.pi) := fun k τ hτ h1 =>
    h0 τ hτ (by rw [hf τ hτ, h1, hper k])
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  obtain ⟨k, hk⟩ := exists_int_gt (-α / (2 * Real.pi))
  obtain ⟨l, hl⟩ := exists_int_lt (-α / (2 * Real.pi))
  rw [div_lt_iff₀ hpi] at hk
  rw [lt_div_iff₀ hpi] at hl
  have hup : ∀ τ, a ≤ τ → θ τ ≤ α + k * (2 * Real.pi) := fun τ hτ => by
    by_contra! h1
    obtain ⟨σ, hσ, h2⟩ := intermediate_value_Icc hτ hθc.continuousOn
      ⟨show θ a ≤ α + k * (2 * Real.pi) by rw [hθa]; linarith, h1.le⟩
    exact hbar k σ hσ.1 h2
  have hlo : ∀ τ, a ≤ τ → α + l * (2 * Real.pi) ≤ θ τ := fun τ hτ => by
    by_contra! h1
    obtain ⟨σ, hσ, h2⟩ := intermediate_value_Icc' hτ hθc.continuousOn
      ⟨h1.le, show α + l * (2 * Real.pi) ≤ θ a by rw [hθa]; linarith⟩
    exact hbar l σ hσ.1 h2
  obtain ⟨L, hL⟩ : ∃ L, Tendsto θ atTop (𝓝 L) := by
    rcases (h0 a le_rfl).lt_or_gt with h1 | h1
    · refine exists_tendsto_of_nonpos hθ (a := a) (fun τ hτ => ?_) hlo
      by_contra! h2
      obtain ⟨σ, hσ, h3⟩ := intermediate_value_Icc hτ hcc.continuousOn ⟨h1.le, h2.le⟩
      exact h0 σ hσ.1 h3
    · refine exists_tendsto_of_nonneg hθ (a := a) (fun τ hτ => ?_) hup
      by_contra! h2
      obtain ⟨σ, hσ, h3⟩ := intermediate_value_Icc' hτ hcc.continuousOn ⟨h2.le, h1.le⟩
      exact h0 σ hσ.1 h3
  have hlim : Tendsto (fun τ => w₀ * exp (θ τ * I)) atTop (𝓝 (w₀ * exp (L * I))) :=
    ((Complex.continuous_exp.tendsto _).comp
      (((Complex.continuous_ofReal.tendsto L).comp hL).mul_const I)).const_mul w₀
  refine ⟨w₀ * exp (L * I), fun τ => w₀ * exp (θ τ * I), ?_, ?_, hlim, ?_⟩
  · rw [norm_mul, hw₀, Complex.norm_exp_ofReal_mul_I, one_mul]
  · refine eq_zero_of_tendsto hθ hL (((hc.contDiff.continuous.tendsto _).comp hlim).congr' ?_)
    filter_upwards [eventually_ge_atTop a] with τ hτ
    exact (hf τ hτ).symm
  · filter_upwards [eventually_ge_atTop a] with τ hτ
    exact heq τ hτ

end FurtherProofs.TautFoliation.RimField

end
