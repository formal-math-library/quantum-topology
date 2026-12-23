/-
The length of the orbits beside the disc of the space model.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Box

/-!
# The length of the orbits beside the disc

In the box of the space model the orbits that stay out of the unit cylinder rise, come nearer to the
axis and then go away from it, and turn at most once.  So their length is bounded, whatever the
speed.  Such are the orbits from below to the saddle of the plane model, and those upwards from it.

## Main results

* `RimField.eq_of_tendsto_saddle`: no orbit of the plane model returns to the saddle;
* `RimField.integral_abs_turning_le`: an orbit turns at most once;
* `RimField.integral_norm_spaceField_le`: its length is bounded.
-/

noncomputable section

open Set Filter Topology Complex
open scoped ContDiff

namespace FurtherProofs.TautFoliation.RimField

section Plane

variable {ε M : ℝ} {γ : ℝ → ℝ × ℝ} (hγ : ∀ τ, HasDerivAt γ (planeField ε M (γ τ)) τ)
  (hε : 0 < ε) (hM : 0 < M) (h0 : ∀ τ, 0 ≤ (γ τ).1)
include hγ hε hM h0

/-- An orbit that tends to the saddle is on the unit disc in the upper half and off it below. -/
theorem level_of_tendsto_saddle (h : Tendsto γ atTop (𝓝 (1, 0))) (τ : ℝ) :
    (0 ≤ (γ τ).2 → level (γ τ) ≤ 1) ∧ ((γ τ).2 ≤ 0 → 1 ≤ level (γ τ)) := by
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · by_contra! h2
    exact not_tendsto_nhds_of_tendsto_atTop (tendsto_height hγ hM h0 h1 h2) 0
      ((continuous_snd.tendsto ((1 : ℝ), (0 : ℝ))).comp h)
  · by_contra! h2
    have h3 := tendsto_nhds_unique h (tendsto_sink hγ hε hM h0 h1 h2)
    simp at h3

/-- An orbit from below that tends to the saddle stays out of the unit cylinder. -/
theorem one_le_fst_of_tendsto_saddle (h : Tendsto γ atTop (𝓝 (1, 0))) {a : ℝ} (ha : (γ a).2 < 0)
    {τ : ℝ} (hτ : a ≤ τ) : 1 ≤ (γ τ).1 := by
  refine le_of_tendsto ((continuous_fst.tendsto _).comp h) ?_
  filter_upwards [eventually_ge_atTop τ] with σ hσ
  exact neg_le_neg_iff.1 <| le_of_hasDerivAt_nonneg (f := fun σ => -(γ σ).1) hσ
    (fun s => (hasDerivAt_fst hγ s).neg) fun s hs => neg_nonneg.2 <|
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg two_pos.le (cut_nonneg _ _))
          (neg_of_tendsto_saddle hγ hε hM h0 h ha (hτ.trans hs.1.le)).le) (h0 s)

omit hγ hε hM h0 in
/-- Turned upside down and run backwards a curve from the saddle is one to the saddle. -/
theorem tendsto_reverse (h : Tendsto γ atBot (𝓝 (1, 0))) :
    Tendsto (fun σ => ((γ (-σ)).1, -(γ (-σ)).2)) atTop (𝓝 (1, 0)) := by
  have h1 : Continuous fun p : ℝ × ℝ => (p.1, -p.2) := by fun_prop
  have h2 := ((h1.tendsto ((1 : ℝ), (0 : ℝ))).comp h).comp tendsto_neg_atTop_atBot
  rwa [neg_zero] at h2

/-- An orbit upwards from the saddle stays out of the unit cylinder. -/
theorem one_le_fst_of_tendsto_saddle_atBot (h : Tendsto γ atBot (𝓝 (1, 0))) {b : ℝ}
    (hb : 0 < (γ b).2) {τ : ℝ} (hτ : τ ≤ b) : 1 ≤ (γ τ).1 := by
  have h1 := one_le_fst_of_tendsto_saddle (hasDerivAt_reverse hγ) hε hM (fun σ => h0 _)
    (tendsto_reverse h) (a := -b) (by simpa using hb) (neg_le_neg hτ)
  rwa [neg_neg] at h1

/-- **No orbit of the plane model returns to the saddle.** -/
theorem eq_of_tendsto_saddle (h : Tendsto γ atTop (𝓝 (1, 0))) (h' : Tendsto γ atBot (𝓝 (1, 0)))
    (τ : ℝ) : γ τ = (1, 0) := by
  have hl : ∀ τ, level (γ τ) = 1 := fun τ => by
    have h1 := level_of_tendsto_saddle hγ hε hM h0 h τ
    have h2 := level_of_tendsto_saddle (hasDerivAt_reverse hγ) hε hM (fun σ => h0 _)
      (tendsto_reverse h') (-τ)
    simp only [neg_neg, level, neg_sq] at h2
    rcases le_total 0 (γ τ).2 with h3 | h3
    · exact (h1.1 h3).antisymm (h2.2 (by linarith))
    · exact (h2.1 (by linarith)).antisymm (h1.2 h3)
  have hc : ∀ σ, (γ σ).2 = (γ τ).2 := fun σ => is_const_of_deriv_eq_zero
    (f := fun σ => (γ σ).2) (fun σ => (hasDerivAt_snd hγ σ).differentiableAt) (fun σ => by
      rw [(hasDerivAt_snd hγ σ).deriv, hl, lift_eq hε (by linarith)]
      norm_num) σ τ
  have h2 : (γ τ).2 = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun σ => (hc σ).symm)
    ((continuous_snd.tendsto ((1 : ℝ), (0 : ℝ))).comp h)
  have h3 : (γ τ).1 + (γ τ).2 ^ 2 = 1 := hl τ
  exact Prod.ext (by rw [h2] at h3; linarith) h2

end Plane

variable {ε M : ℝ} {c : ℂ → ℝ} {γ : ℝ → ℂ × ℝ}

/-- The direction of an orbit outside the small cylinder. -/
theorem fst_eq_exp (hc : IsTurning c) (hγ : ∀ τ, HasDerivAt γ (spaceField ε M c (γ τ)) τ) {a b : ℝ}
    (h : ∀ τ ∈ Icc a b, 1 / 2 ≤ ‖(γ τ).1‖) {τ : ℝ} (hτ : τ ∈ Icc a b) :
    (γ τ).1 = ‖(γ τ).1‖ * ((γ a).1 / ‖(γ a).1‖ *
      exp ((∫ s in a..τ, cut ε (level (toPlane (γ s))) * c (γ s).1 : ℝ) * I)) := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun τ => (hγ τ).continuousAt
  have hne : ∀ τ ∈ Icc a b, (‖(γ τ).1‖ : ℂ) ≠ 0 := fun τ hτ => by
    rw [Complex.ofReal_ne_zero]
    linarith [h τ hτ]
  have hcc : Continuous fun τ => cut ε (level (toPlane (γ τ))) * c (γ τ).1 :=
    (((contDiff_cut ε).comp (contDiff_level.comp contDiff_toPlane)).continuous.comp hγc).mul
      (hc.contDiff.continuous.comp (continuous_fst.comp hγc))
  set θ : ℝ → ℝ := fun τ => ∫ s in a..τ, cut ε (level (toPlane (γ s))) * c (γ s).1
  have hθ : ∀ τ, HasDerivAt θ (cut ε (level (toPlane (γ τ))) * c (γ τ).1) τ := fun τ =>
    intervalIntegral.integral_hasDerivAt_right (hcc.intervalIntegrable _ _)
      (hcc.stronglyMeasurableAtFilter _ _) hcc.continuousAt
  have hθa : θ a = 0 := intervalIntegral.integral_same
  have hd : ∀ s ∈ Icc a b,
      HasDerivAt (fun s => (γ s).1 / ‖(γ s).1‖ * exp (-(θ s * I))) 0 s := fun s hs => by
    have h1 : HasDerivAt (fun s => (γ s).1) (spaceField ε M c (γ s)).1 s :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := γ s)).comp_hasDerivAt s (hγ s)
    have h2 := (hasDerivAt_norm (hγ s)
      (norm_ne_zero_iff.1 (by exact_mod_cast hne s hs))).ofReal_comp
    have h3 := (((hθ s).ofReal_comp.mul_const I).neg).cexp
    refine ((h1.div h2 (hne s hs)).mul h3).congr_deriv ?_
    have h4 := hne s hs
    simp only [spaceField, Pi.neg_apply, Pi.div_apply]
    push_cast
    field_simp
    ring
  have h5 := constant_of_has_deriv_right_zero (a := a) (b := τ)
    (fun s hs => (hd s ⟨hs.1, hs.2.trans hτ.2⟩).continuousAt.continuousWithinAt)
    (fun s hs => (hd s ⟨hs.1, hs.2.le.trans hτ.2⟩).hasDerivWithinAt) τ ⟨hτ.1, le_rfl⟩
  simp only [hθa, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one] at h5
  rw [← h5, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one,
    mul_div_cancel₀ _ (hne τ hτ)]

/-- **An orbit outside the small cylinder turns at most once about the axis.** -/
theorem integral_abs_turning_le (hc : IsTurning c)
    (hγ : ∀ τ, HasDerivAt γ (spaceField ε M c (γ τ)) τ) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ τ ∈ Icc a b, 1 / 2 ≤ ‖(γ τ).1‖) :
    ∫ τ in a..b, |cut ε (level (toPlane (γ τ))) * c (γ τ).1| ≤ 2 * Real.pi := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun τ => (hγ τ).continuousAt
  have hne : ∀ τ ∈ Icc a b, (‖(γ τ).1‖ : ℂ) ≠ 0 := fun τ hτ => by
    rw [Complex.ofReal_ne_zero]
    linarith [h τ hτ]
  have hcc : Continuous fun τ => c (γ τ).1 :=
    hc.contDiff.continuous.comp (continuous_fst.comp hγc)
  set f : ℝ → ℝ := fun τ => cut ε (level (toPlane (γ τ))) * c (γ τ).1
  have hf : Continuous f :=
    ((contDiff_cut ε).comp (contDiff_level.comp contDiff_toPlane)).continuous.comp hγc |>.mul hcc
  have hstep : ∀ σ ∈ Icc a b, ∀ τ ∈ Icc a b, c (γ σ).1 = 0 → c (γ τ).1 = 0 :=
    fun σ hσ τ hτ h0 => by
      rw [fst_eq_of_turning_eq_zero hc hγ h hσ h0 hτ, hc.apply_mul_unit ?_ (h τ hτ),
        hc.apply_div_norm (h σ hσ), h0]
      rw [norm_div, Complex.norm_real, norm_norm, div_self]
      exact_mod_cast hne σ hσ
  by_cases h0 : c (γ a).1 = 0
  · have h1 : ∫ τ in a..b, |f τ| = ∫ _ in a..b, (0 : ℝ) :=
      intervalIntegral.integral_congr fun τ hτ => by
        rw [uIcc_of_le hab] at hτ
        simp [f, hstep a ⟨le_rfl, hab⟩ τ hτ h0]
    rw [h1, intervalIntegral.integral_zero]
    exact Real.two_pi_pos.le
  have h0' : ∀ τ ∈ Icc a b, c (γ τ).1 ≠ 0 := fun τ hτ h1 => h0 (hstep τ hτ a ⟨le_rfl, hab⟩ h1)
  have habs : ∫ τ in a..b, |f τ| = |∫ τ in a..b, f τ| := by
    have hk := fun τ => cut_nonneg ε (level (toPlane (γ τ)))
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · have h2 : ∀ τ ∈ Icc a b, f τ ≤ 0 := fun τ hτ => by
        refine mul_nonpos_of_nonneg_of_nonpos (hk τ) ?_
        by_contra! h3
        obtain ⟨σ, hσ, h4⟩ := intermediate_value_Icc hτ.1 hcc.continuousOn ⟨h1.le, h3.le⟩
        exact h0' σ ⟨hσ.1, hσ.2.trans hτ.2⟩ h4
      have h3 : ∫ τ in a..b, |f τ| = -∫ τ in a..b, f τ := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun τ hτ => abs_of_nonpos (h2 τ ?_)
        rwa [uIcc_of_le hab] at hτ
      rw [← abs_neg, ← h3, abs_of_nonneg]
      exact intervalIntegral.integral_nonneg hab fun τ _ => abs_nonneg _
    · have h2 : ∀ τ ∈ Icc a b, 0 ≤ f τ := fun τ hτ => by
        refine mul_nonneg (hk τ) ?_
        by_contra! h3
        obtain ⟨σ, hσ, h4⟩ := intermediate_value_Icc' hτ.1 hcc.continuousOn ⟨h3.le, h1.le⟩
        exact h0' σ ⟨hσ.1, hσ.2.trans hτ.2⟩ h4
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg hab h2)]
      refine intervalIntegral.integral_congr fun τ hτ => abs_of_nonneg (h2 τ ?_)
      rwa [uIcc_of_le hab] at hτ
  rw [habs]
  by_contra! hlt
  set w₀ : ℂ := (γ a).1 / ‖(γ a).1‖
  have hw₀ : ‖w₀‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self]
    exact_mod_cast hne a ⟨le_rfl, hab⟩
  obtain ⟨w₁, hw₁, hcw₁⟩ := hc.nonempty
  obtain ⟨α, hα⟩ : ∃ α : ℝ, w₁ = w₀ * exp (α * I) := by
    have h1 : ‖w₁ / w₀‖ = 1 := by rw [norm_div, hw₁, hw₀, div_one]
    refine ⟨arg (w₁ / w₀), ?_⟩
    have h2 := Complex.norm_mul_exp_arg_mul_I (w₁ / w₀)
    rw [h1, Complex.ofReal_one, one_mul] at h2
    rw [h2, mul_div_cancel₀]
    exact norm_ne_zero_iff.1 (by rw [hw₀]; exact one_ne_zero)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, α + k * (2 * Real.pi) ∈ uIcc 0 (∫ τ in a..b, f τ) := by
    rcases lt_abs.1 hlt with h1 | h1
    · obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos α 0
      refine ⟨k, ?_⟩
      rw [zsmul_eq_mul] at hk
      rw [uIcc_of_le (by linarith [Real.two_pi_pos])]
      exact ⟨hk.1, by linarith [hk.2]⟩
    · obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos α (-(2 * Real.pi))
      refine ⟨k, ?_⟩
      rw [zsmul_eq_mul] at hk
      rw [uIcc_of_ge (by linarith [Real.two_pi_pos])]
      exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hθ : ContinuousOn (fun τ => ∫ s in a..τ, f s) (uIcc a b) :=
    (intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable _ _) a).continuousOn
  obtain ⟨τ, hτ, h1⟩ := intermediate_value_uIcc hθ (by simpa using hk)
  rw [uIcc_of_le hab] at hτ
  refine h0' τ hτ ?_
  have h2 := fst_eq_exp hc hγ h hτ
  rw [show ∫ s in a..τ, cut ε (level (toPlane (γ s))) * c (γ s).1 = α + k * (2 * Real.pi) from h1,
    show exp ((α + k * (2 * Real.pi) : ℝ) * I) = exp (α * I) from
      Complex.exp_eq_exp_iff_exists_int.2 ⟨k, by push_cast; ring⟩, ← hα] at h2
  rw [h2, hc.apply_mul_unit hw₁ (h τ hτ), hcw₁]

/-- **The length of an orbit in the box outside the unit cylinder** is bounded. -/
theorem integral_norm_spaceField_le (hε1 : ε ≤ 1) (hM : 0 < M) (hc : IsTurning c)
    (hγ : ∀ τ, HasDerivAt γ (spaceField ε M c (γ τ)) τ) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ τ ∈ Icc a b, γ τ ∈ box ε ∧ 1 ≤ ‖(γ τ).1‖) :
    ∫ τ in a..b, (‖(spaceField ε M c (γ τ)).1‖ + |(spaceField ε M c (γ τ)).2|) ≤ 22 := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun τ => (hγ τ).continuousAt
  have hk : Continuous fun τ => cut ε (level (toPlane (γ τ))) :=
    ((contDiff_cut ε).comp (contDiff_level.comp contDiff_toPlane)).continuous.comp hγc
  have hn : Continuous fun τ => ‖(γ τ).1‖ := (continuous_fst.comp hγc).norm
  have ht : Continuous fun τ => (γ τ).2 := continuous_snd.comp hγc
  have hv : Continuous fun τ => spaceField ε M c (γ τ) :=
    (contDiff_spaceField ε M hc.contDiff).continuous.comp hγc
  have hle2 : ∀ τ ∈ Icc a b, ‖(γ τ).1‖ ≤ 2 := fun τ hτ => by
    have h1 := (h τ hτ).1.1
    rw [normSq_eq_norm_sq] at h1
    nlinarith [norm_nonneg (γ τ).1]
  have hlift : ∀ τ ∈ Icc a b, 0 ≤ (spaceField ε M c (γ τ)).2 := fun τ hτ => lift_nonneg hM (by
    have h1 : 1 ≤ ‖(γ τ).1‖ ^ 2 := one_le_pow₀ (h τ hτ).2
    rw [← normSq_eq_norm_sq] at h1
    simp only [level, toPlane]
    nlinarith [sq_nonneg (γ τ).2])
  -- the height
  have hsnd : ∀ τ, HasDerivAt (fun σ => (γ σ).2) (spaceField ε M c (γ τ)).2 τ := fun τ =>
    (hasFDerivAt_snd (𝕜 := ℝ) (p := γ τ)).comp_hasDerivAt τ (hγ τ)
  have h2 : ∫ τ in a..b, |(spaceField ε M c (γ τ)).2| ≤ 4 := by
    have h3 : ∫ τ in a..b, |(spaceField ε M c (γ τ)).2| = ∫ τ in a..b, (spaceField ε M c (γ τ)).2 :=
      intervalIntegral.integral_congr fun τ hτ => abs_of_nonneg (hlift τ (by
        rwa [uIcc_of_le hab] at hτ))
    rw [h3, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hsnd τ)
      ((continuous_snd.comp hv).intervalIntegrable _ _)]
    linarith [(h a ⟨le_rfl, hab⟩).1.2.1, (h b ⟨hab, le_rfl⟩).1.2.2]
  have hmono : MonotoneOn (fun σ => (γ σ).2) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ht.continuousOn
      (fun τ _ => (hsnd τ).differentiableAt.differentiableWithinAt) fun τ hτ => ?_
    rw [(hsnd τ).deriv]
    exact hlift τ (interior_subset hτ)
  -- the radius
  set f : ℝ → ℝ := fun τ => cut ε (level (toPlane (γ τ))) * (γ τ).2 * ‖(γ τ).1‖
  have hf : Continuous f := (hk.mul ht).mul hn
  have hR : ∀ τ ∈ Icc a b, HasDerivAt (fun σ => ‖(γ σ).1‖) (f τ) τ := fun τ hτ =>
    hasDerivAt_norm (hγ τ) (norm_ne_zero_iff.1 (by linarith [(h τ hτ).2]))
  have hpiece : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      ((∀ τ ∈ Icc u v, (γ τ).2 ≤ 0) ∨ ∀ τ ∈ Icc u v, 0 ≤ (γ τ).2) → ∫ τ in u..v, |f τ| ≤ 1 :=
    fun {u v} hu hv huv hs => by
    have h3 : ∫ τ in u..v, f τ = ‖(γ v).1‖ - ‖(γ u).1‖ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ => hR τ (by
        rw [uIcc_of_le huv] at hτ
        exact ⟨hu.1.trans hτ.1, hτ.2.trans hv.2⟩)) (hf.intervalIntegrable _ _)
    have h4 := hle2 u hu
    have h5 := hle2 v hv
    rcases hs with hs | hs
    · have h6 : ∫ τ in u..v, |f τ| = ∫ τ in u..v, -f τ :=
        intervalIntegral.integral_congr fun τ hτ => abs_of_nonpos <| by
          rw [uIcc_of_le huv] at hτ
          exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (cut_nonneg _ _) (hs τ hτ)) (norm_nonneg _)
      rw [h6, intervalIntegral.integral_neg, h3]
      linarith [(h v hv).2]
    · have h6 : ∫ τ in u..v, |f τ| = ∫ τ in u..v, f τ :=
        intervalIntegral.integral_congr fun τ hτ => abs_of_nonneg <| by
          rw [uIcc_of_le huv] at hτ
          exact mul_nonneg (mul_nonneg (cut_nonneg _ _) (hs τ hτ)) (norm_nonneg _)
      rw [h6, h3]
      linarith [(h u hu).2]
  have h1 : ∫ τ in a..b, |f τ| ≤ 2 := by
    have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
    have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
    rcases le_or_gt 0 (γ a).2 with h3 | h3
    · exact (hpiece ha hb hab (.inr fun τ hτ => h3.trans (hmono ha hτ hτ.1))).trans one_le_two
    rcases le_or_gt (γ b).2 0 with h4 | h4
    · exact (hpiece ha hb hab (.inl fun τ hτ => (hmono hτ hb hτ.2).trans h4)).trans one_le_two
    obtain ⟨m, hm, h5⟩ := intermediate_value_Icc hab ht.continuousOn ⟨h3.le, h4.le⟩
    have h5' : (γ m).2 = 0 := h5
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.abs.intervalIntegrable a m)
      (hf.abs.intervalIntegrable m b)]
    have h6 := hpiece ha hm hm.1 (.inl fun τ hτ =>
      (hmono ⟨hτ.1, hτ.2.trans hm.2⟩ hm hτ.2).trans h5'.le)
    have h7 := hpiece hm hb hm.2 (.inr fun τ hτ =>
      h5'.ge.trans (hmono hm ⟨hm.1.trans hτ.1, hτ.2⟩ hτ.1))
    linarith
  -- the angle
  have h3 := integral_abs_turning_le hc hγ hab fun τ hτ =>
    (by norm_num : (1 : ℝ) / 2 ≤ 1).trans (h τ hτ).2
  set g : ℝ → ℝ := fun τ => cut ε (level (toPlane (γ τ))) * c (γ τ).1
  have hg : Continuous g := hk.mul (hc.contDiff.continuous.comp (continuous_fst.comp hγc))
  have h4 : ∫ τ in a..b, (‖(spaceField ε M c (γ τ)).1‖ + |(spaceField ε M c (γ τ)).2|) ≤
      ∫ τ in a..b, (|f τ| + 2 * |g τ| + |(spaceField ε M c (γ τ)).2|) := by
    refine intervalIntegral.integral_mono_on hab
      (((continuous_fst.comp hv).norm.add (continuous_snd.comp hv).abs).intervalIntegrable _ _)
      (((hf.abs.add (hg.abs.const_mul 2)).add
        (continuous_snd.comp hv).abs).intervalIntegrable _ _) fun τ hτ => ?_
    refine add_le_add_left ?_ _
    have h5 : (spaceField ε M c (γ τ)).1 = ((cut ε (level (toPlane (γ τ))) * (γ τ).2 : ℝ) : ℂ) *
        (γ τ).1 + (g τ : ℂ) * I * (γ τ).1 := by
      simp only [spaceField, g]
      push_cast
      ring
    rw [h5]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul _ ‖(γ τ).1‖, abs_norm]
    · rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        mul_comm]
      exact mul_le_mul_of_nonneg_right (hle2 τ hτ) (abs_nonneg _)
  have h5 : Continuous fun τ => |f τ| + 2 * |g τ| := hf.abs.add (hg.abs.const_mul 2)
  have h6 : Continuous fun τ => |(spaceField ε M c (γ τ)).2| := (continuous_snd.comp hv).abs
  refine h4.trans ?_
  rw [intervalIntegral.integral_add (h5.intervalIntegrable _ _) (h6.intervalIntegrable _ _),
    intervalIntegral.integral_add (hf.abs.intervalIntegrable _ _)
      ((hg.abs.const_mul 2).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  linarith [Real.pi_le_four]

end FurtherProofs.TautFoliation.RimField

end
