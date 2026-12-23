/-
The orbits of the space model near an arc of the unit circle between two zeros.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Turning

/-!
# The orbits near an arc of the unit circle

On an arc of the unit circle between two zeros of the function `c` the space model runs from the
zero where `c` grows to the one where it falls.  Near the arc the functions `|z| + t` and `|z| - t`
are carried along by themselves, and the flow is linear in suitable coordinates.

## Main definitions

* `RimField.cayley`: the solution of `2 u' = u² - 1`;
* `RimField.sheetPoint`: the point with given values of `|z| + t` and `|z| - t`;
* `RimField.IsRimOrbit`: an orbit on the unit circle.

## Main results

* `RimField.exists_isRimOrbit`: the orbit through a point where `c` does not vanish;
* `RimField.hasDerivAt_arcPoint`: the orbits near it.
-/

noncomputable section

open Set Filter Topology Complex
open scoped ContDiff

namespace FurtherProofs.TautFoliation.RimField

variable {ε M : ℝ} {c : ℂ → ℝ}

/-- The solution of `2 u' = u² - 1`. -/
def cayley (a : ℝ) : ℝ := (1 + a) / (1 - a)

/-- The point over a point of the unit circle with given values of `|z| + t` and `|z| - t`. -/
def sheetPoint (w : ℂ) (a b : ℝ) : ℂ × ℝ := ((((a + b) / 2 : ℝ) : ℂ) * w, (a - b) / 2)

theorem hasDerivAt_cayley {a : ℝ} (ha : a ≠ 1) : HasDerivAt cayley (2 / (1 - a) ^ 2) a := by
  have h : 1 - a ≠ 0 := sub_ne_zero.2 ha.symm
  refine (((hasDerivAt_id a).const_add 1).div ((hasDerivAt_id a).const_sub 1) h).congr_deriv ?_
  simp only [id]
  congr 1
  ring

theorem contDiffAt_cayley {a : ℝ} (ha : a ≠ 1) : ContDiffAt ℝ ∞ cayley a :=
  (contDiffAt_const.add contDiffAt_id).div (contDiffAt_const.sub contDiffAt_id)
    (sub_ne_zero.2 ha.symm)

theorem mul_two_div_sq {a : ℝ} (ha : a ≠ 1) : a * (2 / (1 - a) ^ 2) = (cayley a ^ 2 - 1) / 2 := by
  have h : 1 - a ≠ 0 := sub_ne_zero.2 ha.symm
  rw [cayley]
  field_simp
  ring

/-- An orbit on the unit circle from a zero where `c` grows to one where it falls. -/
structure IsRimOrbit (c : ℂ → ℝ) (u : ℝ → ℂ) (w w' : ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ u
  norm_eq : ∀ τ, ‖u τ‖ = 1
  hasDerivAt : ∀ τ, HasDerivAt u (c (u τ) * I * u τ) τ
  source_mem : w ∈ rimZeros c 1
  target_mem : w' ∈ rimZeros c (-1)
  tendsto_atBot : Tendsto u atBot (𝓝 w)
  tendsto_atTop : Tendsto u atTop (𝓝 w')

/-- Run backwards it follows the opposite function. -/
theorem IsRimOrbit.reverse {u : ℝ → ℂ} {w w' : ℂ} (h : IsRimOrbit c u w w') :
    IsRimOrbit (fun z => -c z) (fun τ => u (-τ)) w' w where
  contDiff := h.contDiff.comp contDiff_neg
  norm_eq _ := h.norm_eq _
  hasDerivAt τ := ((h.hasDerivAt (-τ)).scomp τ (hasDerivAt_neg τ)).congr_deriv (by simp)
  source_mem := by
    rw [rimZeros_neg]
    exact h.target_mem
  target_mem := by
    rw [rimZeros_neg, neg_neg]
    exact h.source_mem
  tendsto_atBot := h.tendsto_atTop.comp tendsto_neg_atBot_atTop
  tendsto_atTop := h.tendsto_atBot.comp tendsto_neg_atTop_atBot

/-- A curve on the unit circle that follows `c` and tends to a zero comes to one where `c` falls. -/
theorem mem_rimZeros_of_tendsto (hc : IsTurning c) {u : ℝ → ℂ} (hu : ∀ τ, ‖u τ‖ = 1)
    (hd : ∀ τ, HasDerivAt u (c (u τ) * I * u τ) τ) (h0 : ∀ τ, c (u τ) ≠ 0) {w : ℂ}
    (hw : ‖w‖ = 1) (hcw : c w = 0) (h : Tendsto u atTop (𝓝 w)) : w ∈ rimZeros c (-1) := by
  obtain ⟨σ, hσ, hl⟩ := hc.linear w hw hcw
  rcases hσ with rfl | rfl
  · exfalso
    have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw]; exact one_ne_zero)
    -- the angle from `w`
    have hθ : Tendsto (fun τ => arg (u τ / w)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun τ => u τ / w) atTop (𝓝 1) := by
        simpa [hw0] using h.div_const w
      have h2 := (continuousAt_arg (x := 1) (by simp)).tendsto.comp h1
      rwa [arg_one] at h2
    have hexp : ∀ τ, w * exp (arg (u τ / w) * I) = u τ := fun τ => by
      have h1 := Complex.norm_mul_exp_arg_mul_I (u τ / w)
      rw [norm_div, hu, hw, div_one, Complex.ofReal_one, one_mul] at h1
      rw [h1, mul_div_cancel₀ _ hw0]
    obtain ⟨a, ha⟩ := ((hθ.eventually hl).and (hθ.eventually (Ioo_mem_nhds
      (neg_lt_zero.2 Real.pi_pos) Real.pi_pos))).exists_forall_of_atTop
    -- the real part of `u / w` does not grow
    set f : ℝ → ℝ := fun τ => (u τ / w).re
    have hf : ∀ τ, HasDerivAt f (-(c (u τ) * (u τ / w).im)) τ := fun τ => by
      have h1 := (Complex.reCLM.hasFDerivAt (x := u τ / w)).comp_hasDerivAt τ ((hd τ).div_const w)
      refine h1.congr_deriv ?_
      rw [show c (u τ) * I * u τ / w = c (u τ) * (I * (u τ / w)) by ring]
      simp
    have hle : ∀ τ, a ≤ τ → 1 ≤ f τ := fun τ hτ => by
      have hlim : Tendsto f atTop (𝓝 1) := by
        have h1 := (Complex.continuous_re.tendsto _).comp (h.div_const w)
        rwa [div_self hw0] at h1
      refine le_of_tendsto hlim ((eventually_ge_atTop τ).mono fun σ hσ => ?_)
      refine neg_le_neg_iff.1 (le_of_hasDerivAt_nonneg (f := fun τ => -f τ) hσ
        (fun σ => (hf σ).neg) fun ρ hρ => ?_)
      obtain ⟨h1, h2⟩ := ha ρ (hτ.trans hρ.1.le)
      rw [hexp, one_mul] at h1
      rw [neg_neg, h1]
      have h3 : (u ρ / w).im = Real.sin (arg (u ρ / w)) := by
        rw [Complex.sin_arg, norm_div, hu, hw, div_one, div_one]
      rw [h3]
      rcases le_total 0 (arg (u ρ / w)) with h4 | h4
      · exact mul_nonneg h4 (Real.sin_nonneg_of_nonneg_of_le_pi h4 h2.2.le)
      · exact mul_nonneg_of_nonpos_of_nonpos h4
          (Real.sin_nonpos_of_nonpos_of_neg_pi_le h4 h2.1.le)
    have h1 : u a / w = 1 := by
      have h2 : normSq (u a / w) = 1 := by
        rw [normSq_eq_norm_sq, norm_div, hu, hw, div_one, one_pow]
      have h3 : 1 ≤ (u a / w).re := hle a le_rfl
      rw [normSq_apply] at h2
      refine Complex.ext (by rw [one_re]; nlinarith [mul_self_nonneg (u a / w).im]) ?_
      have h4 : (u a / w).im * (u a / w).im ≤ 0 := by nlinarith
      exact mul_self_eq_zero.1 (le_antisymm h4 (mul_self_nonneg _))
    exact h0 a (by rw [(div_eq_one_iff_eq hw0).1 h1, hcw])
  · exact ⟨hw, hl⟩

/-- A curve on the unit circle that follows `c` comes to a zero where `c` falls. -/
theorem exists_tendsto_unit (hc : IsTurning c) {u : ℝ → ℂ} (hu : ∀ τ, ‖u τ‖ = 1)
    (hd : ∀ τ, HasDerivAt u (c (u τ) * I * u τ) τ) (h0 : ∀ τ, c (u τ) ≠ 0) :
    ∃ w ∈ rimZeros c (-1), Tendsto u atTop (𝓝 w) := by
  have hplane : ∀ τ, toPlane (u τ, 0) = (1, 0) := fun τ => by
    simp [toPlane, normSq_eq_norm_sq, hu]
  obtain ⟨w, hw, hcw, h⟩ := exists_tendsto_rim (ε := 1) (M := 1) (γ := fun τ => (u τ, 0)) one_pos hc
    (fun τ => ((hd τ).prodMk (hasDerivAt_const τ (0 : ℝ))).congr_deriv (by
      simp [spaceField, hplane, level, cut_eq_one one_pos (show (1 : ℝ) ≤ 1 + 1 by norm_num),
        lift_eq one_pos (show (1 : ℝ) ≤ 1 + 1 by norm_num)]))
    (by simpa only [hplane] using tendsto_const_nhds)
  have h1 : Tendsto u atTop (𝓝 w) := (continuous_fst.tendsto _).comp h
  exact ⟨w, mem_rimZeros_of_tendsto hc hu hd h0 hw hcw h1, h1⟩

/-- **The orbit on the unit circle** through a point where `c` does not vanish. -/
theorem exists_isRimOrbit (hc : IsTurning c) {v : ℂ} (hv : ‖v‖ = 1) (h0 : c v ≠ 0) :
    ∃ u w w', IsRimOrbit c u w w' ∧ u 0 = v := by
  obtain ⟨Θ, hΘc, hΘ0, hΘ, -⟩ := exists_flow one_pos 1 hc.contDiff
  set γ : ℝ → ℂ × ℝ := fun τ => Θ τ (v, 0)
  have hγ : ∀ τ, HasDerivAt γ (spaceField 1 1 c (γ τ)) τ := fun τ => hΘ τ _
  have hγ0 : γ 0 = (v, 0) := hΘ0 _
  have hplane : ∀ τ, toPlane (γ τ) = (1, 0) := fun τ => by
    have h1 : toPlane (γ 0) = (1, 0) := by simp [hγ0, toPlane, normSq_eq_norm_sq, hv]
    rw [← h1]
    refine eq_of_field_eq_zero (ε := 1) (M := 1) (γ := fun τ => toPlane (γ τ))
      (fun τ => hasDerivAt_plane (hγ τ)) ?_ τ
    rw [h1]
    simp [planeField, level, lift_eq one_pos (show (1 : ℝ) ≤ 1 + 1 by norm_num)]
  have hn : ∀ τ, ‖(γ τ).1‖ = 1 := fun τ => by
    have h1 : normSq (γ τ).1 = 1 := congrArg Prod.fst (hplane τ)
    rw [normSq_eq_norm_sq] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  have hd : ∀ τ, HasDerivAt (fun τ => (γ τ).1) (c (γ τ).1 * I * (γ τ).1) τ := fun τ => by
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := γ τ)).comp_hasDerivAt τ (hγ τ)
    refine h1.congr_deriv ?_
    have h2 : (γ τ).2 = 0 := congrArg Prod.snd (hplane τ)
    simp [spaceField, hplane, level, h2, cut_eq_one one_pos (show (1 : ℝ) ≤ 1 + 1 by norm_num)]
  have hne : ∀ τ, c (γ τ).1 ≠ 0 := fun τ h => h0 <| by
    have h1 := fst_eq_of_turning_eq_zero hc hγ (a := min 0 τ) (b := max 0 τ) (σ := τ) (τ := 0)
      (fun s _ => by rw [hn]; norm_num) ⟨min_le_right _ _, le_max_right _ _⟩ h
      ⟨min_le_left _ _, le_max_left _ _⟩
    rw [hn, hn, hγ0, Complex.ofReal_one, one_mul, div_one] at h1
    rw [show v = (γ τ).1 from h1, h]
  obtain ⟨w', hw', htop⟩ := exists_tendsto_unit hc hn hd hne
  obtain ⟨w, hw, hbot⟩ := exists_tendsto_unit hc.neg (u := fun τ => (γ (-τ)).1) (fun τ => hn _)
    (fun τ => ((hd (-τ)).scomp τ (hasDerivAt_neg τ)).congr_deriv (by simp))
    fun τ => neg_ne_zero.2 (hne _)
  rw [rimZeros_neg, neg_neg] at hw
  refine ⟨fun τ => (γ τ).1, w, w', ⟨?_, hn, hd, hw, hw', ?_, htop⟩, by simp [hγ0]⟩
  · exact contDiff_fst.comp (hΘc.comp (contDiff_id.prodMk contDiff_const))
  · exact (hbot.comp tendsto_neg_atBot_atTop).congr fun τ => by simp

theorem level_sheetPoint {w : ℂ} (hw : ‖w‖ = 1) (a b : ℝ) :
    level (toPlane (sheetPoint w a b)) = (a ^ 2 + b ^ 2) / 2 := by
  simp only [level, toPlane, sheetPoint, normSq_eq_norm_sq, norm_mul, hw, Complex.norm_real,
    mul_one, Real.norm_eq_abs, sq_abs]
  ring

/-- The functions `|z| + t` and `|z| - t` are carried along by themselves. -/
theorem hasDerivAt_sheetPoint (hε : 0 < ε) (hc : IsTurning c) {u : ℝ → ℂ} {a b : ℝ → ℝ} {τ : ℝ}
    (hu : ‖u τ‖ = 1) (hd : HasDerivAt u (c (u τ) * I * u τ) τ)
    (ha : HasDerivAt a ((a τ ^ 2 - 1) / 2) τ) (hb : HasDerivAt b ((1 - b τ ^ 2) / 2) τ)
    (h1 : 1 ≤ a τ + b τ) (h2 : a τ ^ 2 + b τ ^ 2 ≤ 2 + 2 * ε) :
    HasDerivAt (fun τ => sheetPoint (u τ) (a τ) (b τ))
      (spaceField ε M c (sheetPoint (u τ) (a τ) (b τ))) τ := by
  have hl := level_sheetPoint hu (a τ) (b τ)
  refine ((((ha.add hb).div_const 2).ofReal_comp.mul hd).prodMk
    ((ha.sub hb).div_const 2)).congr_deriv ?_
  rw [spaceField, hl, cut_eq_one hε (by linarith), lift_eq hε (by linarith)]
  refine Prod.ext ?_ ?_
  · simp only [sheetPoint]
    rw [hc.apply_mul_unit hu (by linarith)]
    simp only [Pi.add_apply]
    push_cast
    ring
  · simp only
    ring

/-- The point near an orbit `u` on the unit circle with given linear coordinates. -/
def arcPoint (u : ℝ → ℂ) (A B τ : ℝ) : ℂ × ℝ :=
  sheetPoint (u τ) (cayley (A * Real.exp τ)) (cayley (B * Real.exp (-τ)))

/-- Turned upside down the linear coordinates change places. -/
theorem arcPoint_neg (u : ℝ → ℂ) (A B τ : ℝ) :
    ((arcPoint (fun τ => u (-τ)) A B τ).1, -(arcPoint (fun τ => u (-τ)) A B τ).2) =
      arcPoint u B A (-τ) := by
  refine Prod.ext ?_ ?_
  · simp [arcPoint, sheetPoint, add_comm]
  · simp only [arcPoint, sheetPoint, neg_neg]
    ring

theorem cayley_zero : cayley 0 = 1 := by simp [cayley]

theorem cayley_lt_one_iff {a : ℝ} (ha : a < 1) : cayley a < 1 ↔ a < 0 := by
  rw [cayley, div_lt_one (by linarith)]
  constructor <;> intro h <;> linarith

/-- Near zero the function `cayley` is near one. -/
theorem exists_cayley_near (hε : 0 < ε) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∀ x, |x| ≤ η → 1 / 2 ≤ cayley x ∧ cayley x ^ 2 ≤ 1 + ε := by
  have hc : ContinuousAt cayley 0 := (contDiffAt_cayley (by norm_num)).continuousAt
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1
    ((hc.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < cayley 0 by rw [cayley_zero]; norm_num))).and
      ((hc.pow 2).eventually (gt_mem_nhds (show cayley 0 ^ 2 < 1 + ε by
        rw [cayley_zero]
        linarith))))
  refine ⟨min (δ / 2) (1 / 2), ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩,
    fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := h (y := x) (by
    rw [Real.dist_eq, sub_zero]
    exact (hx.trans (min_le_left _ _)).trans_lt (half_lt_self hδ))
  exact ⟨h1.le, h2.le⟩

/-- **The orbits near an orbit on the unit circle** are linear in suitable coordinates. -/
theorem hasDerivAt_arcPoint (hε : 0 < ε) (hc : IsTurning c) {u : ℝ → ℂ} (hu : ∀ τ, ‖u τ‖ = 1)
    (hd : ∀ τ, HasDerivAt u (c (u τ) * I * u τ) τ) {η : ℝ} (hη : η < 1)
    (h : ∀ x, |x| ≤ η → 1 / 2 ≤ cayley x ∧ cayley x ^ 2 ≤ 1 + ε) {A B τ : ℝ}
    (hA : |A * Real.exp τ| ≤ η) (hB : |B * Real.exp (-τ)| ≤ η) :
    HasDerivAt (arcPoint u A B) (spaceField ε M c (arcPoint u A B τ)) τ := by
  have hA1 : A * Real.exp τ ≠ 1 := fun h1 => by
    rw [h1, abs_one] at hA
    linarith
  have hB1 : B * Real.exp (-τ) ≠ 1 := fun h1 => by
    rw [h1, abs_one] at hB
    linarith
  have h1 := (hasDerivAt_cayley hA1).comp τ ((Real.hasDerivAt_exp τ).const_mul A)
  have h2 := (hasDerivAt_cayley hB1).comp τ ((hasDerivAt_neg τ).exp.const_mul B)
  refine hasDerivAt_sheetPoint hε hc (hu τ) (hd τ)
    (a := fun τ => cayley (A * Real.exp τ)) (b := fun τ => cayley (B * Real.exp (-τ)))
    (h1.congr_deriv ?_) (h2.congr_deriv ?_) (by linarith [(h _ hA).1, (h _ hB).1])
    (by linarith [(h _ hA).2, (h _ hB).2])
  · rw [← mul_two_div_sq hA1, mul_comm]
  · have h3 := mul_two_div_sq hB1
    linear_combination (-1 : ℝ) * h3

end FurtherProofs.TautFoliation.RimField

end
