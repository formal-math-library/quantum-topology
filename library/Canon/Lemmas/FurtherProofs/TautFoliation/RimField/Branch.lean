/-
The orbits into and out of the zeros on the unit circle.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Box
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The orbits over the zeros on the unit circle

In the half plane over a point `w` of the unit circle where `c` vanishes, the space model is the
plane model.  One orbit comes from `w` inside the unit circle and goes to the sink; one goes to `w`
from the bottom of the box, where it starts at the threshold radius.

## Main results

* `RimField.eq_of_inner`, `RimField.tendsto_inner`: the orbit from `w` to the sink;
* `RimField.IsThreshold.tendsto_of_turning_eq_zero`: the orbit from the bottom to `w`.
-/

noncomputable section

open Set Filter Topology Complex
open scoped ContDiff

namespace FurtherProofs.TautFoliation.RimField

variable {ε M r : ℝ} {c : ℂ → ℝ} {γ : ℝ → ℂ × ℝ} {w : ℂ}

/-- The orbit inside the unit circle over a zero of `c`, up to the radius one half. -/
theorem eq_of_inner (hε : 0 < ε) (hc : IsTurning c) (hw : ‖w‖ = 1) (h0 : c w = 0)
    (hγ : ∀ τ, HasDerivAt γ (spaceField ε M c (γ τ)) τ) (h : γ 0 = (2⁻¹ * w, -2⁻¹)) {τ : ℝ}
    (hτ : τ ≤ 0) : γ τ = (((1 - Real.sigmoid τ : ℝ) : ℂ) * w, -Real.sigmoid τ) := by
  refine FlowOrbit.eqOn_of_hasDerivWithinAt ((contDiff_spaceField ε M hc.contDiff).of_le (by simp))
    (a := τ) (b := 0) (c := 0) ⟨hτ, le_rfl⟩ (fun s _ => (hγ s).hasDerivWithinAt)
    (g := fun s => (((1 - Real.sigmoid s : ℝ) : ℂ) * w, -Real.sigmoid s)) (fun s hs => ?_) ?_
    ⟨le_rfl, hτ⟩
  · have h1 := Real.sigmoid_pos s
    have h2 : Real.sigmoid s ≤ 2⁻¹ := Real.sigmoid_zero ▸ Real.sigmoid_le hs.2
    have h3 := Real.hasDerivAt_sigmoid s
    refine ((((h3.const_sub 1).ofReal_comp).mul_const w).prodMk
      h3.neg).hasDerivWithinAt.congr_deriv ?_
    have h4 : level (toPlane (((1 - Real.sigmoid s : ℝ) : ℂ) * w, -Real.sigmoid s)) =
        (1 - Real.sigmoid s) ^ 2 + Real.sigmoid s ^ 2 := by
      simp only [level, toPlane, normSq_eq_norm_sq, norm_mul, Complex.norm_real, hw, mul_one,
        Real.norm_eq_abs, sq_abs, neg_sq]
    have h5 : (1 - Real.sigmoid s) ^ 2 + Real.sigmoid s ^ 2 ≤ 1 + ε := by nlinarith
    rw [spaceField, h4, cut_eq_one hε h5, lift_eq hε h5]
    simp only
    rw [hc.apply_mul_unit hw (by linarith), h0]
    refine Prod.ext ?_ ?_
    · push_cast
      ring
    · simp only
      ring
  · rw [h, Real.sigmoid_zero]
    refine Prod.ext ?_ rfl
    norm_num

/-- The orbit inside the unit circle over a zero of `c` comes from there and goes to the sink. -/
theorem tendsto_inner (hε : 0 < ε) (hM : 0 < M) (hc : IsTurning c) (hw : ‖w‖ = 1) (h0 : c w = 0)
    (hγ : ∀ τ, HasDerivAt γ (spaceField ε M c (γ τ)) τ) (h : γ 0 = (2⁻¹ * w, -2⁻¹)) :
    Tendsto γ atBot (𝓝 (w, 0)) ∧ Tendsto γ atTop (𝓝 (0, -1)) := by
  constructor
  · have h1 : Tendsto (fun τ => (((1 - Real.sigmoid τ : ℝ) : ℂ) * w, -Real.sigmoid τ)) atBot
        (𝓝 (((1 - 0 : ℝ) : ℂ) * w, -0)) :=
      (((Complex.continuous_ofReal.tendsto _).comp
        (Real.tendsto_sigmoid_atBot.const_sub 1)).mul_const w).prodMk_nhds
          Real.tendsto_sigmoid_atBot.neg
    simp only [sub_zero, Complex.ofReal_one, one_mul, neg_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_le_atBot 0] with τ hτ
    exact (eq_of_inner hε hc hw h0 hγ h hτ).symm
  · exact tendsto_axis <| tendsto_sink (fun τ => hasDerivAt_plane (hγ τ)) hε hM
      (fun τ => normSq_nonneg _) (a := 0) (by rw [h]; norm_num [toPlane]) (by
        rw [h]
        norm_num [level, toPlane, normSq_eq_norm_sq, hw])

/-- **The orbit from the bottom over a zero of `c`** at the threshold radius goes to this zero. -/
theorem IsThreshold.tendsto_of_turning_eq_zero (hr : IsThreshold ε M r) (hε : 0 < ε) (hM : 0 < M)
    (hc : IsTurning c) (hw : ‖w‖ = 1) (h0 : c w = 0)
    (hγ : ∀ τ, HasDerivAt γ (spaceField ε M c (γ τ)) τ) (h : γ 0 = (r * w, -2)) :
    Tendsto γ atTop (𝓝 (w, 0)) := by
  have hr0 : 0 < r := one_pos.trans hr.one_lt
  have hn0 : ‖(γ 0).1‖ = r := by simp [h, hw, abs_of_pos hr0]
  obtain ⟨v, hv, -, hlim⟩ := hr.tendsto_rim hc hγ (a := 0) (by rw [h]) hn0
  have hpl : ∀ τ, HasDerivAt (fun σ => toPlane (γ σ)) (planeField ε M (toPlane (γ τ))) τ :=
    fun τ => hasDerivAt_plane (hγ τ)
  have hsad : Tendsto (fun τ => toPlane (γ τ)) atTop (𝓝 (1, 0)) := by
    have h1 := (contDiff_toPlane.continuous.tendsto (v, 0)).comp hlim
    rwa [toPlane, normSq_eq_norm_sq, hv, one_pow] at h1
  have hneg : ∀ τ, 0 ≤ τ → (γ τ).2 < 0 := fun τ hτ =>
    neg_of_tendsto_saddle hpl hε hM (fun τ => normSq_nonneg _) hsad (a := 0)
      (by rw [h]; norm_num [toPlane]) hτ
  have hone : ∀ τ, 0 ≤ τ → 1 ≤ ‖(γ τ).1‖ := fun τ hτ => by
    have h1 : 1 ≤ normSq (γ τ).1 := by
      refine le_of_tendsto ((continuous_fst.tendsto _).comp hsad) ?_
      filter_upwards [eventually_ge_atTop τ] with σ hσ
      have h2 := le_of_hasDerivAt_nonneg (f := fun σ => -(toPlane (γ σ)).1) hσ
        (fun s => (hasDerivAt_fst hpl s).neg) fun s hs => neg_nonneg.2 <|
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg two_pos.le (cut_nonneg _ _)) (hneg s (hτ.trans hs.1.le)).le)
              (normSq_nonneg _)
      exact neg_le_neg_iff.1 h2
    rw [normSq_eq_norm_sq] at h1
    nlinarith [norm_nonneg (γ τ).1]
  have hray : ∀ τ, 0 ≤ τ → (γ τ).1 = ‖(γ τ).1‖ * w := fun τ hτ => by
    have h1 := fst_eq_of_turning_eq_zero hc hγ (a := 0) (b := τ)
      (fun s hs => (by norm_num : (1 : ℝ) / 2 ≤ 1).trans (hone s hs.1)) (σ := 0) ⟨le_rfl, hτ⟩
      (by rw [h]; exact (hc.apply_mul_unit hw (by linarith [hr.one_lt])).trans h0) ⟨hτ, le_rfl⟩
    rw [hn0, h, mul_div_cancel_left₀ _ (by exact_mod_cast hr0.ne')] at h1
    exact h1
  have hnorm : Tendsto (fun τ => ‖(γ τ).1‖) atTop (𝓝 1) := by
    have h1 := ((continuous_fst.norm).tendsto (v, (0 : ℝ))).comp hlim
    rwa [hv] at h1
  refine Tendsto.prodMk_nhds ?_ ((continuous_snd.tendsto _).comp hlim)
  have h1 := ((Complex.continuous_ofReal.tendsto 1).comp hnorm).mul_const w
  rw [Complex.ofReal_one, one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with τ hτ using (hray τ hτ).symm

end FurtherProofs.TautFoliation.RimField

end
