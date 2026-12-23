/-
A sheet made constant opposite to the value one.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FreeTurn
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.TurningMove
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Flat sheets

Away from the sutures a sheet map is changed such that it is constant near its value minus one.  The
sheet does not change.  A move that keeps the height and fixes the points near the sutures carries
sheets to sheets.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_flat_sheet`
* `FurtherTheorems.ZeroSurgery.IsMoveIn.isSheet_comp`
-/

noncomputable section

open Set Metric Filter Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {P : Piece N}
  {φ ψ : N → ℂ}

/-- A move that keeps the height and fixes the points near the sutures carries sheets to sheets. -/
theorem IsMoveIn.isSheet_comp {Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} (hΦ : IsMoveIn P.height {x | P.sign x ≠ 0} Φ)
    (hφ : P.IsSheet φ) : P.IsSheet (φ ∘ Φ) := by
  have hh : (P.comap Φ).height = P.height := funext hΦ.apply_eq
  have hc := hφ.comap Φ
  have hnear (x : N) (hx : P.sign x = 0) : φ ∘ Φ =ᶠ[𝓝 x] φ := by
    obtain ⟨L, hL, hLO, hLΦ⟩ := hΦ.exists_support
    filter_upwards [hL.isOpen_compl.mem_nhds fun h => hLO h hx] with y hy
    rw [comp_apply, hLΦ y hy]
  refine ⟨hc.contMDiff, fun x hx => hc.norm_eq_one x (hh ▸ hx), fun x hx => hc.regular x (hh ▸ hx),
    fun x hx h => hh ▸ hc.transverse x (hh ▸ hx) h, fun x hx hs h => ?_, fun x hx => ?_⟩
  · have him : (fun y => ((φ ∘ Φ) y).im) =ᶠ[𝓝 x] fun y => (φ y).im :=
      (hnear x hs).fun_comp Complex.im
    rw [((EventuallyEq.refl _ P.height).prodMk
      ((EventuallyEq.refl _ P.sign).prodMk him)).mfderiv_eq]
    exact hφ.transverse_sutures x hx hs ((hnear x hs).self_of_nhds ▸ h)
  · rw [(hnear x (P.filled_subset hx).2).self_of_nhds]
    exact hφ.ne_one_of_filled x hx

/-- **A flat sheet.**  Off a band about the sutures a sheet map is changed, with the same values
one, such that it is minus one where it was near it. -/
theorem exists_flat_sheet (hφ : P.IsSheet φ) {r : ℝ} (hr : 0 < r) :
    ∃ (ψ : N → ℂ) (β : N → ℝ), P.IsSheet ψ ∧ Continuous β ∧
      (∀ x ∈ P.side, ψ x = φ x * (Circle.exp (β x) : ℂ)) ∧ (∀ x ∈ P.side, ψ x = 1 ↔ φ x = 1) ∧
      (∀ x, |P.sign x| ≤ r → ψ x = φ x) ∧
      ∀ x, ‖φ x + 1‖ ≤ 1 / 4 → 2 * r ≤ |P.sign x| → ψ x = -1 := by
  let ρ : ContDiffBump (-1 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  set l : ℂ → ℂ := fun w => (ρ w : ℂ) * Complex.log (-w)
  have hl0 (w : ℂ) (hw : 1 / 2 ≤ ‖w + 1‖) : l w = 0 := by
    simp only [l]
    rw [show ρ w = 0 from ρ.zero_of_le_dist (by rwa [dist_eq_norm, sub_neg_eq_add]),
      Complex.ofReal_zero, zero_mul]
  have hl : ContDiff ℝ ∞ l := contDiff_iff_contDiffAt.2 fun w => by
    rcases lt_or_ge ‖w + 1‖ 1 with hw | hw
    · have hs := Complex.mem_slitPlane_of_norm_lt_one (z := -w - 1) (by
        rwa [← norm_neg, neg_sub, sub_neg_eq_add, add_comm])
      rw [add_sub_cancel] at hs
      exact (Complex.ofRealCLM.contDiff.comp ρ.contDiff).contDiffAt.mul
        (((Complex.contDiffAt_log hs).restrict_scalars ℝ).comp w contDiff_neg.contDiffAt)
    · refine ContDiffAt.congr_of_eventuallyEq (f := fun _ => 0) contDiffAt_const ?_
      filter_upwards [(continuous_id.add_const (1 : ℂ)).norm.continuousAt.eventually
        (lt_mem_nhds (show 1 / 2 < ‖id w + 1‖ from lt_of_lt_of_le (by norm_num) hw))]
        with v hv using hl0 v hv.le
  have hlim (w : ℂ) (hw : ‖w‖ = 1) : l w = (l w).im * Complex.I := by
    refine Complex.ext ?_ (by simp)
    simp [l, Complex.log_re, hw]
  set η : ℝ → ℝ := fun s => Real.smoothTransition ((s / r) ^ 2 - 1)
  have hη : ContDiff ℝ ∞ η := Real.smoothTransition.contDiff.comp
    (((contDiff_id.div_const r).pow 2).sub contDiff_const)
  set β : N → ℝ := fun x => -(η (P.sign x) * (l (φ x)).im)
  set ψ : N → ℂ := fun x => φ x * Complex.exp (-(η (P.sign x) * l (φ x)))
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ := by
    have h1 : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1 * Complex.exp (-(η p.2 * l p.1)) :=
      contDiff_fst.mul ((((Complex.ofRealCLM.contDiff.comp (hη.comp contDiff_snd)).mul
        (hl.comp contDiff_fst)).neg).cexp)
    exact h1.contMDiff.comp (hφ.contMDiff.prodMk_space P.contMDiff_sign)
  have hβ (x : N) (hx : x ∈ P.side) : ψ x = φ x * (Circle.exp (β x) : ℂ) := by
    simp only [ψ, β, Circle.coe_exp]
    conv_lhs => rw [hlim _ (hφ.norm_eq_one x hx)]
    congr 2
    push_cast
    ring
  have hnear (x : N) (h : φ x = 1) : ψ =ᶠ[𝓝 x] φ := by
    filter_upwards [(hφ.contMDiff.continuous.add_const (1 : ℂ)).norm.continuousAt.eventually
      (lt_mem_nhds (show 1 / 2 < ‖φ x + 1‖ by rw [h]; norm_num))] with y hy
    simp only [ψ]
    rw [hl0 _ hy.le, mul_zero, neg_zero, Complex.exp_zero, mul_one]
  have hone (x : N) (hx : x ∈ P.side) (h : ψ x = 1) : φ x = 1 := by
    set a := (-φ x).arg
    have ha : φ x = -(Circle.exp a : ℂ) := by
      have := Complex.norm_mul_exp_arg_mul_I (-φ x)
      rw [norm_neg, hφ.norm_eq_one x hx, Complex.ofReal_one, one_mul] at this
      rw [Circle.coe_exp, this, neg_neg]
    obtain ⟨t, ht, hβt⟩ : ∃ t ∈ Icc (0 : ℝ) 1, β x = -(t * a) := by
      refine ⟨η (P.sign x) * ρ (φ x), ⟨mul_nonneg (Real.smoothTransition.nonneg _) ρ.nonneg,
        mul_le_one₀ (Real.smoothTransition.le_one _) ρ.nonneg ρ.le_one⟩, ?_⟩
      simp only [β, l]
      rw [Complex.im_ofReal_mul, Complex.log_im, mul_assoc]
    have h2 := hβ x hx
    rw [h, ha, neg_mul, ← Circle.coe_mul, ← Circle.exp_add, hβt] at h2
    have hpi := Real.pi_pos
    have ha1 : -π < a := Complex.neg_pi_lt_arg (-φ x)
    have ha2 : a ≤ π := Complex.arg_le_pi (-φ x)
    have h3 := Circle.arg_exp (x := a + -(t * a)) (by nlinarith [ht.1, ht.2])
      (by nlinarith [ht.1, ht.2])
    rw [show (Circle.exp (a + -(t * a)) : ℂ) = -1 by rw [h2, neg_neg], Complex.arg_neg_one] at h3
    have h4 : a = π := le_antisymm ha2 (by nlinarith [ht.1, ht.2])
    rw [ha, h4, Circle.coe_exp, Complex.exp_pi_mul_I, neg_neg]
  refine ⟨ψ, β, isSheet_of_eventuallyEq hψ (fun x hx => ?_)
    fun x hx => ⟨φ, hφ, hnear x (hone x hx.1 hx.2)⟩, (hη.continuous.comp P.continuous_sign).mul
      (Complex.continuous_im.comp (hl.continuous.comp hφ.contMDiff.continuous)) |>.neg, hβ,
    fun x hx => ⟨hone x hx, fun h => (hnear x h).self_of_nhds.trans h⟩, fun x hx => ?_,
    fun x hx hs => ?_⟩
  · rw [hβ x hx, norm_mul, Circle.norm_coe, mul_one, hφ.norm_eq_one x hx]
  · have : η (P.sign x) = 0 := Real.smoothTransition.zero_of_nonpos (by
      rw [sub_nonpos, sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hr, div_le_one hr]
      exact hx)
    simp only [ψ, this, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
  · have h1 : η (P.sign x) = 1 := Real.smoothTransition.one_of_one_le (by
      have : 2 ≤ |P.sign x / r| := by rwa [abs_div, abs_of_pos hr, le_div_iff₀ hr]
      nlinarith [sq_abs (P.sign x / r)])
    have h2 : ρ (φ x) = 1 := ρ.one_of_mem_closedBall (by
      rwa [mem_closedBall, dist_eq_norm, sub_neg_eq_add])
    have h0 : φ x ≠ 0 := fun h => by norm_num [h] at hx
    simp only [ψ, l, h1, h2, Complex.ofReal_one, one_mul]
    rw [Complex.exp_neg, Complex.exp_log (neg_ne_zero.2 h0), inv_neg, mul_neg, mul_inv_cancel₀ h0]

end FurtherTheorems.ZeroSurgery
