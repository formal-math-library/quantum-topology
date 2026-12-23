/-
The turn across the band and its windings.
-/
import Canon.Lemmas.Lasagna.Twist.Handle.Band
import Canon.Lemmas.Lasagna.Twist.Handle.Codes

/-!
# The turn across the band

The angle `2πa` times a step of the coordinate along the band has cosine and sine that are smooth
on `ℝ⁴` and `1`, `0` on the handle outside the shell.  As a function on the handle it is the power
`-a` of the horizontal direction up to an exponential.

## Main results

* `Lasagna.StandardHandle.exists_turn`: the two functions.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace Lasagna.StandardHandle

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The step along the band. -/
def step (t : ℝ) : ℝ := 1 - Real.smoothTransition ((t - 13 / 20) / (1 / 10))

theorem step_of_le {t : ℝ} (h : t ≤ 13 / 20) : step t = 1 := by
  rw [step, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)), sub_zero]

theorem step_of_ge {t : ℝ} (h : 3 / 4 ≤ t) : step t = 0 := by
  rw [step, Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).2 (by linarith)),
    sub_self]

theorem cos_sin_int (k : ℤ) :
    Real.cos (2 * Real.pi * k) = 1 ∧ Real.sin (2 * Real.pi * k) = 0 := by
  rw [mul_comm (2 * Real.pi)]
  exact ⟨Real.cos_int_mul_two_pi k,
    by rw [show (k : ℝ) * (2 * Real.pi) = (2 * k : ℤ) * Real.pi by push_cast; ring,
      Real.sin_int_mul_pi]⟩

theorem norm_lower {z : E4} (hz : z ∈ carrier) : 1 / 70 ≤ ‖z‖ := by
  obtain ⟨h0, -, h⟩ := mem_carrier_iff.1 hz
  obtain ⟨hz3, hz2, -⟩ := mem_torusSet_iff.1 h
  obtain ⟨-, hr⟩ := radial_bounds h
  unfold radial at hr
  obtain ⟨l, u⟩ := abs_le.1 hz2
  have ha : |uninvert z 0| ≤ 12 / 5 := abs_le_of_sq_le_sq
    (by nlinarith [sq_nonneg (uninvert z 1)]) (by norm_num)
  have hn : ‖uninvert z - spot‖ ≤ 7 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, spot_apply.1, spot_apply.2.1,
      spot_apply.2.2.1, spot_apply.2.2.2, hz3]
    nlinarith [abs_le.1 ha, sq_nonneg (uninvert z 0 + 12 / 5)]
  rw [norm_uninvert_sub, inv_le_iff_one_le_mul₀ (by positivity)] at hn
  linarith

/-- The step on the torus is flat where `y₀ ≥ -1`. -/
theorem alongTorus_abs_ge {y : E4} (hy : y ∈ torusSet) (h0 : -1 ≤ y 0) (h1 : y 0 ≤ 0) :
    3 / 4 ≤ |alongTorus y| := by
  obtain ⟨hl, hu⟩ := radial_bounds hy
  unfold radial at hl hu
  have hr : 0 < radial y := by unfold radial; linarith
  have hy1 : 7 / 5 ≤ y 1 ^ 2 := by nlinarith
  rw [alongTorus, abs_div, abs_neg, abs_of_pos (Real.sqrt_pos.2 hr),
    le_div_iff₀ (Real.sqrt_pos.2 hr), ← sq_le_sq₀ (by positivity) (abs_nonneg _), mul_pow,
    Real.sq_sqrt hr.le, sq_abs]
  unfold radial
  nlinarith

/-- **The turn.** -/
theorem exists_turn (a : ℤ) : ∃ c s : E4 → ℝ, ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ s ∧
    (∀ z ∈ carrier, c z ^ 2 + s z ^ 2 = 1) ∧
    (∀ z ∈ carrier, uninvert z 0 < 0 → 4 / 5 ≤ |alongTorus (uninvert z)| → c z = 1 ∧ s z = 0) ∧
    (∀ z ∈ carrier, uninvert z 0 < 0 → alongTorus (uninvert z) ≤ 13 / 20 → c z = 1 ∧ s z = 0) ∧
    (∀ z ∈ carrier, 0 ≤ uninvert z 0 → c z = 1 ∧ s z = 0) ∧
    IsLogEquiv carrier (fun z => (⟨c z, s z⟩ : ℂ)) (fun z => horizDir (uninvert z) ^ (-a)) := by
  let den : E4 → ℝ := fun y => radial y + (1 - Real.smoothTransition (radial y - 1))
  have hden : ∀ y, 0 < den y := fun y => by
    have h1 := Real.smoothTransition.le_one (radial y - 1)
    have h0 := radial_nonneg y
    rcases le_or_gt (radial y) 1 with h | h
    · simp only [den]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
      linarith
    · simp only [den]
      linarith
  let ν : E4 → ℝ := fun y => -(4 * y 1) / √(den y)
  let θ : E4 → ℝ := fun y => 2 * Real.pi * a * step (ν y)
  let μ : E4 → ℝ := fun y => 1 - Real.smoothTransition (2 * y 0 + 2)
  let χ : E4 → ℝ := fun z => Real.smoothTransition ((‖z‖ ^ 2 - 1 / 40000) * 10000)
  let c : E4 → ℝ := fun z => 1 + χ z * ((Real.cos (θ (uninvert z)) - 1) * μ (uninvert z))
  let s : E4 → ℝ := fun z => χ z * (Real.sin (θ (uninvert z)) * μ (uninvert z))
  have hθ : ContDiff ℝ ∞ θ := by
    have hν : ContDiff ℝ ∞ ν := (contDiff_const.mul (contDiff_coord 1)).neg.div
      ((contDiff_radial.add (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        (contDiff_radial.sub contDiff_const)))).sqrt fun y => (hden y).ne')
        fun y => (Real.sqrt_pos.2 (hden y)).ne'
    exact contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((hν.sub contDiff_const).div_const _)))
  have hμ : ContDiff ℝ ∞ μ := contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_coord 0)).add contDiff_const))
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    (((contDiff_norm_sq ℝ).sub contDiff_const).mul contDiff_const)
  have hcut : ∀ g : E4 → ℝ, ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun z => χ z * g (uninvert z) := fun g hg => by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    rcases eq_or_ne z 0 with rfl | hz
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : E4) (show (0 : ℝ) < 1 / 200 by norm_num)] with w hw
      rw [mem_ball_zero_iff] at hw
      simp only [χ]
      rw [Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg w]), zero_mul]
    · exact hχ.contDiffAt.mul (hg.contDiffAt.comp z (contDiffAt_uninvert hz))
  have hc : ContDiff ℝ ∞ c := contDiff_const.add
    (hcut (fun y => (Real.cos (θ y) - 1) * μ y)
      (((Real.contDiff_cos.comp hθ).sub contDiff_const).mul hμ))
  have hs : ContDiff ℝ ∞ s :=
    hcut (fun y => Real.sin (θ y) * μ y) ((Real.contDiff_sin.comp hθ).mul hμ)
  -- on the handle
  have hν : ∀ {y}, y ∈ torusSet → ν y = alongTorus y := fun {y} hy => by
    have hr := (radial_bounds hy).1
    simp only [ν, den, alongTorus]
    rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self, add_zero]
  have hχ1 : ∀ z ∈ carrier, χ z = 1 := fun z hz => by
    refine Real.smoothTransition.one_of_one_le ?_
    nlinarith [norm_lower hz, norm_nonneg z]
  have hint : ∀ {y}, y ∈ torusSet → alongTorus y ≤ 13 / 20 ∨ 3 / 4 ≤ alongTorus y →
      Real.cos (θ y) = 1 ∧ Real.sin (θ y) = 0 := fun {y} hy h => by
    rcases h with h | h
    · simpa [θ, hν hy, step_of_le h] using cos_sin_int a
    · simp [θ, hν hy, step_of_ge h]
  have hval : ∀ z ∈ carrier, (uninvert z 0 ≤ 0 → c z = Real.cos (θ (uninvert z)) ∧
      s z = Real.sin (θ (uninvert z))) ∧ (0 ≤ uninvert z 0 → c z = 1 ∧ s z = 0) := by
    intro z hz
    obtain ⟨-, -, hy⟩ := mem_carrier_iff.1 hz
    set y := uninvert z
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · rcases le_or_gt (y 0) (-1) with h | h
      · have : μ y = 1 := by
          simp only [μ]
          rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
        simp [c, s, y, hχ1 z hz] at this ⊢
        simp [this]
      · have hal := alongTorus_abs_ge hy h.le h0
        obtain ⟨h1, h2⟩ := hint hy (by
          rcases abs_choice (alongTorus y) with e | e <;> rw [e] at hal
          · exact Or.inr hal
          · exact Or.inl (by linarith))
        simp only [c, s, y] at h1 h2 ⊢
        simp [h1, h2]
    · have : μ y = 0 := by
        simp only [μ]
        rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]
      simp only [c, s, y] at this ⊢
      simp [this]
  refine ⟨c, s, hc, hs, fun z hz => ?_, fun z hz h0 ha => ?_, fun z hz h0 ha => ?_,
    fun z hz h0 => (hval z hz).2 h0, ?_⟩
  · rcases le_total (uninvert z 0) 0 with h | h
    · rw [((hval z hz).1 h).1, ((hval z hz).1 h).2, Real.cos_sq_add_sin_sq]
    · rw [((hval z hz).2 h).1, ((hval z hz).2 h).2]
      norm_num
  · rw [((hval z hz).1 h0.le).1, ((hval z hz).1 h0.le).2]
    refine hint (mem_carrier_iff.1 hz).2.2 ?_
    rcases abs_choice (alongTorus (uninvert z)) with e | e <;> rw [e] at ha
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rw [((hval z hz).1 h0.le).1, ((hval z hz).1 h0.le).2]
    exact hint (mem_carrier_iff.1 hz).2.2 (Or.inl ha)
  -- the windings
  let Φ : E4 → ℝ := fun y => if y 0 ≤ 0 then a * (2 * Real.pi * step (ν y) + ((-horiz y).arg +
    Real.pi)) else a * ((horiz y).arg + 2 * Real.pi)
  have hΦ : ContinuousOn Φ torusSet := by
    refine ContinuousOn.if ?_ ?_ ?_
    · rintro y ⟨hy, hf⟩
      have h0 : y 0 = 0 := frontier_le_subset_eq (contDiff_coord 0).continuous continuous_const hf
      have hal := alongTorus_abs_ge hy (by linarith) h0.le
      have hne := horiz_ne_zero hy
      have hre : (horiz y).re = 0 := h0
      have him : (horiz y).im ≠ 0 := fun e => hne (Complex.ext hre e)
      have hsgn : (y 1 < 0 → 0 ≤ alongTorus y) ∧ (0 < y 1 → alongTorus y ≤ 0) :=
        ⟨fun h => div_nonneg (by linarith) (Real.sqrt_nonneg _),
          fun h => div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)⟩
      rcases lt_or_gt_of_ne him with h | h
      · have e : (-horiz y).arg = (horiz y).arg + Real.pi :=
          Complex.arg_neg_eq_arg_add_pi_of_im_neg h
        rw [abs_of_nonneg (hsgn.1 h)] at hal
        rw [hν hy, step_of_ge hal, e]
        ring
      · have e : (-horiz y).arg = (horiz y).arg - Real.pi :=
          Complex.arg_neg_eq_arg_sub_pi_of_im_pos h
        rw [abs_of_nonpos (hsgn.2 h)] at hal
        rw [hν hy, step_of_le (by linarith), e]
        ring
    · have hcl : closure {y : E4 | y 0 ≤ 0} = {y : E4 | y 0 ≤ 0} :=
        (isClosed_le (contDiff_coord 0).continuous continuous_const).closure_eq
      rw [hcl]
      rintro y ⟨hy, h0⟩
      have hsl : -horiz y ∈ Complex.slitPlane := by
        rcases (show y 0 ≤ 0 from h0).lt_or_eq with h | h
        · exact Complex.mem_slitPlane_iff.2 (.inl (by simpa [horiz] using h))
        · refine Complex.mem_slitPlane_iff.2 (.inr fun e => horiz_ne_zero hy ?_)
          exact Complex.ext h (by simpa using e)
      refine ContinuousAt.continuousWithinAt ?_
      have hst : Continuous fun y => step (ν y) := by
        have : ContDiff ℝ ∞ ν := (contDiff_const.mul (contDiff_coord 1)).neg.div
          ((contDiff_radial.add (contDiff_const.sub (Real.smoothTransition.contDiff.comp
            (contDiff_radial.sub contDiff_const)))).sqrt fun y => (hden y).ne')
            fun y => (Real.sqrt_pos.2 (hden y)).ne'
        exact continuous_const.sub
          (Real.smoothTransition.continuous.comp ((this.continuous.sub continuous_const).div_const _))
      exact continuousAt_const.mul ((continuousAt_const.mul hst.continuousAt).add
        ((ContinuousAt.comp (g := Complex.arg) (f := fun y => -horiz y)
          (Complex.continuousAt_arg hsl) continuous_horiz.neg.continuousAt).add continuousAt_const))
    · rintro y ⟨hy, h0⟩
      have h0' : 0 ≤ y 0 := by
        have := closure_mono (show {y : E4 | ¬ y 0 ≤ 0} ⊆ {y : E4 | 0 ≤ y 0} from
          fun w hw => le_of_lt (not_le.1 hw)) h0
        rwa [(isClosed_le continuous_const (contDiff_coord 0).continuous).closure_eq] at this
      have hsl : horiz y ∈ Complex.slitPlane := by
        rcases h0'.lt_or_eq with h | h
        · exact Complex.mem_slitPlane_iff.2 (.inl h)
        · exact Complex.mem_slitPlane_iff.2 (.inr fun e =>
            horiz_ne_zero hy (Complex.ext h.symm e))
      exact (continuousAt_const.mul ((ContinuousAt.comp (g := Complex.arg) (f := horiz)
        (Complex.continuousAt_arg hsl) continuous_horiz.continuousAt).add
          continuousAt_const)).continuousWithinAt
  refine ⟨fun z => (Φ (uninvert z) : ℂ) * Complex.I, ?_, fun z hz => ?_⟩
  · exact (Complex.continuous_ofReal.comp_continuousOn (hΦ.comp
      (fun z hz => (contDiffAt_uninvert (mem_carrier_iff.1 hz).1).continuousAt.continuousWithinAt)
      fun z hz => (mem_carrier_iff.1 hz).2.2)).mul continuousOn_const
  obtain ⟨-, -, hy⟩ := mem_carrier_iff.1 hz
  set y := uninvert z
  have hne := horiz_ne_zero hy
  have hdir : horizDir y = Complex.exp ((horiz y).arg * Complex.I) := dir_eq_exp hne
  show (⟨c z, s z⟩ : ℂ) = horizDir y ^ (-a) * Complex.exp ((Φ y : ℂ) * Complex.I)
  rcases le_or_gt (y 0) 0 with h0 | h0
  · obtain ⟨e1, e2⟩ := (hval z hz).1 h0
    have hneg : horizDir y = Complex.exp (((-horiz y).arg + Real.pi : ℝ) * Complex.I) := by
      have e := dir_eq_exp (neg_ne_zero.2 hne)
      rw [norm_neg, neg_div] at e
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, ← e, horizDir]
      ring
    rw [hneg, ← Complex.exp_int_mul, ← Complex.exp_add]
    simp only [Φ, if_pos h0]
    push_cast
    rw [show ((-a : ℂ)) * ((((-horiz y).arg : ℂ) + Real.pi) * Complex.I) +
      a * (2 * Real.pi * step (ν y) + (((-horiz y).arg : ℂ) + Real.pi)) * Complex.I =
      ((θ y : ℝ) : ℂ) * Complex.I by simp only [θ]; push_cast; ring]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;> simp [e1, e2, y, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  · obtain ⟨e1, e2⟩ := (hval z hz).2 h0.le
    rw [hdir, ← Complex.exp_int_mul, ← Complex.exp_add]
    simp only [Φ, if_neg (not_le.2 h0)]
    push_cast
    rw [show ((-a : ℂ)) * (((horiz y).arg : ℂ) * Complex.I) +
      a * (((horiz y).arg : ℂ) + 2 * Real.pi) * Complex.I = a * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I]
    apply Complex.ext <;> simp [e1, e2]

end Lasagna.StandardHandle

end
