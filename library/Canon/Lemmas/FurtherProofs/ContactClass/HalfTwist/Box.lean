/-
Half twists of two strands of the zero set of a complex function on a three-manifold.
-/
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Manifold3.OrientedSurgery
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Half twists

A *twist box* of a complex function on a three-manifold is a chart in which the function is
`exp (i t) (ζ ^ 2 - 1)`.  Its zeros in the box are the two strands `ζ = 1` and `ζ = -1`.  Replacing
the function by `exp (i t) (ζ ^ 2 - exp (i a t))` near the strands, where `a` grows from `0` to
`2 π m`, gives the two strands `m` half twists.

## Main definitions

* `HalfTwist.IsBookFunction L π s`: the function `s` has regular zeros on the link `L` and the angle
  `π` elsewhere.
* `HalfTwist.IsTwistBox o s Φ ε`: the chart `Φ` is a twist box of the function `s`.
* `HalfTwist.IsTwist m ε χ a`: the cut-off and the angle of `m` half twists.
* `HalfTwist.twist`: the function after the half twists.

## Main results

* `HalfTwist.exists_isTwist`: cut-offs and angles exist.
* `HalfTwist.IsTwistBox.contMDiff_twist`: the new function is smooth.
* `HalfTwist.IsTwistBox.twist_apply`: the new function in the box.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

/-- The box about the segment from `-1` to `1`: times between `-ε` and `ε`, and the disc of radius
four. -/
def box (ε : ℝ) : Set (ℝ × ℂ) := Ioo (-ε) ε ×ˢ Metric.ball 0 4

/-- The box is open. -/
theorem isOpen_box (ε : ℝ) : IsOpen (box ε) := isOpen_Ioo.prod Metric.isOpen_ball

/-- The cut-off `χ` and the angle `a` of `m` half twists in times between `-ε / 2` and `ε / 2`. -/
structure IsTwist (m : ℕ) (ε : ℝ) (χ a : ℝ → ℝ) : Prop where
  /-- The cut-off is smooth. -/
  contDiff_cutoff : ContDiff ℝ ∞ χ
  /-- The angle is smooth. -/
  contDiff_angle : ContDiff ℝ ∞ a
  /-- The cut-off is one near the strands. -/
  cutoff_eq_one : ∀ r ≤ 5, χ r = 1
  /-- The cut-off vanishes far from the strands. -/
  cutoff_eq_zero : ∀ r, 14 ≤ r → χ r = 0
  /-- The cut-off falls. -/
  antitone_cutoff : Antitone χ
  /-- The cut-off falls slowly. -/
  neg_half_lt_deriv : ∀ r, -(1 / 2) < deriv χ r
  /-- The angle grows. -/
  monotone_angle : Monotone a
  /-- At first there is no twist. -/
  angle_eq_zero : ∀ t ≤ -(ε / 2), a t = 0
  /-- At last there are `m` half twists. -/
  angle_eq : ∀ t, ε / 2 ≤ t → a t = m * (2 * Real.pi)

/-- Cut-offs and angles exist, with half of the twists at the time `0`. -/
theorem exists_isTwist_half (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ χ a : ℝ → ℝ, IsTwist m ε χ a ∧ a 0 = m * Real.pi := by
  -- a plateau between `6` and `13`
  let b : ℝ → ℝ := (⟨7 / 2, 9 / 2, by norm_num, by norm_num⟩ : ContDiffBump (19 / 2 : ℝ))
  have hb : ContDiff ℝ ∞ b := ContDiffBump.contDiff _
  have hb0 : ∀ x, 0 ≤ b x := fun x => ContDiffBump.nonneg _
  have hb1 : ∀ x, b x ≤ 1 := fun x => ContDiffBump.le_one _
  have hbz : ∀ x, x ≤ 5 ∨ 14 ≤ x → b x = 0 := fun x hx => by
    refine ContDiffBump.zero_of_le_dist _ ?_
    show 9 / 2 ≤ dist x (19 / 2)
    rw [Real.dist_eq, le_abs]
    rcases hx with hx | hx
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  have hbo : ∀ x ∈ Icc (6 : ℝ) 13, b x = 1 := fun x hx => by
    refine ContDiffBump.one_of_mem_closedBall _ ?_
    show x ∈ Metric.closedBall (19 / 2) (7 / 2)
    rw [Real.closedBall_eq_Icc]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let I : ℝ → ℝ := fun r => ∫ x in (5 : ℝ)..r, b x
  have hi : ∀ u v, IntervalIntegrable b MeasureTheory.volume u v := fun u v =>
    hb.continuous.intervalIntegrable u v
  have hI : ∀ r, HasDerivAt I (b r) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hi _ _)
      (hb.continuous.stronglyMeasurableAtFilter _ _) hb.continuous.continuousAt
  have hIs : ContDiff ℝ ∞ I := contDiff_infty_iff_deriv.2
    ⟨fun r => (hI r).differentiableAt, by rwa [show deriv I = b from funext fun r => (hI r).deriv]⟩
  have hIm : Monotone I := monotone_of_deriv_nonneg (fun r => (hI r).differentiableAt) fun r => by
    rw [(hI r).deriv]
    exact hb0 r
  have hconst : ∀ u v, u ≤ v → (∀ x ∈ Icc u v, b x = 0) → I u = I v := fun u v huv hz => by
    have h1 : (∫ x in u..v, b x) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx =>
        hz x (by rwa [uIcc_of_le huv] at hx)]
      simp
    rw [← add_zero (I u), ← h1]
    exact intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)
  have hI5 : I 5 = 0 := intervalIntegral.integral_same
  have hI7 : 7 ≤ I 14 := by
    have h1 : I 6 + ∫ x in (6 : ℝ)..13, b x = I 13 :=
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun x hx =>
      hbo x (by rwa [uIcc_of_le (by norm_num)] at hx)] at h1
    have h2 := hIm (show (5 : ℝ) ≤ 6 by norm_num)
    have h3 := hIm (show (13 : ℝ) ≤ 14 by norm_num)
    norm_num at h1
    linarith
  have hC : 0 < I 14 := by linarith
  refine ⟨fun r => 1 - I r / I 14,
    fun t => m * (2 * Real.pi) * Real.smoothTransition (t / ε + 1 / 2),
    ⟨contDiff_const.sub (hIs.div_const _), contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.div_const _).add contDiff_const)), fun r hr => ?_, fun r hr => ?_,
      fun r s h => ?_, fun r => ?_, fun t s h => ?_, fun t ht => ?_, fun t ht => ?_⟩, ?_⟩
  · rw [hconst r 5 hr fun x hx => hbz x (Or.inl hx.2), hI5, zero_div, sub_zero]
  · rw [← hconst 14 r hr fun x hx => hbz x (Or.inr hx.1), div_self hC.ne', sub_self]
  · exact sub_le_sub_left (div_le_div_of_nonneg_right (hIm h) hC.le) 1
  · rw [(((hI r).div_const (I 14)).const_sub 1).deriv, neg_lt_neg_iff, div_lt_iff₀ hC]
    linarith [hb1 r]
  · exact mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone
      (add_le_add_left (div_le_div_of_nonneg_right h hε.le) _)) (by positivity)
  · rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
    have := div_le_div_of_nonneg_right ht hε.le
    rw [neg_div, div_div_cancel_left' hε.ne'] at this
    linarith
  · rw [Real.smoothTransition.one_of_one_le, mul_one]
    have := div_le_div_of_nonneg_right ht hε.le
    rw [div_div_cancel_left' hε.ne'] at this
    linarith
  · have h1 := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    have h2 : Real.smoothTransition (1 / 2) = 1 / 2 := by
      rw [Real.smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        div_eq_iff (by positivity)]
      ring
    dsimp only
    rw [zero_div, zero_add, h2]
    ring

/-- Cut-offs and angles exist. -/
theorem exists_isTwist (m : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ χ a : ℝ → ℝ, IsTwist m ε χ a := by
  obtain ⟨χ, a, h, -⟩ := exists_isTwist_half m hε
  exact ⟨χ, a, h⟩

/-- The function `exp (i t) (ζ ^ 2 - 1)` after the half twists. -/
def twistModel (χ a : ℝ → ℝ) (p : ℝ × ℂ) : ℂ :=
  Complex.exp (p.1 * Complex.I) *
    (p.2 ^ 2 - 1 + χ ‖p.2 ^ 2 - 1‖ * (1 - Complex.exp (a p.1 * Complex.I)))

/-- After an odd number of half twists the function is positive on the real axis at the time `0`. -/
theorem IsTwist.exists_twistModel_eq {m : ℕ} {ε : ℝ} {χ a : ℝ → ℝ} (h : IsTwist m ε χ a)
    (hm : Odd m) (ha : a 0 = m * Real.pi) (x : ℝ) :
    ∃ r : ℝ, 0 < r ∧ twistModel χ a (0, (x : ℂ)) = r := by
  obtain ⟨k, rfl⟩ := hm
  have h1 : Complex.exp (a 0 * Complex.I) = -1 := by
    rw [ha, ← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨k, by push_cast; ring⟩
  have h2 : (x : ℂ) ^ 2 - 1 = ((x ^ 2 - 1 : ℝ) : ℂ) := by push_cast; ring
  have h3 : 0 ≤ χ |x ^ 2 - 1| := by
    rw [← h.cutoff_eq_zero (max |x ^ 2 - 1| 14) (le_max_right _ _)]
    exact h.antitone_cutoff (le_max_left _ _)
  refine ⟨x ^ 2 - 1 + χ |x ^ 2 - 1| * 2, ?_, ?_⟩
  · rcases le_or_gt (x ^ 2) 1 with h4 | h4
    · rw [h.cutoff_eq_one _ (abs_le.2 ⟨by nlinarith [sq_nonneg x], by linarith⟩)]
      nlinarith [sq_nonneg x]
    · linarith
  · show Complex.exp ((0 : ℝ) * Complex.I) * ((x : ℂ) ^ 2 - 1 + χ ‖(x : ℂ) ^ 2 - 1‖ *
      (1 - Complex.exp (a 0 * Complex.I))) = _
    rw [h1, h2, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_mul]
    push_cast
    ring

/-- The compact part of the box that contains the half twists. -/
def twistCore (ε : ℝ) : Set (ℝ × ℂ) := Icc (-(ε / 2)) (ε / 2) ×ˢ {ζ | ‖ζ ^ 2 - 1‖ ≤ 14}

/-- The compact part lies in the box. -/
theorem twistCore_subset_box {ε : ℝ} (hε : 0 < ε) : twistCore ε ⊆ box ε := fun p hp => by
  refine ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_ball_zero_iff.2 ?_⟩
  have h1 : ‖p.2 ^ 2 - 1‖ ≤ 14 := hp.2
  have h2 : ‖p.2‖ ^ 2 ≤ ‖p.2 ^ 2 - 1‖ + 1 := by
    have := norm_add_le (p.2 ^ 2 - 1) 1
    rwa [sub_add_cancel, norm_one, norm_pow] at this
  nlinarith [norm_nonneg p.2]

/-- The compact part is compact. -/
theorem isCompact_twistCore (ε : ℝ) : IsCompact (twistCore ε) := by
  refine isCompact_Icc.prod (Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (by fun_prop) continuous_const)
    ((Metric.isBounded_ball (x := (0 : ℂ)) (r := 4)).subset fun ζ hζ => ?_))
  exact (twistCore_subset_box one_pos (show ((0 : ℝ), ζ) ∈ twistCore 1 from
    ⟨by norm_num, hζ⟩)).2

namespace IsTwist

variable {m : ℕ} {ε : ℝ} {χ a : ℝ → ℝ} (h : IsTwist m ε χ a)

include h

/-- Off the compact part there is no change. -/
theorem twistModel_of_notMem {p : ℝ × ℂ} (hp : p ∉ twistCore ε) :
    twistModel χ a p = Complex.exp (p.1 * Complex.I) * (p.2 ^ 2 - 1) := by
  rw [twistModel]
  rcases le_or_gt ‖p.2 ^ 2 - 1‖ 14 with h1 | h1
  · have h2 : Complex.exp (a p.1 * Complex.I) = 1 := by
      rcases le_or_gt p.1 (-(ε / 2)) with h3 | h3
      · simp [h.angle_eq_zero _ h3]
      · rcases le_or_gt (ε / 2) p.1 with h4 | h4
        · rw [h.angle_eq _ h4, Complex.exp_eq_one_iff]
          exact ⟨m, by push_cast; ring⟩
        · exact absurd ⟨⟨h3.le, h4.le⟩, h1⟩ hp
    rw [h2, sub_self, mul_zero, add_zero]
  · rw [h.cutoff_eq_zero _ h1.le, Complex.ofReal_zero, zero_mul, add_zero]

/-- The cut-off is a smooth function of the plane. -/
theorem contDiff_cutoff_norm : ContDiff ℝ ∞ fun z : ℂ => χ ‖z‖ := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with w hw
    exact h.cutoff_eq_one _ (by linarith [mem_ball_zero_iff.1 hw])
  · exact h.contDiff_cutoff.contDiffAt.comp z (contDiffAt_norm ℝ hz)

/-- The function after the half twists is smooth. -/
theorem contDiff_twistModel : ContDiff ℝ ∞ (twistModel χ a) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2 ^ 2 - 1 := (contDiff_snd.pow 2).sub contDiff_const
  exact ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp.mul
    (h1.add ((Complex.ofRealCLM.contDiff.comp (h.contDiff_cutoff_norm.comp h1)).mul
      (contDiff_const.sub (((Complex.ofRealCLM.contDiff.comp
        (h.contDiff_angle.comp contDiff_fst)).mul contDiff_const).cexp))))

end IsTwist

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The function `s` is smooth with regular zeros, which make the link `L`, and elsewhere it has the
angle `π`. -/
structure IsBookFunction {n : ℕ} (L : Knot.Link (𝓡 3) M n) (π s : M → ℂ) : Prop where
  /-- The function is smooth. -/
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s
  /-- Its zeros make the link. -/
  eq_zero_iff : ∀ x, s x = 0 ↔ x ∈ ⋃ i, range (L i)
  /-- The zeros are regular. -/
  surjective : ∀ x, s x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x)
  /-- The function has the given angle. -/
  eq_mul : ∀ x ∉ ⋃ i, range (L i), s x = ‖s x‖ * π x

/-- The map `Φ` is a *twist box* of the function `s`: an oriented chart of the box in which the
function is `exp (i t) (ζ ^ 2 - 1)`. -/
structure IsTwistBox (o : Manifold.Orientation (𝓡 3) M) (s : M → ℂ) (Φ : ℝ × ℂ → M) (ε : ℝ) :
    Prop where
  /-- The box is not empty. -/
  pos : 0 < ε
  /-- The map is a local diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ p ∈ box ε, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Φ p
  /-- The map is injective. -/
  injOn : InjOn Φ (box ε)
  /-- The map preserves the orientation. -/
  preservesAt : ∀ p ∈ box ε, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
    Manifold3.stdOrientationRealComplex).PreservesAt o Φ p
  /-- The function in the box. -/
  apply_eq : ∀ p ∈ box ε, s (Φ p) = Complex.exp (p.1 * Complex.I) * (p.2 ^ 2 - 1)

open Classical in
/-- The function `s` after half twists in the box `Φ`. -/
def twist (χ a : ℝ → ℝ) (s : M → ℂ) (Φ : ℝ × ℂ → M) (ε : ℝ) (x : M) : ℂ :=
  if h : ∃ p ∈ box ε, Φ p = x then twistModel χ a h.choose else s x

namespace IsTwistBox

variable {m : ℕ} {o : Manifold.Orientation (𝓡 3) M} {s : M → ℂ} {Φ : ℝ × ℂ → M} {ε : ℝ}
  {χ a : ℝ → ℝ} (hΦ : IsTwistBox o s Φ ε)

include hΦ

/-- The new function in the box. -/
theorem twist_apply (χ a : ℝ → ℝ) {p : ℝ × ℂ} (hp : p ∈ box ε) :
    twist χ a s Φ ε (Φ p) = twistModel χ a p := by
  have h : ∃ q ∈ box ε, Φ q = Φ p := ⟨p, hp, rfl⟩
  rw [twist, dif_pos h, hΦ.injOn h.choose_spec.1 hp h.choose_spec.2]

/-- Off the compact part of the box the function does not change. -/
theorem twist_of_notMem (h : IsTwist m ε χ a) {x : M} (hx : x ∉ Φ '' twistCore ε) :
    twist χ a s Φ ε x = s x := by
  by_cases hx' : ∃ p ∈ box ε, Φ p = x
  · obtain ⟨p, hp, rfl⟩ := hx'
    rw [hΦ.twist_apply χ a hp, hΦ.apply_eq p hp,
      h.twistModel_of_notMem fun hp' => hx (mem_image_of_mem Φ hp')]
  · rw [twist, dif_neg hx']

/-- The compact part of the box is closed in the manifold. -/
theorem isClosed_image_twistCore [T2Space M] : IsClosed (Φ '' twistCore ε) :=
  ((isCompact_twistCore ε).image_of_continuousOn fun p hp =>
    (hΦ.isLocalDiffeomorphAt p
      (twistCore_subset_box hΦ.pos hp)).contMDiffAt.continuousAt.continuousWithinAt).isClosed

/-- The new function is smooth. -/
theorem contMDiff_twist [T2Space M] (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s) (h : IsTwist m ε χ a) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (twist χ a s Φ ε) := by
  intro x
  by_cases hx : x ∈ Φ '' twistCore ε
  · obtain ⟨p, hp, rfl⟩ := hx
    have hp' := twistCore_subset_box hΦ.pos hp
    have hloc := hΦ.isLocalDiffeomorphAt p hp'
    refine Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) hloc.contMDiffAt
      (hloc.mfderivToContinuousLinearEquiv (by simp)).bijective
      h.contDiff_twistModel.contMDiff.contMDiffAt ?_
    filter_upwards [(isOpen_box ε).mem_nhds hp'] with q hq
    exact hΦ.twist_apply χ a hq
  · refine (hs x).congr_of_eventuallyEq ?_
    filter_upwards [hΦ.isClosed_image_twistCore.isOpen_compl.mem_nhds hx] with y hy
    exact hΦ.twist_of_notMem h hy

end IsTwistBox

end FurtherProofs.ContactClass.HalfTwist
