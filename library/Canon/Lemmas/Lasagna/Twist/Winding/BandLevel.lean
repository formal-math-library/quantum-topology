/-
The saddle between the two plane pictures of a change of winding.
-/
import Canon.Lemmas.Lasagna.Twist.Winding.PlanePicture
import Mathlib.Topology.Connected.Basic

/-!
# The band of a change of winding

The function `cubic x - (8 + 17 s) k y` of the time `s` and the point `x + i y` is the planar
band between the line with the oval and the line that passes on the right.

## Main results

* `Lasagna.Winding.fderiv_bandLevel_ne_zero`: it is regular as a function of time and point.
* `Lasagna.Winding.bandLevel_eq_of_critical`: its levels have one critical point, the saddle
  `saddlePoint` at the time `saddleTime`, with the second derivatives of opposite signs.
* `Lasagna.Winding.isConnected_bandLevel_one`: after the band there is one line.
* `Lasagna.Winding.bandLevel_ne_zero`: the band avoids the points of the middle line at the axis.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Lasagna.Winding

/-- The planar band from the level `8` at time `0` to the level `25` at time `1`. -/
def bandLevel (s : ℝ) (w : ℂ) : ℝ := cubic w.re - (8 + 17 * s) * heightBump w.im

/-- The first coordinate of the saddle: where the cubic has its greater critical value. -/
def saddlePoint : ℝ := (-2 - Real.sqrt 22) / 3

/-- The time at which the band passes the saddle. -/
def saddleTime : ℝ := (cubic saddlePoint - 8) / 17

/-- The band is smooth in time and point. -/
theorem contDiff_bandLevel : ContDiff ℝ ∞ fun p : ℝ × ℂ => bandLevel p.1 p.2 :=
  (contDiff_cubic.comp (Complex.reCLM.contDiff.comp contDiff_snd)).sub
    ((contDiff_const.add (contDiff_const.mul contDiff_fst)).mul
      (contDiff_heightBump.comp (Complex.imCLM.contDiff.comp contDiff_snd)))

/-- The derivative of a stage of the band. -/
theorem fderiv_bandLevel (s : ℝ) (w u : ℂ) :
    fderiv ℝ (bandLevel s) w u =
      u.re * (3 * w.re ^ 2 + 4 * w.re - 6) - u.im * ((8 + 17 * s) * deriv heightBump w.im) := by
  have hk : DifferentiableAt ℝ heightBump w.im := contDiff_heightBump.differentiable (by simp) _
  rw [show bandLevel s = fun z : ℂ => cubic z.re - (8 + 17 * s) * heightBump z.im from rfl,
    fderiv_separated (a := cubic) (b := fun y => (8 + 17 * s) * heightBump y)
      (contDiff_cubic.differentiable (by simp) _) (hk.const_mul _), deriv_cubic,
    deriv_const_mul _ hk]

/-- The only root of the cubic is `-4`. -/
theorem cubic_eq_zero_iff {x : ℝ} : cubic x = 0 ↔ x = -4 := by
  rw [cubic, mul_eq_zero]
  exact ⟨fun h => h.elim (fun h => by linarith) fun h => by nlinarith [sq_nonneg (x - 1)],
    fun h => Or.inl (by linarith)⟩

/-- The zeros of the band during the unit time lie in a box, or they never move. -/
theorem mem_box_or_forall_of_bandLevel {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {w : ℂ}
    (h : bandLevel s w = 0) :
    w ∈ Icc (-4 : ℝ) 3 ×ℂ Icc (-1 : ℝ) 1 ∨ ∀ s', bandLevel s' w = 0 := by
  rcases le_or_gt |w.im| 1 with hy | hy
  · refine Or.inl ⟨?_, abs_le.1 hy⟩
    obtain ⟨k0, k1⟩ := heightBump_mem w.im
    have hc : cubic w.re ∈ Icc (0 : ℝ) 25 := by
      simp only [bandLevel, sub_eq_zero] at h
      rw [h]
      exact ⟨mul_nonneg (by linarith [hs.1]) k0,
        (mul_le_of_le_one_right (by linarith [hs.1]) k1).trans (by linarith [hs.2])⟩
    obtain ⟨h0, h25⟩ := hc
    simp only [cubic] at h0 h25
    constructor
    · by_contra hx
      nlinarith [sq_nonneg (w.re - 1)]
    · by_contra hx
      nlinarith [mul_pos (sub_pos.2 (not_le.1 hx)) (show 0 < w.re + 4 by linarith)]
  · refine Or.inr fun s' => ?_
    simp only [bandLevel, heightBump_eq_zero hy.le, mul_zero, sub_zero] at h ⊢
    exact h

/-- The band is regular as a function of time and point at its zeros in the unit time. -/
theorem fderiv_bandLevel_ne_zero {s : ℝ} {w : ℂ} (h : bandLevel s w = 0) :
    fderiv ℝ (fun p : ℝ × ℂ => bandLevel p.1 p.2) (s, w) ≠ 0 := by
  intro h0
  have hd := (contDiff_bandLevel.differentiable (by simp) (s, w)).hasFDerivAt
  rw [h0] at hd
  have hk : heightBump w.im = 0 := by
    have ha : HasDerivAt (fun t => bandLevel t w) (-(17 * 1 * heightBump w.im)) s :=
      (((hasDerivAt_id s).const_mul 17).const_add 8 |>.mul_const (heightBump w.im)).const_sub
        (cubic w.re)
    have h1 := HasDerivAt.unique
      (HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, w)) s hd
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s w))) ha
    simp only [zero_apply, mul_one] at h1
    linarith
  have hx : w.re = -4 := by
    simp only [bandLevel, hk, mul_zero, sub_zero] at h
    exact cubic_eq_zero_iff.1 h
  have h2 := DFunLike.congr_fun
    (hd.comp w (hasFDerivAt_prodMk_right (𝕜 := ℝ) s w)).fderiv (1 : ℂ)
  rw [show ((fun p : ℝ × ℂ => bandLevel p.1 p.2) ∘ fun z => (s, z)) = bandLevel s from rfl,
    fderiv_bandLevel, hx] at h2
  norm_num at h2

/-- The saddle point lies between `-3` and `-2`. -/
theorem saddlePoint_mem : saddlePoint ∈ Ioo (-3 : ℝ) (-2) := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 22 by norm_num)
  have h0 := Real.sqrt_nonneg (22 : ℝ)
  constructor <;> simp only [saddlePoint] <;> nlinarith

/-- The saddle point is a critical point of the cubic. -/
theorem deriv_cubic_saddlePoint : deriv cubic saddlePoint = 0 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 22 by norm_num)
  rw [deriv_cubic, saddlePoint]
  linear_combination (1 / 3 : ℝ) * h

/-- The saddle is passed inside the unit time. -/
theorem saddleTime_mem : saddleTime ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := saddlePoint_mem
  simp only [saddleTime, mem_Ioo, lt_div_iff₀ (show (0 : ℝ) < 17 by norm_num),
    div_lt_iff₀ (show (0 : ℝ) < 17 by norm_num), cubic]
  constructor <;> nlinarith [sq_nonneg (saddlePoint + 5 / 2)]

/-- The saddle is a zero of the band. -/
theorem bandLevel_saddle : bandLevel saddleTime saddlePoint = 0 := by
  simp only [bandLevel, saddleTime, Complex.ofReal_re, Complex.ofReal_im, heightBump_zero]
  ring

/-- **The only critical point of the levels of the band is the saddle.** -/
theorem bandLevel_eq_of_critical {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {w : ℂ}
    (h : bandLevel s w = 0) (hd : fderiv ℝ (bandLevel s) w = 0) :
    s = saddleTime ∧ w = saddlePoint := by
  have hr := DFunLike.congr_fun hd (1 : ℂ)
  have hi := DFunLike.congr_fun hd Complex.I
  simp only [fderiv_bandLevel, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    zero_apply, one_mul, zero_mul, sub_zero, zero_sub, neg_eq_zero] at hr hi
  have hk' : deriv heightBump w.im = 0 := (mul_eq_zero.1 hi).resolve_left (by linarith [hs.1])
  have hy : w.im = 0 := by
    by_contra hy
    rcases le_or_gt 1 |w.im| with hy1 | hy1
    · simp only [bandLevel, heightBump_eq_zero hy1, mul_zero, sub_zero] at h
      rw [cubic_eq_zero_iff.1 h] at hr
      norm_num at hr
    · exact (mul_deriv_heightBump_neg hy hy1).ne (by rw [hk', mul_zero])
  simp only [bandLevel, hy, heightBump_zero, mul_one, sub_eq_zero] at h
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 22 by norm_num)
  have hx : w.re = saddlePoint := by
    have : (3 * w.re + 2 + Real.sqrt 22) * (3 * w.re + 2 - Real.sqrt 22) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with e | e
    · simp only [saddlePoint]; linarith
    · exfalso
      have h0 := Real.sqrt_nonneg (22 : ℝ)
      have e1 : w.re ∈ Icc (0 : ℝ) 1 := by constructor <;> nlinarith
      simp only [cubic] at h
      nlinarith [e1.1, e1.2, hs.1, mul_nonneg e1.1 (sub_nonneg.2 e1.2),
        mul_nonneg (mul_nonneg e1.1 e1.1) (sub_nonneg.2 e1.2)]
  refine ⟨?_, Complex.ext (by simpa using hx) (by simpa using hy)⟩
  rw [saddleTime, ← hx, h]
  ring

/-- Near the middle line the band is a polynomial. -/
theorem bandLevel_eventuallyEq (s : ℝ) (x : ℝ) :
    bandLevel s =ᶠ[𝓝 (x : ℂ)] fun w => cubic w.re - (8 + 17 * s) * (1 - w.im ^ 2) := by
  filter_upwards [(isOpen_Ioo.preimage Complex.continuous_im).mem_nhds
    (show (x : ℂ) ∈ Complex.im ⁻¹' Ioo (-1 / 2) (1 / 2) by norm_num)] with w hw
  rw [bandLevel, heightBump_eq (by nlinarith [hw.1, hw.2])]

/-- **The saddle is not degenerate**: the second derivatives of the band along the two axes at
it have opposite signs, and the mixed one is zero as the variables are separated. -/
theorem second_derivs_saddle :
    deriv (deriv cubic) saddlePoint < 0 ∧
      deriv (deriv fun y => -((8 + 17 * saddleTime) * heightBump y)) 0 =
        2 * (8 + 17 * saddleTime) := by
  constructor
  · rw [show deriv cubic = fun x => 3 * x ^ 2 + 4 * x - 6 from funext deriv_cubic]
    have h : HasDerivAt (fun x : ℝ => 3 * x ^ 2 + 4 * x - 6) (6 * saddlePoint + 4) saddlePoint := by
      refine ((((hasDerivAt_id saddlePoint).pow 2).const_mul 3).add
        ((hasDerivAt_id saddlePoint).const_mul 4)).sub_const 6 |>.congr_deriv ?_
      simp
      ring
    rw [h.deriv]
    linarith [saddlePoint_mem.2]
  · set c := 8 + 17 * saddleTime
    have he : deriv (fun y => -(c * heightBump y)) =ᶠ[𝓝 0] fun y => 2 * c * y := by
      filter_upwards [isOpen_Ioo.mem_nhds
        (show (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) by norm_num)] with y hy
      have hloc : (fun y => -(c * heightBump y)) =ᶠ[𝓝 y] fun y => -(c * (1 - y ^ 2)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
        rw [heightBump_eq (by nlinarith [hz.1, hz.2])]
      rw [hloc.deriv_eq]
      have h : HasDerivAt (fun y : ℝ => -(c * (1 - y ^ 2))) (2 * c * y) y := by
        refine ((((hasDerivAt_id y).pow 2).const_sub 1).const_mul c).neg.congr_deriv ?_
        simp
        ring
      exact h.deriv
    rw [he.deriv_eq]
    simp [mul_comm]

/-- **After the band there is one line.** -/
theorem isConnected_bandLevel_one : IsConnected {w : ℂ | bandLevel 1 w = 0} := by
  obtain ⟨Θ, hΘ, hiff⟩ := exists_isSupportedFamily_pass
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have he : {w : ℂ | bandLevel 1 w = 0} =
      (fun y : ℝ => Θ' 1 ⟨-4 + 25 / 4 * heightBump y, y⟩) '' univ := by
    ext w
    have e : bandLevel 1 w = 0 ↔ (Θ 1 w).re = -4 + 25 / 4 * heightBump (Θ 1 w).im := by
      have h := hiff w
      rw [show cubic w.re - 25 * heightBump w.im = bandLevel 1 w by rw [bandLevel]; norm_num] at h
      rw [← Real.sign_eq_zero_iff, ← h, Real.sign_eq_zero_iff, graphLevel]
      constructor <;> intro h' <;> linarith
    simp only [mem_ofPred_eq, e, image_univ, mem_range]
    constructor
    · exact fun h => ⟨(Θ 1 w).im, by rw [← h, Complex.eta, (hinv 1 w).1]⟩
    · rintro ⟨y, rfl⟩
      rw [(hinv 1 _).2]
  rw [he]
  refine isConnected_univ.image _ ((hΘ'.contDiff 1).continuous.comp ?_).continuousOn
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.add (continuous_const.mul contDiff_heightBump.continuous)).prodMk
      continuous_id)

/-- The band avoids the middle line left of `-4`, on `(0, 1]` and right of `3`. -/
theorem bandLevel_ne_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {w : ℂ} (hy : w.im = 0)
    (hx : w.re ≤ -4 ∨ (0 < w.re ∧ w.re ≤ 1) ∨ 3 ≤ w.re) : bandLevel s w ≠ 0 := by
  intro h
  simp only [bandLevel, hy, heightBump_zero, mul_one, sub_eq_zero, cubic] at h
  rcases hx with hx | ⟨hx, hx1⟩ | hx
  · nlinarith [hs.1, sq_nonneg (w.re - 1)]
  · nlinarith [hs.1, mul_pos hx (show 0 < 6 - w.re ^ 2 - 2 * w.re by nlinarith)]
  · nlinarith [hs.2, mul_nonneg (sub_nonneg.2 hx) (show 0 ≤ w.re + 4 by linarith)]

end Lasagna.Winding

end
