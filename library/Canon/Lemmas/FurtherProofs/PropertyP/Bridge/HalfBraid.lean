/-
Holes in the ring which differ by a half twist.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.AxisEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CrossEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SquareRing

/-!
# Half twists

The ways to join two surfaces differ by half twists of two strands in the ring.

## Main results

* `FurtherProofs.PropertyP.isHalfBraid_crossEnd`, `FurtherProofs.PropertyP.isHalfBraid_axisEnd`:
  crossing surfaces and joined ones differ by a half twist, and so do the two ways to join surfaces.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- Two functions with values in the same discs differ by a square. -/
theorem exists_root_of_norm_lt {X : Type*} [TopologicalSpace X] {S : Set X} {F G : X → ℂ}
    (hF : ContinuousOn F S) (hG : ContinuousOn G S)
    (h : ∀ x ∈ S, F =ᶠ[𝓝[S] x] G ∨ ∃ e : ℂ, ‖F x - e‖ < ‖e‖ ∧ ‖G x - e‖ < ‖e‖) :
    ∃ k : X → ℂ, ContinuousOn k S ∧ (∀ x ∈ S, k x ≠ 0 ∧ G x = k x ^ 2 * F x) ∧
      ∀ x, F x = G x → k x = 1 := by
  have h1 (x : X) (hx : F x = G x) : Complex.exp (Complex.log (G x / F x) / 2) = 1 := by
    rcases eq_or_ne (F x) 0 with h0 | h0
    · simp [h0]
    · simp [← hx, div_self h0]
  have h2 {a e : ℂ} (ha : ‖a - e‖ < ‖e‖) : 0 < (a / e).re := by
    have h0 : e ≠ 0 := fun h0 => by simp [h0] at ha; linarith [norm_nonneg a]
    have h3 : ‖a / e - 1‖ < 1 := by
      rw [div_sub_one h0, norm_div]
      exact (div_lt_one (norm_pos_iff.2 h0)).2 ha
    have h4 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h3.le)).1
    have h5 := (Complex.abs_re_le_norm (a / e - 1)).trans_lt h3
    rw [Complex.sub_re, Complex.one_re, abs_lt] at h5
    linarith [h5.1]
  have h3 {a b e : ℂ} (ha : ‖a - e‖ < ‖e‖) (hb : ‖b - e‖ < ‖e‖) : b / a ∈ Complex.slitPlane := by
    have h0 : e ≠ 0 := fun h0 => by simp [h0] at ha; linarith [norm_nonneg a]
    have h4 := h2 ha
    have h5 := h2 hb
    have h6 : b / a = (b / e) / (a / e) := by
      rw [div_div_div_cancel_right₀ h0]
    rw [h6]
    generalize b / e = p at h5
    generalize a / e = q at h4
    have h7 : 0 < Complex.normSq q := Complex.normSq_pos.2 fun h7 => by simp [h7] at h4
    rw [Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, ← add_div, ← sub_div,
      div_pos_iff_of_pos_right h7, div_ne_zero_iff, and_iff_left h7.ne']
    by_contra! h8
    have h9 : (p.re * q.re + p.im * q.im) * q.re = p.re * (q.re * q.re) + p.re * q.im ^ 2 := by
      linear_combination q.im * h8.2
    linarith [mul_nonpos_of_nonpos_of_nonneg h8.1 h4.le, mul_pos h5 (mul_pos h4 h4),
      mul_nonneg h5.le (sq_nonneg q.im)]
  refine ⟨fun x => Complex.exp (Complex.log (G x / F x) / 2), fun x hx => ?_, fun x hx =>
    ⟨Complex.exp_ne_zero _, ?_⟩, h1⟩
  · rcases h x hx with h4 | ⟨e, he, he'⟩
    · exact (continuousWithinAt_const (b := (1 : ℂ))).congr_of_eventuallyEq (h4.mono fun y => h1 y)
        (h1 x (h4.self_of_nhdsWithin hx))
    · have h0 : F x ≠ 0 := fun h0 => by simp [h0] at he
      exact (((hG x hx).div (hF x hx) h0).clog (h3 he he')).div_const 2 |>.cexp
  · rcases h x hx with h4 | ⟨e, he, he'⟩
    · have h5 := h4.self_of_nhdsWithin hx
      exact ((congrArg (· ^ 2 * F x) (h1 x h5)).trans (by rw [one_pow, one_mul, h5])).symm
    · have h0 : F x ≠ 0 := fun h0 => by simp [h0] at he
      have h5 := Complex.slitPlane_ne_zero (h3 he he')
      rw [← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, Complex.exp_log h5,
        div_mul_cancel₀ _ h0]

/-- The square of the angle of `w`. -/
private theorem exp_arg_sq_mul_conj (w : ℂ) :
    Complex.exp (Complex.arg w * Complex.I) ^ 2 * conj w = w := by
  have h := Complex.norm_mul_exp_arg_mul_I w
  rcases eq_or_ne w 0 with rfl | h0
  · simp
  · have h1 : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
    refine mul_left_cancel₀ (pow_ne_zero 2 h1) ?_
    rw [← mul_assoc, ← mul_pow, h, sq, mul_assoc, Complex.mul_conj']
    ring

/-- Off a small box the two functions differ by a square. -/
theorem exists_root_axisEnd : ∃ k : ℂ × ℂ → ℂ,
    ContinuousOn k {q | q ∈ ring 3 ∧ ¬(|Real.log ‖q.1‖| ≤ 3 / 8 ∧ ‖q.2‖ ≤ 5 / 4)} ∧
      (∀ q ∈ ring 3, ¬(|Real.log ‖q.1‖| ≤ 3 / 8 ∧ ‖q.2‖ ≤ 5 / 4) →
        k q ≠ 0 ∧ axisEnd (-1) q = k q ^ 2 * axisEnd 1 q) ∧
          ∀ q, axisEnd 1 q = axisEnd (-1) q → k q = 1 := by
  set S : Set (ℂ × ℂ) := {q | q ∈ ring 3 ∧ ¬(|Real.log ‖q.1‖| ≤ 3 / 8 ∧ ‖q.2‖ ≤ 5 / 4)}
  have hc (ε : ℝ) : ContinuousOn (axisEnd ε) S :=
    (axisEnd ε).contDiffOn.continuousOn.mono fun q hq => hq.1
  have hv : ContinuousOn (fun q => tiltTurn (-1) (ballPoint q)) S :=
    (isBallIsotopy_tiltTurn.contDiff_inverse.comp
      (contDiff_prodMk_right 1)).continuous.comp_continuousOn
        (contDiffOn_ballPoint.continuousOn.mono fun q hq => hq.1.1)
  have hβ (v : ℝ × ℂ) (h : 2 < 16 * v.2.re ^ 2 ∨ 2 < v.1 ^ 2 + v.2.im ^ 2) :
      axisHole 1 1 v = axisHole (-1) 1 v := by
    have h1 : axisBump 1 v = 0 := by
      rcases h with h | h
      · simp [axisBump, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h.le)]
      · exact axisBump_eq_zero h.le
    simp [axisHole, h1]
  have key : ∀ q ∈ S, axisEnd 1 =ᶠ[𝓝[S] q] axisEnd (-1) ∨
      ∃ e : ℂ, ‖axisEnd 1 q - e‖ < ‖e‖ ∧ ‖axisEnd (-1) q - e‖ < ‖e‖ := fun q hq => by
    set v := tiltTurn (-1) (ballPoint q)
    by_cases h : 2 < 16 * v.2.re ^ 2 ∨ 2 < v.1 ^ 2 + v.2.im ^ 2
    · left
      have h1 : IsOpen ({v : ℝ × ℂ | 2 < 16 * v.2.re ^ 2} ∪ {v | 2 < v.1 ^ 2 + v.2.im ^ 2}) :=
        (isOpen_lt continuous_const (by fun_prop)).union (isOpen_lt continuous_const (by fun_prop))
      filter_upwards [(hv q hq).preimage_mem_nhdsWithin (h1.mem_nhds h)] with p hp using hβ _ hp
    · right
      rw [not_or, not_lt, not_lt] at h
      have h1 : ballHeight (ballPoint q) ≤ 3 := by
        have h2 : ballHeight v = ballHeight (ballPoint q) := ballHeight_tiltTurn _ _
        rw [← h2, ballHeight, sq_norm_eq_add]
        linarith
      have h2 : v = (-q.2.re, ⟨Real.log ‖q.1‖, q.2.im⟩) := tiltTurn_neg_one h1
      simp only [h2, neg_sq, ← sq_norm_eq_add] at h
      have h3 : 5 / 4 < ‖q.2‖ := by
        by_contra! h3
        exact hq.2 ⟨abs_le_of_sq_le_sq (by linarith [h.1]) (by norm_num), h3⟩
      have h4 {ε : ℝ} (hε : ε ^ 2 = 1) : ‖axisEnd ε q - q.2 ^ 2‖ < ‖q.2 ^ 2‖ := by
        rw [axisEnd_eq_of_le (by linarith [h.1]) h.2, add_sub_cancel_left, norm_pow]
        set b := Real.smoothTransition (2 - 16 * Real.log ‖q.1‖ ^ 2) *
          Real.smoothTransition (8 - 4 * ‖q.2‖ ^ 2)
        have hb : 0 ≤ b := mul_nonneg (Real.smoothTransition.nonneg _)
          (Real.smoothTransition.nonneg _)
        have hb' : b ≤ 1 := mul_le_one₀ (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
        have h5 : ‖(⟨-ε * b / 2, 4 * Real.log ‖q.1‖⟩ : ℂ)‖ ^ 2 ≤ (3 / 2) ^ 2 := by
          rw [sq_norm_eq_add]
          have h6 : (-ε * b / 2) ^ 2 = b ^ 2 / 4 := by
            rw [div_pow, mul_pow, neg_sq, hε]
            ring
          rw [h6]
          nlinarith [h.1]
        exact (le_of_sq_le_sq h5 (by norm_num)).trans_lt (by nlinarith)
      exact ⟨_, h4 (by norm_num), h4 (by norm_num)⟩
  obtain ⟨k, hk, hk1, hk2⟩ := exists_root_of_norm_lt (hc 1) (hc (-1)) key
  exact ⟨k, hk, fun q hq hq' => hk1 q ⟨hq, hq'⟩, hk2⟩

/-- Angles of smooth functions are smooth. -/
private theorem contDiff_arg {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (h : ∀ y, w y ∈ Complex.slitPlane) :
    ContDiff ℝ ∞ fun y => Complex.arg (w y) := by
  simp only [← Complex.log_im]
  exact Complex.imCLM.contDiff.comp (contDiff_iff_contDiffAt.2 fun y =>
    ((Complex.contDiffAt_log (h y)).restrict_scalars ℝ).comp y hw.contDiffAt)

theorem contDiff_axisCoeff (ε : ℝ) : ContDiff ℝ ∞ (axisCoeff ε) :=
  Complex.equivRealProdCLM.symm.contDiff.comp (((contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul
      (contDiff_id.pow 2))))).div_const 2).prodMk (contDiff_const.mul contDiff_id))

theorem axisCoeff_of_le (ε : ℝ) {y : ℝ} (hy : 2 ≤ 16 * y ^ 2) : axisCoeff ε y = ⟨0, 4 * y⟩ := by
  rw [axisCoeff, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, zero_div]

theorem conj_axisCoeff (y : ℝ) : axisCoeff 1 y = -conj (axisCoeff (-1) y) :=
  Complex.ext (by simp [axisCoeff]; ring) (by simp [axisCoeff])

theorem axisCoeff_mem_slitPlane (y : ℝ) : axisCoeff (-1) y ∈ Complex.slitPlane := by
  rcases eq_or_ne y 0 with rfl | hy
  · exact .inl (by norm_num [axisCoeff, Real.smoothTransition.one_of_one_le])
  · exact .inr (mul_ne_zero four_ne_zero hy)

/-- **The two ways to join surfaces** differ by a half twist. -/
theorem isHalfBraid_axisEnd : (axisEnd 1).IsHalfBraid (axisEnd (-1)) (axisCoeff 1)
    (fun y => Complex.arg (axisCoeff (-1) y) + Real.pi / 2) 1 (3 / 8) (1 / 2) (5 / 4)
      (13 / 10) where
  length_pos := by norm_num
  length_lt := by norm_num
  radius_pos := by norm_num
  radius_lt := by norm_num
  sq_add_sq_le := by norm_num
  sign_eq := .inl rfl
  contDiff_coeff := contDiff_axisCoeff 1
  contDiff_angle := (contDiff_arg (contDiff_axisCoeff _) axisCoeff_mem_slitPlane).add contDiff_const
  coeff_ne_zero y := by
    rw [conj_axisCoeff, neg_ne_zero, map_ne_zero]
    exact Complex.slitPlane_ne_zero (axisCoeff_mem_slitPlane y)
  norm_coeff_lt {y} hy := by
    have h1 : ‖axisCoeff 1 y‖ ^ 2 ≤ (3 / 2) ^ 2 := by
      have h2 : y ^ 2 ≤ (3 / 8) ^ 2 := sq_le_sq' (abs_le.1 hy).1 (abs_le.1 hy).2
      rcases le_or_gt 2 (16 * y ^ 2) with h | h
      · rw [axisCoeff_of_le 1 h, sq_norm_eq_add]
        linarith
      · rw [sq_norm_eq_add, axisCoeff]
        have h3 := Real.smoothTransition.nonneg (2 - 16 * y ^ 2)
        have h4 := Real.smoothTransition.le_one (2 - 16 * y ^ 2)
        nlinarith
    exact (le_of_sq_le_sq h1 (by norm_num)).trans_lt (by norm_num)
  angle_left {y} hy := by
    rw [axisCoeff_of_le _ (by nlinarith), Complex.arg_eq_neg_pi_div_two_iff.2 ⟨rfl, by
      show 4 * y < 0
      linarith⟩, neg_add_cancel]
  angle_right {y} hy := by
    rw [axisCoeff_of_le _ (by nlinarith), Complex.arg_eq_pi_div_two_iff.2 ⟨rfl, by
      show 0 < 4 * y
      linarith⟩, add_halves, one_mul]
  new_eq {q} _ (hq : |Real.log ‖q.1‖| < 1 / 2) hq' :=
    axisEnd_eq (by nlinarith [abs_lt.1 hq]) (by nlinarith [norm_nonneg q.2])
  old_eq {q} _ (hq : |Real.log ‖q.1‖| < 1 / 2) hq' := by
    rw [ringLog, axisEnd_eq (by nlinarith [abs_lt.1 hq]) (by nlinarith [norm_nonneg q.2]),
      conj_axisCoeff, Complex.ofReal_add, add_mul, Complex.exp_add, mul_pow, mul_neg, mul_assoc,
      mul_comm (_ ^ 2) (conj _), ← mul_assoc, exp_arg_sq_mul_conj, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I, Complex.I_sq]
    ring
  exists_root := by
    obtain ⟨k, hk, hk1, hk2⟩ := exists_root_axisEnd
    refine ⟨k, hk, hk1, fun q _ (hq : 3 / 8 < |Real.log ‖q.1‖|)
      (hq' : |Real.log ‖q.1‖| < 1 / 2) hq'' => hk2 q ?_⟩
    have h1 : 2 ≤ 16 * Real.log ‖q.1‖ ^ 2 := by
      rw [← sq_abs]
      nlinarith
    rw [axisEnd_eq (by nlinarith [abs_lt.1 hq']) (by nlinarith [norm_nonneg q.2]), axisEnd_eq
      (by nlinarith [abs_lt.1 hq']) (by nlinarith [norm_nonneg q.2]), axisCoeff_of_le _ h1,
        axisCoeff_of_le _ h1]

/-- The number whose angle is the angle of the half twist. -/
def crossCoeff (y : ℝ) : ℂ := ⟨Real.smoothTransition (2 - 4 * y ^ 2), -y⟩

theorem contDiff_crossCoeff : ContDiff ℝ ∞ crossCoeff :=
  Complex.equivRealProdCLM.symm.contDiff.comp ((Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))).prodMk contDiff_id.neg)

theorem crossCoeff_of_le {y : ℝ} (hy : 2 ≤ 4 * y ^ 2) : crossCoeff y = ⟨0, -y⟩ := by
  rw [crossCoeff, Real.smoothTransition.zero_of_nonpos (by linarith)]

theorem crossCoeff_mem_slitPlane (y : ℝ) : crossCoeff y ∈ Complex.slitPlane := by
  rcases eq_or_ne y 0 with rfl | hy
  · exact .inl (by norm_num [crossCoeff, Real.smoothTransition.one_of_one_le])
  · exact .inr (neg_ne_zero.2 hy)

theorem crossEnd_eq (q : ℂ × ℂ) :
    crossEnd q = q.2 ^ 2 + -conj (crossCoeff (Real.log ‖q.1‖)) ^ 2 := by
  have h1 : crossEnd q = q.2 ^ 2 +
      (Real.log ‖q.1‖ - crossBump 1 (ballPoint q) * Complex.I) ^ 2 := rfl
  have h2 : crossBump 1 (ballPoint q) = Real.smoothTransition (2 - 4 * Real.log ‖q.1‖ ^ 2) := by
    rw [crossBump, sub_self, zero_mul, zero_add, one_mul]
    rfl
  have h3 : (Real.log ‖q.1‖ - crossBump 1 (ballPoint q) * Complex.I : ℂ) =
      -Complex.I * conj (crossCoeff (Real.log ‖q.1‖)) := by
    rw [h2]
    refine Complex.ext ?_ ?_ <;> simp [crossCoeff]
  rw [h1, h3, mul_pow, neg_sq, Complex.I_sq, neg_one_mul]

theorem smoothEnd_eq (q : ℂ × ℂ) : smoothEnd q = q.2 ^ 2 +
    crossCoeff (Real.log ‖q.1‖) * conj (crossCoeff (Real.log ‖q.1‖)) := by
  have h1 : smoothEnd q = smoothPath 1 (ballPoint q) := rfl
  rw [h1, smoothPath, Complex.mul_conj, Complex.normSq_apply]
  simp [ballPoint, crossCoeff, sq, add_comm]

theorem norm_crossCoeff_sq_le {y : ℝ} (hy : |y| ≤ 3 / 4) : ‖crossCoeff y‖ ^ 2 ≤ 3 / 2 := by
  have h2 : y ^ 2 ≤ (3 / 4) ^ 2 := sq_le_sq' (abs_le.1 hy).1 (abs_le.1 hy).2
  rcases le_or_gt 2 (4 * y ^ 2) with h | h
  · rw [crossCoeff_of_le h, sq_norm_eq_add]
    linarith
  · rw [sq_norm_eq_add, crossCoeff]
    have h3 := Real.smoothTransition.nonneg (2 - 4 * y ^ 2)
    have h4 := Real.smoothTransition.le_one (2 - 4 * y ^ 2)
    nlinarith

/-- **Crossing surfaces and joined ones** differ by a half twist. -/
theorem isHalfBraid_crossEnd : crossEnd.IsHalfBraid smoothEnd (fun y => -conj (crossCoeff y) ^ 2)
    (fun y => Complex.arg (crossCoeff y) - Real.pi / 2) (-1) (3 / 4) 1 (5 / 4) (13 / 10) where
  length_pos := by norm_num
  length_lt := by norm_num
  radius_pos := by norm_num
  radius_lt := by norm_num
  sq_add_sq_le := by norm_num
  sign_eq := .inr rfl
  contDiff_coeff := ((Complex.conjCLE.contDiff.comp contDiff_crossCoeff).pow 2).neg
  contDiff_angle := (contDiff_arg contDiff_crossCoeff crossCoeff_mem_slitPlane).sub contDiff_const
  coeff_ne_zero y := neg_ne_zero.2 (pow_ne_zero 2 ((map_ne_zero _).2
    (Complex.slitPlane_ne_zero (crossCoeff_mem_slitPlane y))))
  norm_coeff_lt {y} hy := by
    rw [norm_neg, norm_pow, Complex.norm_conj]
    exact (norm_crossCoeff_sq_le hy).trans_lt (by norm_num)
  angle_left {y} hy := by
    rw [crossCoeff_of_le (by nlinarith), Complex.arg_eq_pi_div_two_iff.2 ⟨rfl, by
      show 0 < -y
      linarith⟩, sub_self]
  angle_right {y} hy := by
    rw [crossCoeff_of_le (by nlinarith), Complex.arg_eq_neg_pi_div_two_iff.2 ⟨rfl, by
      show -y < 0
      linarith⟩]
    ring
  new_eq {q} _ _ _ := crossEnd_eq q
  old_eq {q} _ _ _ := by
    have h1 := exp_arg_sq_mul_conj (crossCoeff (Real.log ‖q.1‖))
    rw [smoothEnd_eq, ringLog, sub_eq_add_neg, Complex.ofReal_add, add_mul, Complex.exp_add,
      mul_pow, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, neg_mul,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_pow, Complex.I_sq]
    linear_combination -conj (crossCoeff (Real.log ‖q.1‖)) * h1
  exists_root := by
    have h0 {q : ℂ × ℂ} (h : 2 ≤ 4 * Real.log ‖q.1‖ ^ 2) : crossEnd q = smoothEnd q := by
      rw [crossEnd_eq, smoothEnd_eq, crossCoeff_of_le h]
      refine congrArg (q.2 ^ 2 + ·) (Complex.ext ?_ ?_) <;> simp [sq]
    set S : Set (ℂ × ℂ) := {q | q ∈ ring 3 ∧ ¬(|Real.log ‖q.1‖| ≤ 3 / 4 ∧ ‖q.2‖ ≤ 5 / 4)}
    have hc (F : RingHole) : ContinuousOn F S := F.contDiffOn.continuousOn.mono fun q hq => hq.1
    have key : ∀ q ∈ S, crossEnd =ᶠ[𝓝[S] q] smoothEnd ∨
        ∃ e : ℂ, ‖crossEnd q - e‖ < ‖e‖ ∧ ‖smoothEnd q - e‖ < ‖e‖ := fun q hq => by
      by_cases h : 2 < 4 * Real.log ‖q.1‖ ^ 2
      · left
        have h1 : ContinuousOn (fun q : ℂ × ℂ => 4 * Real.log ‖q.1‖ ^ 2) S :=
          (continuousOn_const.mul (contDiffOn_log_norm.continuousOn.pow 2)).mono fun q hq => hq.1.1
        filter_upwards [(h1 q hq).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds h)] with p hp using
          h0 (le_of_lt hp)
      · have h1 : |Real.log ‖q.1‖| ≤ 3 / 4 := abs_le_of_sq_le_sq (by linarith) (by norm_num)
        have h2 : 5 / 4 < ‖q.2‖ := not_le.1 fun h2 => hq.2 ⟨h1, h2⟩
        have h3 := norm_crossCoeff_sq_le h1
        refine .inr ⟨q.2 ^ 2, ?_, ?_⟩
        · rw [crossEnd_eq, add_sub_cancel_left, norm_neg, norm_pow, norm_pow, Complex.norm_conj]
          nlinarith
        · rw [smoothEnd_eq, add_sub_cancel_left, norm_mul, norm_pow, Complex.norm_conj, ← sq]
          nlinarith
    obtain ⟨k, hk, hk1, hk2⟩ := exists_root_of_norm_lt (hc crossEnd) (hc smoothEnd) key
    refine ⟨k, hk, fun q hq hq' => hk1 q ⟨hq, hq'⟩, fun q _ (hq : 3 / 4 < |Real.log ‖q.1‖|) _ _ =>
      hk2 q (h0 ?_)⟩
    rw [← sq_abs]
    nlinarith

end FurtherProofs.PropertyP
