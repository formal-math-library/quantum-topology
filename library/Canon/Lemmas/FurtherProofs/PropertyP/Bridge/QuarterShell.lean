/-
The covering of the ring near the boundary of the ring.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingShell
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.LiftPath

/-!
# Quarters of the shell of the ring

Let the two sheets be joined in the ring so that the orientations fit.  Near the boundary of the
ring the covering off the holes is cut into four quarters by the signs of `q.2.im` and `log ‖q.1‖`.
In each quarter there is one sheet, and the quarter is connected, since both labels are odd along
loops in it.

## Main results

* `FurtherProofs.PropertyP.isPreconnected_quarterShell`: the quarters are connected.
* `FurtherProofs.PropertyP.preconnectedSpace_smoothRing`: the covering is connected.
-/

open Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- There is a continuous square root on a half plane. -/
private theorem exists_continuousOn_sq_eq {ε : ℝ} (hε : ε ^ 2 = 1) :
    ∃ r : ℂ → ℂ, ContinuousOn r {v | v ≠ 0 ∧ 0 ≤ ε * v.im} ∧ ∀ v, v ≠ 0 → r v ^ 2 = v := by
  have h1 : ε ≠ 0 := fun h => by simp [h] at hε
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (ε * Complex.I) two_pos
  refine ⟨fun v => c * Complex.exp (Complex.log (-(ε * Complex.I * v)) / 2), ?_, fun v hv => ?_⟩
  · refine continuousOn_const.mul (ContinuousOn.cexp (ContinuousOn.div_const (ContinuousOn.clog
      (by fun_prop) fun v hv => ?_) 2))
    rw [Complex.mem_slitPlane_iff]
    simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, mul_one,
      zero_sub, zero_add, add_zero, neg_neg]
    rcases hv.2.lt_or_eq with h2 | h2
    · exact .inl h2
    · refine .inr fun h3 => hv.1 (Complex.ext ?_ ?_)
      · exact (mul_eq_zero.1 (neg_eq_zero.1 h3)).resolve_left h1
      · exact (mul_eq_zero.1 h2.symm).resolve_left h1
  · have h2 : -(ε * Complex.I * v) ≠ 0 := by simp [h1, hv]
    rw [mul_pow, hc, ← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
      Complex.exp_log h2]
    have h3 : (ε : ℂ) ^ 2 = 1 := by exact_mod_cast hε
    linear_combination v * h3 - (ε : ℂ) ^ 2 * v * Complex.I_sq

private theorem smoothRing_apply {q : ℂ × ℂ} (hq : 2 ≤ ringHeight q) :
    smoothRing q = q.2 ^ 2 + (Real.log ‖q.1‖ : ℂ) ^ 2 := by
  show smoothHole q = _
  rw [smoothHole, ringBump_eq_zero hq]
  simp

variable (m : ℕ)

/-- **The quarters of the shell are connected in the covering.** -/
theorem isPreconnected_quarterShell {ε ε' : ℝ} (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1) :
    IsPreconnected {x : smoothRing.piece m | 4 < ringHeight (smoothRing.base m x) ∧
      0 ≤ ε * (smoothRing.base m x).2.im ∧ 0 ≤ ε' * Real.log ‖(smoothRing.base m x).1‖} := by
  obtain ⟨r, hr, hr'⟩ := exists_continuousOn_sq_eq hε
  have hεc : (ε : ℂ) ^ 2 = 1 := by exact_mod_cast hε
  have hεc' : (ε' : ℂ) ^ 2 = 1 := by exact_mod_cast hε'
  let M := ℝ × ℂ × ℝ × Ioo (4 : ℝ) 9
  let w (p : M) : ℂ := Complex.exp p.2.1 ^ 2
  let Y (p : M) : ℝ := max 0 (-(ε * (w p).im)) + p.2.2.1 ^ 2
  let z (p : M) : ℂ := w p + ε * Y p * Complex.I
  let v (p : M) : ℂ := z p + ε * Y p * Complex.I
  let h (p : M) : ℝ := Y p ^ 2 + ‖z p‖ ^ 2
  let l (p : M) : ℝ := √(p.2.2.2 / h p)
  let u (p : M) : ℂ := (l p * (ε' * Y p) : ℝ) + p.1 * Complex.I
  let q (p : M) : ℂ × ℂ := (Complex.exp (u p), l p * z p)
  let ρ (p : M) : Fin 2 → ℂ := ![Complex.exp (u p / 2) ^ m * (l p * Complex.exp p.2.1 * r (v p)),
    Complex.exp (u p / 2)]
  have hY (p) : 0 ≤ Y p := add_nonneg (le_max_left _ _) (sq_nonneg _)
  have hz (p) : 0 ≤ ε * (z p).im := by
    have h1 : -(ε * (w p).im) ≤ Y p :=
      (le_max_right _ _).trans (le_add_of_nonneg_right (sq_nonneg _))
    have h2 : (z p).im = (w p).im + ε * Y p := by simp [z]
    rw [h2]
    linear_combination h1 - Y p * hε
  have hv (p) : 0 ≤ ε * (v p).im := by
    have h2 : (v p).im = (z p).im + ε * Y p := by simp [v]
    rw [h2]
    linear_combination hz p + hY p - Y p * hε
  have hv0 (p) : v p ≠ 0 := fun h1 => by
    have h2 : ε * (z p).im + Y p = 0 := by
      have h2 : (v p).im = (z p).im + ε * Y p := by simp [v]
      rw [h1, Complex.zero_im] at h2
      linear_combination -ε * h2 - Y p * hε
    have h3 : Y p = 0 := by linarith [hz p, hY p]
    have h4 : w p = 0 := by simpa [v, z, h3] using h1
    exact pow_ne_zero 2 (Complex.exp_ne_zero _) h4
  have hh (p) : 0 < h p := by
    by_contra! h1
    have h2 : Y p = 0 := by nlinarith [sq_nonneg (Y p), sq_nonneg ‖z p‖]
    have h3 : ‖z p‖ = 0 := by nlinarith [sq_nonneg (Y p), sq_nonneg ‖z p‖]
    exact hv0 p (by simp [v, h2, norm_eq_zero.1 h3])
  have hl (p) : l p ^ 2 * h p = p.2.2.2 := by
    have h1 : (0 : ℝ) < p.2.2.2 := by linarith [p.2.2.2.2.1]
    rw [Real.sq_sqrt (div_pos h1 (hh p)).le, div_mul_cancel₀ _ (hh p).ne']
  have hl0 (p) : 0 ≤ l p := Real.sqrt_nonneg _
  have hlog (p) : Real.log ‖(q p).1‖ = l p * (ε' * Y p) := by
    rw [Complex.norm_exp, Real.log_exp]
    simp [u]
  have hq (p) : ringHeight (q p) = p.2.2.2 := by
    rw [ringHeight, hlog, ← hl p, norm_mul, Complex.norm_of_nonneg (hl0 p)]
    linear_combination l p ^ 2 * Y p ^ 2 * hε'
  have hF (p) : smoothRing (q p) = (l p : ℂ) ^ 2 * (w p * v p) := by
    rw [smoothRing_apply (by linarith [hq p, p.2.2.2.2.1]), hlog]
    push_cast
    have h1 : z p = w p + ε * Y p * Complex.I := rfl
    have h2 : v p = z p + ε * Y p * Complex.I := rfl
    rw [h2]
    linear_combination (l p : ℂ) ^ 2 * (z p + ε * Y p * Complex.I) * h1 +
      (l p : ℂ) ^ 2 * (Y p : ℂ) ^ 2 * hεc' - (l p : ℂ) ^ 2 * (Y p : ℂ) ^ 2 * hεc +
        (l p : ℂ) ^ 2 * (Y p : ℂ) ^ 2 * (ε : ℂ) ^ 2 * Complex.I_sq
  have hqp (p) : q p ∈ smoothRing.part := by
    have h1 : (0 : ℝ) < p.2.2.2 := by linarith [p.2.2.2.2.1]
    refine ⟨⟨Complex.exp_ne_zero _, (hq p).trans_lt ?_⟩, ?_⟩
    · norm_num
      exact p.2.2.2.2.2
    · rw [hF]
      exact mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2
        (div_pos h1 (hh p))).ne')) (mul_ne_zero (pow_ne_zero 2 (Complex.exp_ne_zero _)) (hv0 p))
  have hρ (p) (i) : ρ p i ^ 2 = smoothRing.label m i (q p) := by
    have h1 : Complex.exp (u p / 2) ^ 2 = Complex.exp (u p) := by
      rw [← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
    fin_cases i
    · show (Complex.exp (u p / 2) ^ m * (l p * Complex.exp p.2.1 * r (v p))) ^ 2 =
        Complex.exp (u p) ^ m * smoothRing (q p)
      rw [hF, mul_pow, mul_pow, mul_pow, hr' _ (hv0 p), ← h1]
      ring
    · exact h1
  choose G hG hG' using fun p => IsLabelling.exists_root_eq (smoothRing.isLabelling m)
    RingHole.finrank_ring isLocalFrameOn_ringFrame (hqp p) (hρ p)
  have hw : Continuous w := by fun_prop
  have hYc : Continuous Y := by fun_prop
  have hzc : Continuous z := by fun_prop
  have hvc : Continuous v := by fun_prop
  have hlc : Continuous l := (Continuous.div (by fun_prop) (by fun_prop) fun p => (hh p).ne').sqrt
  have huc : Continuous u := (Complex.continuous_ofReal.comp (hlc.mul (hYc.const_mul ε'))).add
    ((Complex.continuous_ofReal.comp continuous_fst).mul_const _)
  have hrc : Continuous fun p => r (v p) := hr.comp_continuous hvc fun p => ⟨hv0 p, hv p⟩
  have hec : Continuous fun p => Complex.exp (u p / 2) := (huc.div_const 2).cexp
  have hlξ : Continuous fun p : M => (l p : ℂ) * Complex.exp p.2.1 := by fun_prop
  have hGc : Continuous G := IsLabelling.continuous_of_root
    ((show Continuous q by fun_prop).congr fun p => (hG p).symm)
    (Fin.forall_fin_two.2 ⟨((hec.pow m).mul (hlξ.mul hrc)).congr fun p => (hG' p 0).symm,
      hec.congr fun p => (hG' p 1).symm⟩)
  have : PreconnectedSpace (Ioo (4 : ℝ) 9) := Subtype.preconnectedSpace isPreconnected_Ioo
  suffices h : ∀ x : smoothRing.piece m, (4 < ringHeight (smoothRing.base m x) ∧
      0 ≤ ε * (smoothRing.base m x).2.im ∧ 0 ≤ ε' * Real.log ‖(smoothRing.base m x).1‖) ↔
        x ∈ range G by
    rw [show {x : smoothRing.piece m | _} = range G from Set.ext h]
    exact isPreconnected_range hGc
  refine fun x => ⟨?_, ?_⟩
  · rintro ⟨h1, h2, h3⟩
    set b := smoothRing.base m x
    have hb : b ∈ smoothRing.part := RingHole.base_mem x
    let r₀ := (smoothRing.isLabelling m).root RingHole.finrank_ring isLocalFrameOn_ringFrame 0 x
    let r₁ := (smoothRing.isLabelling m).root RingHole.finrank_ring isLocalFrameOn_ringFrame 1 x
    have hr₀ : r₀ ^ 2 = b.1 ^ m * smoothRing b := IsLabelling.root_sq 0 x
    have hr₁ : r₁ ^ 2 = b.1 := IsLabelling.root_sq 1 x
    have hr₁' : r₁ ≠ 0 := IsLabelling.root_ne_zero 1 x
    let y := ε' * Real.log ‖b.1‖
    let w₀ : ℂ := b.2 - ε * y * Complex.I
    let v₀ : ℂ := b.2 + ε * y * Complex.I
    have hFb : smoothRing b = w₀ * v₀ := by
      rw [smoothRing_apply (by linarith)]
      simp only [w₀, v₀, y]
      push_cast
      linear_combination (ε : ℂ) ^ 2 * (ε' : ℂ) ^ 2 * (Real.log ‖b.1‖ : ℂ) ^ 2 * Complex.I_sq -
        (ε' : ℂ) ^ 2 * (Real.log ‖b.1‖ : ℂ) ^ 2 * hεc - (Real.log ‖b.1‖ : ℂ) ^ 2 * hεc'
    have hv₀ : v₀ ≠ 0 := right_ne_zero_of_mul (hFb ▸ hb.2)
    have hrv : r v₀ ≠ 0 := fun h => hv₀ (by rw [← hr' v₀ hv₀, h]; simp)
    let ζ := r₀ / (r₁ ^ m * r v₀)
    have hζ : ζ ^ 2 = w₀ := by
      rw [div_pow, hr₀, mul_pow, ← pow_mul, mul_comm m 2, pow_mul, hr₁, hr' _ hv₀, hFb,
        mul_div_mul_left _ _ (pow_ne_zero m hb.1.1), mul_div_cancel_right₀ _ hv₀]
    have hζ' : ζ ≠ 0 := fun h => left_ne_zero_of_mul (hFb ▸ hb.2) (by rw [← hζ, h]; simp)
    have hy : max 0 (-(ε * w₀.im)) ≤ y := by
      refine max_le h3 ?_
      have h4 : w₀.im = b.2.im - ε * y := by simp [w₀]
      rw [h4]
      linear_combination h2 + y * hε
    let p : M := (2 * r₁.arg, Complex.log ζ, √(y - max 0 (-(ε * w₀.im))), ⟨ringHeight b, h1, by
      have h4 := hb.1.2
      norm_num at h4
      exact h4⟩)
    have hξ : Complex.exp p.2.1 = ζ := Complex.exp_log hζ'
    have h4 : w p = w₀ := by rw [← hζ, ← hξ]
    have h5 : Y p = y := by
      show max 0 (-(ε * (w p).im)) + √(y - max 0 (-(ε * w₀.im))) ^ 2 = y
      rw [h4, Real.sq_sqrt (sub_nonneg.2 hy), add_sub_cancel]
    have h6 : z p = b.2 := by
      show w p + ε * Y p * Complex.I = b.2
      rw [h4, h5]
      exact sub_add_cancel _ _
    have h7 : v p = v₀ := by
      show z p + ε * Y p * Complex.I = v₀
      rw [h6, h5]
    have h8 : l p = 1 := by
      have h8 : h p = ringHeight b := by
        show Y p ^ 2 + ‖z p‖ ^ 2 = Real.log ‖b.1‖ ^ 2 + ‖b.2‖ ^ 2
        rw [h5, h6]
        linear_combination Real.log ‖b.1‖ ^ 2 * hε'
      show √(ringHeight b / h p) = 1
      rw [h8, div_self (by linarith), Real.sqrt_one]
    have h9 : Complex.exp (u p / 2) = r₁ := by
      have h9 : l p * (ε' * Y p) = 2 * Real.log ‖r₁‖ := by
        have h9 : Real.log ‖b.1‖ = 2 * Real.log ‖r₁‖ := by
          rw [← hr₁, norm_pow, Real.log_pow, Nat.cast_ofNat]
        rw [h8, h5, ← h9]
        linear_combination Real.log ‖b.1‖ * hε'
      have h10 : u p / 2 = Complex.log r₁ := by
        show ((l p * (ε' * Y p) : ℝ) + (2 * r₁.arg : ℝ) * Complex.I) / 2 =
          Real.log ‖r₁‖ + r₁.arg * Complex.I
        rw [h9]
        push_cast
        ring
      rw [h10, Complex.exp_log hr₁']
    refine ⟨p, IsLabelling.ext ((hG p).trans (Prod.ext ?_ ?_)) (Fin.forall_fin_two.2
      ⟨(hG' p 0).trans ?_, (hG' p 1).trans h9⟩)⟩
    · show Complex.exp (u p) = b.1
      rw [← hr₁, ← h9, ← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
    · show l p * z p = b.2
      rw [h8, h6, Complex.ofReal_one, one_mul]
    · show Complex.exp (u p / 2) ^ m * (l p * Complex.exp p.2.1 * r (v p)) = r₀
      rw [h9, h8, h7, hξ, Complex.ofReal_one, one_mul, mul_left_comm]
      exact div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero m hr₁') hrv)
  · rintro ⟨p, rfl⟩
    have h1 : smoothRing.base m (G p) = q p := hG p
    rw [h1, hq, hlog]
    refine ⟨p.2.2.2.2.1, ?_, ?_⟩
    · have h2 : (q p).2.im = l p * (z p).im := Complex.im_ofReal_mul _ _
      rw [h2, mul_left_comm]
      exact mul_nonneg (hl0 p) (hz p)
    · have h2 : ε' * (l p * (ε' * Y p)) = l p * Y p := by linear_combination l p * Y p * hε'
      rw [h2]
      exact mul_nonneg (hl0 p) (hY p)

/-- There is a point in all quarters of the shell. -/
theorem exists_mem_quarterShell : ∃ x : smoothRing.piece m, 4 < ringHeight (smoothRing.base m x) ∧
    (smoothRing.base m x).2.im = 0 ∧ Real.log ‖(smoothRing.base m x).1‖ = 0 := by
  have h1 : ringHeight (1, 5 / 2) = 25 / 4 := by norm_num [ringHeight]
  have h2 : ((1, 5 / 2) : ℂ × ℂ) ∈ smoothRing.part := by
    refine ⟨⟨one_ne_zero, h1.trans_lt (by norm_num)⟩, ?_⟩
    rw [smoothRing_apply (by linarith)]
    norm_num
  obtain ⟨x, hx⟩ := (RingHole.range_base (m := m)).ge h2
  refine ⟨x, ?_⟩
  rw [hx, h1]
  norm_num

private theorem exists_sign (a : ℝ) : ∃ ε : ℝ, ε ^ 2 = 1 ∧ 0 ≤ ε * a :=
  (le_total 0 a).elim (fun h => ⟨1, one_pow 2, by linarith⟩) fun h => ⟨-1, by simp, by linarith⟩

/-- A point of the ring is joined to a point near the boundary. -/
private theorem exists_joinedIn_part {b : ℂ × ℂ} (hb : b ∈ smoothRing.part)
    (hb' : ringHeight b ≤ 4) : ∃ q, 4 < ringHeight q ∧ JoinedIn smoothRing.part b q := by
  have hh (τ : ℝ) : ringHeight (b.1, ⟨τ, b.2.im⟩) = Real.log ‖b.1‖ ^ 2 + τ ^ 2 + b.2.im ^ 2 := by
    rw [ringHeight, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hb1 : ringHeight b = Real.log ‖b.1‖ ^ 2 + b.2.re ^ 2 + b.2.im ^ 2 := hh b.2.re
  obtain ⟨ε, hε, ha⟩ := exists_sign b.2.re
  obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = 5 - Real.log ‖b.1‖ ^ 2 - b.2.im ^ 2 := by
    have h1 : 0 < 5 - Real.log ‖b.1‖ ^ 2 - b.2.im ^ 2 := by linarith [sq_nonneg b.2.re]
    exact ⟨_, Real.sqrt_pos.2 h1, Real.sq_sqrt h1.le⟩
  have hεs : (ε * s) ^ 2 = s ^ 2 := by rw [mul_pow, hε, one_mul]
  refine ⟨(b.1, ⟨ε * s, b.2.im⟩), ?_, JoinedIn.of_segment_subset ?_⟩
  · rw [hh]
    linarith
  rintro _ ⟨α, β, hα, hβ, hαβ, rfl⟩
  set τ := α * b.2.re + β * (ε * s) with hτ
  have h1 : α • b + β • ((b.1, ⟨ε * s, b.2.im⟩) : ℂ × ℂ) = (b.1, ⟨τ, b.2.im⟩) := by
    refine Prod.ext ?_ (Complex.ext ?_ ?_)
    · show α • b.1 + β • b.1 = b.1
      rw [← add_smul, hαβ, one_smul]
    · simp [τ]
    · simp [← add_mul, hαβ]
  rw [h1]
  refine ⟨⟨hb.1.1, ?_⟩, fun h2 => ?_⟩
  · have h3 : τ ^ 2 ≤ α * b.2.re ^ 2 + β * s ^ 2 := by
      rw [← hεs, hτ]
      linear_combination mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (b.2.re - ε * s)) +
        (α * b.2.re ^ 2 + β * (ε * s) ^ 2) * hαβ
    have h4 : α * ringHeight b ≤ α * 4 := mul_le_mul_of_nonneg_left hb' hα
    show ringHeight _ < _
    rw [hh]
    rw [hb1] at h4
    rw [hs'] at h3
    linear_combination h3 + h4 + hα + (5 - Real.log ‖b.1‖ ^ 2 - b.2.im ^ 2) * hαβ
  · have h3 : smoothHole (b.1, ⟨τ, b.2.im⟩) = 0 := h2
    have h4 : 0 ≤ ringBump (b.1, ⟨τ, b.2.im⟩) := Real.smoothTransition.nonneg _
    rw [smoothHole, ← Complex.ofReal_pow] at h3
    have h5 : τ * b.2.im + b.2.im * τ = 0 := by simpa [sq] using congrArg Complex.im h3
    have h6 : τ * τ - b.2.im * b.2.im + Real.log ‖b.1‖ * Real.log ‖b.1‖ +
      ringBump (b.1, ⟨τ, b.2.im⟩) / 2 = 0 := by simpa [sq] using congrArg Complex.re h3
    have h7 : τ = 0 := by
      rcases mul_eq_zero.1 (show τ * b.2.im = 0 by linarith) with h7 | h7
      · exact h7
      · rw [h7] at h4 h6
        exact mul_self_eq_zero.1 (by
          linarith [mul_self_nonneg τ, mul_self_nonneg (Real.log ‖b.1‖)])
    have h8 : β * s = 0 := le_antisymm (by
      linear_combination mul_nonneg hα ha + ε * h7 - ε * hτ - β * s * hε) (mul_nonneg hβ hs.le)
    have h9 : β = 0 := (mul_eq_zero.1 h8).resolve_right hs.ne'
    rw [hτ, show α = 1 by linarith, h9, one_mul, zero_mul, add_zero] at h2
    exact hb.2 h2

/-- **The covering is connected.** -/
instance preconnectedSpace_smoothRing : PreconnectedSpace (smoothRing.piece m) := by
  obtain ⟨x₀, h₀, h₁, h₂⟩ := exists_mem_quarterShell m
  have key (x : smoothRing.piece m) (hx : 4 < ringHeight (smoothRing.base m x)) :
      x ∈ connectedComponent x₀ := by
    obtain ⟨ε, hε, h3⟩ := exists_sign (smoothRing.base m x).2.im
    obtain ⟨ε', hε', h4⟩ := exists_sign (Real.log ‖(smoothRing.base m x).1‖)
    exact (isPreconnected_quarterShell m hε hε').subset_connectedComponent
      ⟨h₀, by simp [h₁], by simp [h₂]⟩ ⟨hx, h3, h4⟩
  have h (x) : x ∈ connectedComponent x₀ := by
    rcases lt_or_ge 4 (ringHeight (smoothRing.base m x)) with hx | hx
    · exact key x hx
    · obtain ⟨q, hq, hxq⟩ := exists_joinedIn_part (RingHole.base_mem x) hx
      obtain ⟨y, rfl, hxy⟩ := IsLabelling.exists_joinedIn subset_rfl hxq
      rw [connectedComponent_eq (key y hq),
        ← connectedComponent_eq (pathComponent_subset_component x hxy.joined)]
      exact mem_connectedComponent
  exact ⟨eq_univ_of_forall h ▸ isPreconnected_connectedComponent⟩

end FurtherProofs.PropertyP
