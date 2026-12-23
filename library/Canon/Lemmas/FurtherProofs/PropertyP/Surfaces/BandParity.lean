/-
One of two bands beside a marked point of a torus has odd degree.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingRoot
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.SaddleBand

/-!
# Bands beside a marked point

A function without zeros on a torus with a hole and two marked points has odd degree around one of
them.  Then it has odd degree along the band on the right of this point, or along the one on its
left.

Route: if it were a square along both bands, then the roots would agree in their common part, and so
would the two roots of the coordinate around the marked point.

## Main results

* `FurtherProofs.PropertyP.isSquareTimes_saddleBand`
-/

open scoped ComplexConjugate
open Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- A function without zeros on an annulus is a square times a power of the coordinate. -/
theorem exists_annulus_root {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : ContinuousOn f {ζ | ζ ≠ 0 ∧ |Real.log ‖ζ‖| < R})
    (hf0 : ∀ ζ, ζ ≠ 0 → |Real.log ‖ζ‖| < R → f ζ ≠ 0) :
    ∃ m : ℕ, IsSquareTimes {ζ | ζ ≠ 0 ∧ |Real.log ‖ζ‖| < R} (fun ζ => ζ ^ m) f := by
  -- the annulus is stretched to the ring
  let g (a : ℝ) (ζ : ℂ) : ℂ := Real.exp (a * Real.log ‖ζ‖) * ζ
  have hg0 : ∀ a ζ, ζ ≠ 0 → g a ζ ≠ 0 := fun a ζ h =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') h
  have hgn : ∀ a ζ, ζ ≠ 0 → Real.log ‖g a ζ‖ = (a + 1) * Real.log ‖ζ‖ := fun a ζ h => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, Real.log_mul
      (Real.exp_pos _).ne' (norm_ne_zero_iff.2 h), Real.log_exp]
    ring
  have hgc : ∀ a, ContinuousOn (g a) {ζ | ζ ≠ 0} := fun a =>
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
      (continuous_norm.continuousOn.log fun ζ h => norm_ne_zero_iff.2 h)).rexp).mul continuousOn_id
  have hgA : ∀ q ∈ ring 3,
      g (R / 3 - 1) q.1 ∈ {ζ : ℂ | ζ ≠ 0 ∧ |Real.log ‖ζ‖| < R} := fun q hq => by
    refine ⟨hg0 _ _ hq.1, ?_⟩
    have h1 : |Real.log ‖q.1‖| < 3 := abs_lt_of_sq_lt_sq
      (lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) hq.2) (by norm_num)
    rw [hgn _ _ hq.1, sub_add_cancel, abs_mul, abs_of_pos (by positivity)]
    nlinarith
  obtain ⟨r, m, hr, h⟩ := exists_ring_root (f := fun q => f (g (R / 3 - 1) q.1))
    (hf.comp ((hgc _).comp continuousOn_fst fun q hq => hq.1) hgA)
    fun q hq => hf0 _ (hgA q hq).1 (hgA q hq).2
  let a := 3 / R - 1
  have hq : ∀ ζ : ℂ, ζ ≠ 0 ∧ |Real.log ‖ζ‖| < R → (g a ζ, (0 : ℂ)) ∈ ring 3 := fun ζ hζ => by
    refine ⟨hg0 _ _ hζ.1, ?_⟩
    rw [hgn _ _ hζ.1, sub_add_cancel, norm_zero, mul_pow, div_pow, ← sq_abs (Real.log ‖ζ‖)]
    have h1 := sq_lt_sq' (by linarith [abs_nonneg (Real.log ‖ζ‖)]) hζ.2
    rw [div_mul_eq_mul_div, zero_pow two_ne_zero, add_zero, div_lt_iff₀ (by positivity)]
    nlinarith
  have hgg : ∀ ζ : ℂ, ζ ≠ 0 → g (R / 3 - 1) (g a ζ) = ζ := fun ζ h0 => by
    show (Real.exp ((R / 3 - 1) * Real.log ‖g a ζ‖) : ℂ) * (Real.exp (a * Real.log ‖ζ‖) * ζ) = ζ
    rw [hgn _ _ h0, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    have h1 : (R / 3 - 1) * ((a + 1) * Real.log ‖ζ‖) + a * Real.log ‖ζ‖ = 0 := by
      simp only [a]
      field_simp
      ring
    rw [h1, Real.exp_zero, Complex.ofReal_one, one_mul]
  have hlog : ContinuousOn (fun ζ : ℂ => Real.log ‖ζ‖) {ζ | ζ ≠ 0 ∧ |Real.log ‖ζ‖| < R} :=
    continuous_norm.continuousOn.log fun ζ h => norm_ne_zero_iff.2 h.1
  refine ⟨m, fun ζ => r (g a ζ, 0) * Real.exp (m * (a * Real.log ‖ζ‖) / 2),
    (hr.comp (((hgc a).mono fun ζ h => h.1).prodMk continuousOn_const) hq).mul
      (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.mul
        (continuousOn_const.mul hlog)).div_const 2).rexp), fun ζ hζ => ?_⟩
  have h1 : f ζ = r (g a ζ, 0) ^ 2 * g a ζ ^ m := by
    have h2 := h _ (hq ζ hζ)
    simp only at h2
    rwa [hgg ζ hζ.1] at h2
  have h2 : (Real.exp (a * Real.log ‖ζ‖) : ℂ) ^ m =
      (Real.exp (m * (a * Real.log ‖ζ‖) / 2) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  refine ⟨mul_ne_zero (fun h3 => hf0 ζ hζ.1 hζ.2 ?_)
    (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'), ?_⟩
  · rw [h1, h3]
    ring
  · show f ζ = (r (g a ζ, 0) * Real.exp (m * (a * Real.log ‖ζ‖) / 2)) ^ 2 * ζ ^ m
    rw [h1, mul_pow (r _), ← h2, mul_assoc, ← mul_pow]

/-- A function without zeros on an annulus is a square, or a square times the coordinate. -/
theorem isSquareTimes_one_or_id {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : ContinuousOn f {ζ | ζ ≠ 0 ∧ |Real.log ‖ζ‖| < R})
    (hf0 : ∀ ζ, ζ ≠ 0 → |Real.log ‖ζ‖| < R → f ζ ≠ 0) :
    IsSquareTimes {ζ | ζ ≠ 0 ∧ |Real.log ‖ζ‖| < R} (fun _ => 1) f ∨
      IsSquareTimes {ζ | ζ ≠ 0 ∧ |Real.log ‖ζ‖| < R} (fun ζ => ζ) f := by
  obtain ⟨m, hm⟩ := exists_annulus_root hR hf hf0
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · exact .inl (IsSquareTimes.trans ⟨fun ζ => ζ ^ k, by fun_prop, fun ζ hζ =>
      ⟨pow_ne_zero k hζ.1, by ring⟩⟩ hm)
  · exact .inr (IsSquareTimes.trans ⟨fun ζ => ζ ^ k, by fun_prop, fun ζ hζ =>
      ⟨pow_ne_zero k hζ.1, by ring⟩⟩ hm)

private theorem le_zero_or_one_le (m : ℤ) : (m : ℝ) ≤ 0 ∨ 1 ≤ (m : ℝ) := by
  rcases le_or_gt m 0 with h | h
  · exact .inl (by exact_mod_cast h)
  · exact .inr (by exact_mod_cast h)

/-- The marked plane is symmetric. -/
theorem neg_conj_mem_markedPlane {z : ℂ} (hz : z ∈ markedPlane) : -conj z ∈ markedPlane := by
  refine ⟨fun m n => ?_, fun m n => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 := hz.1 (-m) n
    rw [Int.cast_neg, sub_neg_eq_add] at h1
    rwa [Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, neg_neg,
      abs_sub_comm, sub_neg_eq_add, add_comm]
  · refine (hz.2 (-m - 1) n).1 (Complex.ext ?_ ?_)
    · have h1 : -z.re = m + 1 / 2 := by simpa using congrArg Complex.re h
      push_cast
      linarith
    · simpa using congrArg Complex.im h
  · refine (hz.2 (-m) n).2 (Complex.ext ?_ ?_)
    · have h1 : -z.re = m := by simpa using congrArg Complex.re h
      push_cast
      linarith
    · simpa using congrArg Complex.im h

section Band

variable {B c : ℂ → ℂ}

/-- Along a band the function does not depend on the branch of the logarithm. -/
private theorem apply_log_exp (hB : ∀ z ∈ markedPlane, ∀ n : ℤ, B (z + ⟨0, n⟩) = B z)
    (hc : ∀ w (n : ℤ), c (w + n * (2 * Real.pi * Complex.I)) = c w + ⟨0, n⟩)
    (hcm : ∀ w : ℂ, |w.re| < 4 → c w ∈ markedPlane) {w : ℂ} (hw : |w.re| < 4) :
    B (c (Complex.log (Complex.exp w))) = B (c w) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (Complex.exp_log (Complex.exp_ne_zero w))
  rw [hn, hc, hB _ (hcm w hw)]

/-- The function is continuous along a band. -/
private theorem continuousOn_band (hB : ContinuousOn B markedPlane)
    (hB1 : ∀ z ∈ markedPlane, ∀ n : ℤ, B (z + ⟨0, n⟩) = B z) (hc : Continuous c)
    (hc1 : ∀ w (n : ℤ), c (w + n * (2 * Real.pi * Complex.I)) = c w + ⟨0, n⟩)
    (hcm : ∀ w : ℂ, |w.re| < 4 → c w ∈ markedPlane) :
    ContinuousOn (fun ζ => B (c (Complex.log ζ))) {ζ | ζ ≠ 0 ∧ |Real.log ‖ζ‖| < 4} := by
  intro ζ₀ h0
  -- a continuous branch nearby
  let ℓ (ζ : ℂ) : ℂ := Complex.log (ζ / ζ₀) + Complex.log ζ₀
  have h1 : ∀ ζ, ζ ≠ 0 → Complex.exp (ℓ ζ) = ζ ∧ (ℓ ζ).re = Real.log ‖ζ‖ := fun ζ h => by
    constructor
    · rw [Complex.exp_add, Complex.exp_log (div_ne_zero h h0.1), Complex.exp_log h0.1,
        div_mul_cancel₀ _ h0.1]
    · rw [Complex.add_re, Complex.log_re, Complex.log_re, norm_div, Real.log_div
        (norm_ne_zero_iff.2 h) (norm_ne_zero_iff.2 h0.1), sub_add_cancel]
  have h2 : ContinuousAt ℓ ζ₀ := by
    refine ((continuousAt_id.div_const ζ₀).clog ?_).add continuousAt_const
    simp [div_self h0.1]
  have h3 : ∀ ζ, ζ ≠ 0 ∧ |Real.log ‖ζ‖| < 4 → c (ℓ ζ) ∈ markedPlane := fun ζ h =>
    hcm _ (by rw [(h1 ζ h.1).2]; exact h.2)
  have h4 : ∀ ζ, ζ ≠ 0 ∧ |Real.log ‖ζ‖| < 4 → B (c (Complex.log ζ)) = B (c (ℓ ζ)) := fun ζ h => by
    have h5 := apply_log_exp hB1 hc1 hcm (w := ℓ ζ) (by rw [(h1 ζ h.1).2]; exact h.2)
    rwa [(h1 ζ h.1).1] at h5
  exact (ContinuousWithinAt.comp (f := fun ζ => c (ℓ ζ)) (hB (c (ℓ ζ₀)) (h3 ζ₀ h0))
    (hc.continuousAt.comp h2).continuousWithinAt fun ζ h => h3 ζ h).congr h4 (h4 ζ₀ h0)

end Band

/-- Around a marked point the function is a square times the coordinate. -/
private theorem isSquareTimes_marked {B r : ℂ → ℂ} (hB : ContinuousOn B markedPlane)
    (hB0 : ∀ z, B z ≠ 0) (hr : ContinuousOn r {w | w ≠ 0 ∧ ‖w‖ < 1})
    (hBr : ∀ w, w ≠ 0 → ‖w‖ < 1 → B (1 / 2 + sineDisc w) = r w ^ 2 * w) :
    IsSquareTimes {z | z ≠ 0 ∧ |z.re| < 3 / 10 ∧ |z.im| < 3 / 5} (fun z => z)
      fun z => B (1 / 2 + z) := by
  set R : Set ℂ := {z | z ≠ 0 ∧ |z.re| < 3 / 10 ∧ |z.im| < 3 / 5}
  have hR : ∀ z ∈ R, 1 / 2 + z ∈ markedPlane := fun z ⟨h0, hx, hy⟩ => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hx
    obtain ⟨h3, h4⟩ := abs_lt.1 hy
    have h5 : (1 / 2 + z).re = 1 / 2 + z.re := by simp
    have h6 := le_zero_or_one_le
    refine ⟨fun m n => .inl ?_, fun m n => ⟨fun h => h0 ?_, fun h => ?_⟩⟩
    · rw [h5]
      rcases h6 m with h | h
      · exact (by linarith : 1 / 8 < 1 / 2 + z.re - m).trans_le (le_abs_self _)
      · exact (by linarith : 1 / 8 < -(1 / 2 + z.re - m)).trans_le (neg_le_abs _)
    · have h7 : 1 / 2 + z.re = m + 1 / 2 := h5 ▸ congrArg Complex.re h
      have h8 : z.im = n := by simpa using congrArg Complex.im h
      obtain rfl : m = 0 := by
        have h9 : ((-1 : ℤ) : ℝ) < m ∧ (m : ℝ) < (1 : ℤ) := by
          push_cast
          constructor <;> linarith
        rw [Int.cast_lt, Int.cast_lt] at h9
        omega
      obtain rfl : n = 0 := by
        have h9 : ((-1 : ℤ) : ℝ) < n ∧ (n : ℝ) < (1 : ℤ) := by
          push_cast
          constructor <;> linarith
        rw [Int.cast_lt, Int.cast_lt] at h9
        omega
      exact Complex.ext (by simpa using h7) (by simpa using h8)
    · have h7 : 1 / 2 + z.re = m := h5 ▸ congrArg Complex.re h
      rcases h6 m with h | h <;> linarith
  have hRs : ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ z ∈ R, (a : ℂ) * z ∈ R := fun a h0 h1 z ⟨hz, hx, hy⟩ => by
    refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 h0.ne') hz, ?_, ?_⟩
    · rw [Complex.re_ofReal_mul, abs_mul, abs_of_pos h0]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans_lt hx
    · rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos h0]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans_lt hy
  -- the shrunk coordinate
  let W (z : ℂ) : ℂ := ⟨8 * Real.sin (Real.pi * (z.re / 40)), 8 * Real.sin (Real.pi * (z.im / 40))⟩
  have hWc : Continuous W := by
    simp only [W, Complex.mk_eq_add_mul_I]
    fun_prop
  have hsin : ∀ {a : ℝ}, |a| < 1 → a ≠ 0 → 0 < a * (8 * Real.sin (Real.pi * (a / 40))) :=
    fun {a} ha h0 => by
    obtain ⟨h1, h2⟩ := abs_lt.1 ha
    have hpi := Real.pi_pos
    rcases h0.lt_or_gt with h3 | h3
    · have h4 := Real.sin_neg_of_neg_of_neg_pi_lt (x := Real.pi * (a / 40)) (by nlinarith)
        (by nlinarith)
      nlinarith
    · have h4 := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi * (a / 40)) (by positivity)
        (by nlinarith)
      positivity
  have hasin : ∀ {a : ℝ}, |a| < 1 →
      Real.arcsin (8 * Real.sin (Real.pi * (a / 40)) / 8) / Real.pi = 1 / 40 * a := fun {a} ha => by
    obtain ⟨h1, h2⟩ := abs_lt.1 ha
    have hpi := Real.pi_pos
    rw [mul_div_cancel_left₀ _ (by norm_num), Real.arcsin_sin (by nlinarith) (by nlinarith),
      mul_div_cancel_left₀ _ hpi.ne']
    ring
  have hW : ∀ z ∈ R, W z ≠ 0 ∧ ‖W z‖ < 1 ∧ sineDisc (W z) = (1 / 40 : ℝ) * z :=
    fun z ⟨h0, hx, hy⟩ => by
    refine ⟨fun h => h0 (Complex.ext ?_ ?_), ?_, Complex.ext ?_ ?_⟩
    · by_contra h1
      have h2 := hsin (hx.trans (by norm_num)) h1
      rw [show 8 * Real.sin (Real.pi * (z.re / 40)) = 0 from congrArg Complex.re h, mul_zero] at h2
      exact h2.false
    · by_contra h1
      have h2 := hsin (hy.trans (by norm_num)) h1
      rw [show 8 * Real.sin (Real.pi * (z.im / 40)) = 0 from congrArg Complex.im h, mul_zero] at h2
      exact h2.false
    · refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      have h1 : ∀ a : ℝ, |8 * Real.sin (Real.pi * (a / 40))| ≤ 4 / 5 * |a| := fun a => by
        have h2 := Real.abs_sin_le_abs (x := Real.pi * (a / 40))
        rw [abs_mul, abs_div, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 40)] at h2
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        nlinarith [Real.pi_le_four, abs_nonneg a]
      linarith [h1 z.re, h1 z.im]
    · rw [Complex.re_ofReal_mul]
      exact hasin (hx.trans (by norm_num))
    · rw [Complex.im_ofReal_mul]
      exact hasin (hy.trans (by norm_num))
  have h1 : IsSquareTimes R (fun z => z) W := by
    refine .of_im continuousOn_id hWc.continuousOn fun z ⟨h0, hx, hy⟩ => ?_
    by_cases h1 : z.im = 0
    · exact .inr ⟨h1, by simp [W, h1],
        hsin (hx.trans (by norm_num)) fun h2 => h0 (Complex.ext h2 h1)⟩
    · exact .inl (hsin (hy.trans (by norm_num)) h1)
  have h2 : IsSquareTimes R W fun z => B (1 / 2 + (1 / 40 : ℝ) * z) := by
    refine ⟨fun z => r (W z), hr.comp hWc.continuousOn fun z hz => ⟨(hW z hz).1, (hW z hz).2.1⟩,
      fun z hz => ?_⟩
    obtain ⟨h2, h3, h4⟩ := hW z hz
    have h5 := hBr _ h2 h3
    rw [h4] at h5
    exact ⟨fun (h6 : r (W z) = 0) => hB0 _ (by rw [h5, h6]; ring), h5⟩
  have h3 : IsSquareTimes R (fun z => B (1 / 2 + (1 / 40 : ℝ) * z)) fun z => B (1 / 2 + z) := by
    have h4 := IsSquareTimes.of_homotopy (U := R)
      (K := fun p => B (1 / 2 + (((1 - p.1) / 40 + p.1 : ℝ) : ℂ) * p.2))
      (hB.comp (by fun_prop) fun p hp => hR _ (hRs _ (by linarith [hp.1.1, hp.1.2])
        (by linarith [hp.1.1, hp.1.2]) _ hp.2)) fun t _ z _ => hB0 _
    simpa using h4
  exact (h1.trans h2).trans h3

private theorem neg_conj_saddleBand_add (w : ℂ) (n : ℤ) :
    -conj (saddleBand (w + n * (2 * Real.pi * Complex.I))) = -conj (saddleBand w) + ⟨0, n⟩ := by
  rw [saddleBand_add]
  refine Complex.ext ?_ ?_ <;> simp [add_comm]

/-- The function is not a square along both bands beside the marked point. -/
private theorem not_isSquareTimes_one {B : ℂ → ℂ}
    (hB : ∀ z ∈ markedPlane, ∀ m n : ℤ, B (z + ⟨m, n⟩) = B z)
    (h : IsSquareTimes {z | z ≠ 0 ∧ |z.re| < 3 / 10 ∧ |z.im| < 3 / 5} (fun z => z)
      fun z => B (1 / 2 + z))
    (h1 : IsSquareTimes {ζ | ζ ≠ 0 ∧ |Real.log ‖ζ‖| < 4} (fun _ => 1)
      fun ζ => B (saddleBand (Complex.log ζ)))
    (h2 : IsSquareTimes {ζ | ζ ≠ 0 ∧ |Real.log ‖ζ‖| < 4} (fun _ => 1)
      fun ζ => B (-conj (saddleBand (Complex.log ζ)))) : False := by
  have hB0 : ∀ z ∈ markedPlane, ∀ n : ℤ, B (z + ⟨0, n⟩) = B z := fun z hz n => by
    simpa using hB z hz 0 n
  obtain ⟨s, hs, hs'⟩ := h
  obtain ⟨u, hu, hu'⟩ := h1
  obtain ⟨v, hv, hv'⟩ := h2
  set R : Set ℂ := {z | z ≠ 0 ∧ |z.re| < 3 / 10 ∧ |z.im| < 3 / 5}
  set A : Set ℂ := {ζ | ζ ≠ 0 ∧ |Real.log ‖ζ‖| < 4}
  let w (y : ℝ) : ℂ := ⟨0, 2 * Real.pi * (y - 1 / 2)⟩
  let z (y : ℝ) : ℂ := ⟨Real.smoothTransition (-2 * Real.cos (2 * Real.pi * (y - 1 / 2))) / 8, y⟩
  have hw : Continuous w := by
    simp only [w, Complex.mk_eq_add_mul_I]
    fun_prop
  have hz : Continuous z := by
    have h1 : Continuous fun y : ℝ =>
        Real.smoothTransition (-2 * Real.cos (2 * Real.pi * (y - 1 / 2))) :=
      Real.smoothTransition.continuous.comp (by fun_prop)
    simp only [z, Complex.mk_eq_add_mul_I]
    fun_prop
  have hwz : ∀ y, saddleBand (w y) = 1 / 2 + z y := fun y => by
    refine Complex.ext ?_ ?_ <;> simp [saddleBand, w, z]
  have hwA : ∀ y, Complex.exp (w y) ∈ A := fun y => ⟨Complex.exp_ne_zero _, by
    simp [w, Complex.norm_exp]⟩
  let I : Set ℝ := Icc (-(1 / 2)) (1 / 2)
  have hzR : ∀ y ∈ I, z y ∈ R := fun y hy => by
    have h3 := Real.smoothTransition.nonneg (-2 * Real.cos (2 * Real.pi * (y - 1 / 2)))
    have h4 := Real.smoothTransition.le_one (-2 * Real.cos (2 * Real.pi * (y - 1 / 2)))
    refine ⟨fun h => ?_, ?_, (abs_le.2 hy).trans_lt (by norm_num)⟩
    · obtain rfl : y = 0 := congrArg Complex.im h
      have h5 : Real.smoothTransition (-2 * Real.cos (2 * Real.pi * (0 - 1 / 2))) / 8 = 0 :=
        congrArg Complex.re h
      rw [show 2 * Real.pi * (0 - 1 / 2) = -Real.pi by ring, Real.cos_neg, Real.cos_pi,
        Real.smoothTransition.one_of_one_le (by norm_num)] at h5
      norm_num at h5
    · refine lt_of_le_of_lt (b := 1 / 8) (abs_le.2 ⟨?_, ?_⟩) (by norm_num) <;> simp only [z] <;>
        linarith
  have key : ∀ {a : ℂ → ℂ}, ContinuousOn a A → ∀ {q ζ : ℝ → ℂ}, ContinuousOn q I → Continuous ζ →
      (∀ y ∈ I, ζ y ∈ R) → (∀ y ∈ I, q y ^ 2 = ζ y) →
      (∀ y ∈ I, a (Complex.exp (w y)) ^ 2 = s (ζ y) ^ 2 * ζ y) →
      s (ζ (1 / 2)) * q (1 / 2) = s (ζ (-(1 / 2))) * q (-(1 / 2)) := by
    intro a ha q ζ hq hζ hζR hqζ haζ
    have h3 : Complex.exp (w (1 / 2)) = 1 := by
      have h4 : w (1 / 2) = 0 := Complex.ext rfl (by simp [w])
      rw [h4, Complex.exp_zero]
    have h4 : Complex.exp (w (-(1 / 2))) = 1 := by
      have h5 : w (-(1 / 2)) = -(2 * Real.pi * Complex.I) :=
        Complex.ext (by simp [w]) (by simp [w]; ring)
      rw [h5, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
    have h5 := isPreconnected_Icc.eq_or_eq_neg_of_sq_eq (S := I)
      (f := fun y => a (Complex.exp (w y))) (g := fun y => s (ζ y) * q y)
      (ha.comp (Complex.continuous_exp.comp hw).continuousOn fun y _ => hwA y)
      ((hs.comp hζ.continuousOn hζR).mul hq) (fun y hy => by
        simp only [Pi.pow_apply, mul_pow]
        rw [haζ y hy, hqζ y hy]) fun {y} hy => mul_ne_zero (hs' _ (hζR y hy)).1 fun h =>
          (hζR y hy).1 (by rw [← hqζ y hy, h]; ring)
    have h6 : (1 / 2 : ℝ) ∈ I := ⟨by norm_num, le_rfl⟩
    have h7 : (-(1 / 2) : ℝ) ∈ I := ⟨le_rfl, by norm_num⟩
    rcases h5 with h5 | h5
    · have h8 := h5 h6
      have h9 := h5 h7
      simp only [h3, h4] at h8 h9
      exact h8.symm.trans h9
    · have h8 := h5 h6
      have h9 := h5 h7
      simp only [h3, h4, Pi.neg_apply] at h8 h9
      exact neg_injective (h8.symm.trans h9)
  -- the ends of the two bands
  have hz0 : ∀ y, Real.cos (2 * Real.pi * (y - 1 / 2)) = 1 → (z y).re = 0 := fun y h => by
    simp only [z]
    rw [h, Real.smoothTransition.zero_of_nonpos (by norm_num), zero_div]
  have hz1 : z (1 / 2) = Complex.I / 2 :=
    Complex.ext ((hz0 _ (by simp)).trans (by simp)) (by simp [z])
  have hz2 : z (-(1 / 2)) = -(Complex.I / 2) := by
    refine Complex.ext ((hz0 _ ?_).trans (by simp)) (by simp [z])
    rw [show 2 * Real.pi * (-(1 / 2) - 1 / 2) = -(2 * Real.pi) by ring, Real.cos_neg,
      Real.cos_two_pi]
  have hzs : ∀ y ∈ I, z y ∈ Complex.slitPlane ∧ conj (z y) ∈ Complex.slitPlane := fun y hy => by
    simp only [Complex.mem_slitPlane_iff, Complex.conj_re, Complex.conj_im, neg_ne_zero, and_self]
    rcases eq_or_ne (z y).im 0 with h | h
    · refine .inl (lt_of_le_of_ne (div_nonneg (Real.smoothTransition.nonneg _) (by norm_num))
        fun h' => (hzR y hy).1 (Complex.ext h'.symm h))
    · exact .inr h
  have hsq : ∀ ζ : ℂ, ζ ≠ 0 → Complex.exp (Complex.log ζ / 2) ^ 2 = ζ := fun ζ h => by
    rw [← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, Complex.exp_log h]
  have hzc : ∀ y ∈ I, -conj (z y) ∈ R := fun y hy => by
    obtain ⟨h1, h2, h3⟩ := hzR y hy
    exact ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
  have hlog : ∀ y, |(w y).re| < 4 := fun y => by simp [w]
  have k1 := key hu (q := fun y => Complex.exp (Complex.log (z y) / 2)) (ζ := z)
    ((hz.continuousOn.clog fun y hy => (hzs y hy).1).div_const 2).cexp hz hzR
    (fun y hy => hsq _ (hzR y hy).1) fun y hy => by
      have h3 := (hu' _ (hwA y)).2
      simp only [mul_one] at h3
      rw [← h3, apply_log_exp hB0 saddleBand_add (fun w hw => saddleBand_mem hw) (hlog y), hwz]
      exact (hs' _ (hzR y hy)).2
  have k2 := key hv (q := fun y => Complex.I * Complex.exp (Complex.log (conj (z y)) / 2))
    (ζ := fun y => -conj (z y)) (continuousOn_const.mul
      (((by fun_prop : Continuous fun y => conj (z y)).continuousOn.clog fun y hy =>
        (hzs y hy).2).div_const 2).cexp) (by fun_prop) hzc (fun y hy => by
      rw [mul_pow, Complex.I_sq, hsq _ (by simpa using (hzR y hy).1), neg_one_mul]) fun y hy => by
      have h3 := (hv' _ (hwA y)).2
      simp only [mul_one] at h3
      rw [← h3, apply_log_exp (c := fun w => -conj (saddleBand w)) hB0 neg_conj_saddleBand_add
        (fun w hw => neg_conj_mem_markedPlane (saddleBand_mem hw)) (hlog y), ← hB _
        (neg_conj_mem_markedPlane (saddleBand_mem (hlog y))) 1 0, hwz]
      refine (congrArg B (Complex.ext ?_ ?_)).trans (hs' _ (hzc y hy)).2 <;> simp
      ring
  -- the two roots of the coordinate would agree
  have hI : conj (Complex.I / 2) = -(Complex.I / 2) := by
    rw [map_div₀, Complex.conj_I, map_ofNat, neg_div]
  rw [hz1, hz2] at k1
  simp only [hz1, hz2, map_neg, hI, neg_neg] at k2
  have hP := hzR (1 / 2) ⟨by norm_num, le_rfl⟩
  rw [hz1] at hP
  have h3 := hsq _ hP.1
  have h4 := hsq _ (neg_ne_zero.2 hP.1)
  set α := Complex.exp (Complex.log (Complex.I / 2) / 2)
  set β := Complex.exp (Complex.log (-(Complex.I / 2)) / 2)
  have h5 : s (Complex.I / 2) * β = s (-(Complex.I / 2)) * α :=
    mul_left_cancel₀ Complex.I_ne_zero (by linear_combination k2)
  have h6 : s (Complex.I / 2) * Complex.I = 0 := by
    linear_combination α * k1 - β * h5 - s (Complex.I / 2) * h3 + s (Complex.I / 2) * h4
  exact mul_ne_zero (hs' _ hP).1 Complex.I_ne_zero h6

/-- **One of two bands beside a marked point has odd degree.**  Let `p` be coordinates of a torus
with a hole and two marked points, and let `b` be a function without zeros which is a square times
the coordinate around the first of these points.  Then `b` is a square times the coordinate along
the band on the right of this point, or along the one on its left. -/
theorem isSquareTimes_saddleBand {S : Type} [TopologicalSpace S] {b : S → ℂ} (hb : Continuous b)
    (hb0 : ∀ s, b s ≠ 0) {p : ℂ → S} (hp : ContinuousOn p markedPlane)
    (hp1 : ∀ z ∈ markedPlane, ∀ m n : ℤ, p (z + ⟨m, n⟩) = p z)
    {r : ℂ → ℂ} (hr : ContinuousOn r {w | w ≠ 0 ∧ ‖w‖ < 1})
    (hbr : ∀ w, w ≠ 0 → ‖w‖ < 1 → b (p (1 / 2 + sineDisc w)) = r w ^ 2 * w) :
    IsSquareTimes {ζ | ζ ≠ 0 ∧ |Real.log ‖ζ‖| < 4} (fun ζ => ζ)
        (fun ζ => b (p (saddleBand (Complex.log ζ)))) ∨
      IsSquareTimes {ζ | ζ ≠ 0 ∧ |Real.log ‖ζ‖| < 4} (fun ζ => ζ)
        (fun ζ => b (p (-conj (saddleBand (Complex.log ζ))))) := by
  let B (z : ℂ) : ℂ := b (p z)
  have hB : ContinuousOn B markedPlane := hb.comp_continuousOn hp
  have hB0 : ∀ z ∈ markedPlane, ∀ n : ℤ, B (z + ⟨0, n⟩) = B z := fun z hz n => by
    simpa using congrArg b (hp1 z hz 0 n)
  have hc : Continuous saddleBand := by
    have h1 : Continuous fun w : ℂ => Real.smoothTransition (-2 * Real.cos w.im) :=
      Real.smoothTransition.continuous.comp (by fun_prop)
    unfold saddleBand
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  have h1 := continuousOn_band hB hB0 hc saddleBand_add fun w hw => saddleBand_mem hw
  have h2 := continuousOn_band (c := fun w => -conj (saddleBand w)) hB hB0 (by fun_prop)
    neg_conj_saddleBand_add fun w hw => neg_conj_mem_markedPlane (saddleBand_mem hw)
  rcases isSquareTimes_one_or_id (by norm_num) h1 fun _ _ _ => hb0 _ with h3 | h3
  · rcases isSquareTimes_one_or_id (by norm_num) h2 fun _ _ _ => hb0 _ with h4 | h4
    · exact (not_isSquareTimes_one (fun z hz m n => congrArg b (hp1 z hz m n))
        (isSquareTimes_marked hB (fun _ => hb0 _) hr hbr) h3 h4).elim
    · exact .inr h4
  · exact .inl h3

end FurtherProofs.PropertyP
