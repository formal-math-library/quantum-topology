/-
The gaps next to the start of the segment of a one bridge braid.
-/
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Strip

/-!
# The gaps next to the start of the segment

The segment meets the meridian of the feet next to its start only at multiples of the period, so
the places within `nearPlace w` of `0` meet no strand, and neither do those below half the first
crossing `q` with `q a ≡ 1` modulo `n` for `n` turns.

## Main results

* `isStrip_push`: the strip along the whole segment, from one side of the start to the other.
* `isStrip_behind`, `isStrip_ahead`: the strips of the two loops.
-/

open Set Manifold3 Manifold3.TunnelOne

noncomputable section

namespace FloerLinks.Greene.SolidTorusBraid

variable {w : ℕ} {a : ℤ} {n : ℕ}

/-- The angle of the lower ends of the loops, just past a foot away from the rim. -/
def lowAngle : ℝ := seamAngle + 1 / 8

/-- Numerical bounds on the angle beside the feet. -/
theorem lowAngle_bounds : 1 / 2 < lowAngle ∧ lowAngle < Real.pi - 3 / 8 := by
  obtain ⟨h1, h2⟩ := seamAngle_bounds
  unfold lowAngle
  constructor <;> linarith

/-- The angle beside the feet is past the seam. -/
theorem cos_lowAngle_lt : Real.cos lowAngle < seamCos := by
  obtain ⟨h1, -⟩ := seamAngle_bounds
  obtain ⟨-, l2⟩ := lowAngle_bounds
  rw [← cos_seamAngle]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith)
    (by unfold lowAngle; linarith)

/-- Angles past the seam have radius below the hole. -/
theorem meridRadius_lt_lowEnd {b : ℝ} (h : Real.cos b < seamCos) : meridRadius b < lowEnd := by
  have hm : 0 < meridHalf := lt_trans (by norm_num) meridHalf_bounds.1
  rw [seamCos, lt_sub_iff_add_lt, lt_div_iff₀ hm] at h
  unfold meridRadius
  linarith

/-- The point beside the feet is below the hole. -/
theorem meridRadius_lowAngle : meridRadius (-lowAngle) < lowEnd :=
  meridRadius_lt_lowEnd (by rw [Real.cos_neg]; exact cos_lowAngle_lt)

/-- A numerical bound on the cosine of a half. -/
theorem cos_half : 7 / 8 ≤ Real.cos (1 / 2) := by
  have := Real.one_sub_sq_div_two_le_cos (x := (1 / 2 : ℝ))
  linarith

/-- The angle one half is above the hole. -/
theorem highEnd_lt_meridRadius_half : highEnd < meridRadius (-(1 / 2)) :=
  (one_lt_outerRadius (by rw [Real.cos_neg]; exact cos_half) 0).1

/-- A place within this distance of `0` is next to it. -/
def nearPlace (w : ℕ) : ℝ := 1 / (4 * ((w : ℝ) + 1))

/-- The place half way to the first crossing ahead. -/
def aheadPlace (w n q : ℕ) : ℝ := (1 / n - q / (2 * n * ((w : ℝ) + 1))) / 2

/-- Within a turn after the start the angle is above the one reached ahead of it. -/
theorem neg_quarter_le_turnAngle (hw : 0 < w) (hn : 0 < n) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    -(1 / 4) ≤ turnAngle (endPlace w a n) p := by
  obtain ⟨hδ0, -⟩ := endPlace_mem (a := a) hw hn
  obtain ⟨s1, -⟩ := seamAngle_bounds
  rw [turnAngle, Int.fract_eq_self.2 ⟨h0.le, h1⟩, Int.floor_eq_zero_iff.2 ⟨h0.le, h1⟩]
  push_cast
  rcases lt_trichotomy p (endPlace w a n) with h | h | h
  · rw [(bandAngle_lower h0 h).1]
    linarith [(abs_le.1 (bandAngle_lower h0 h).2).1]
  · rw [h, bandAngle_self hδ0.ne']; linarith
  · obtain ⟨e, he⟩ := bandAngle_upper hδ0 h h1
    rw [e]; linarith [(abs_le.1 he).1, Real.pi_gt_three]

/-- The nearby place is inside one period. -/
theorem nearPlace_bounds (hw : 0 < w) : 0 < nearPlace w ∧ nearPlace w < 1 := by
  have h1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  refine ⟨by unfold nearPlace; positivity, ?_⟩
  rw [nearPlace, div_lt_one (by positivity)]
  linarith

/-- The value of a crossing from its whole numbers. -/
theorem mul_braidSlope_add (hn : 0 < n) (d m : ℤ) :
    (d : ℝ) * braidSlope w a n + m =
      ((d * a + m * n : ℤ) : ℝ) / n - d * (1 / (2 * n * ((w : ℝ) + 1))) := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [braidSlope]
  push_cast
  field_simp
  ring

/-- No strand comes within `nearPlace w` of the start. -/
theorem eq_zero_of_abs_le (hn : 0 < n) (hnw : n ≤ w) (hco : IsCoprime a (n : ℤ)) {d m : ℤ}
    (hd : d.natAbs ≤ w) (hv : |(d : ℝ) * braidSlope w a n + m| ≤ nearPlace w) :
    (d : ℝ) * braidSlope w a n + m = 0 := by
  rw [mul_braidSlope_add hn] at hv ⊢
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnw' : (n : ℝ) ≤ w := by exact_mod_cast hnw
  set E := 1 / (2 * (n : ℝ) * (w + 1)) with hE
  have hE0 : 0 < E := by positivity
  have hnE : (n : ℝ) * E = 2 * nearPlace w := by
    rw [hE, nearPlace]; field_simp; ring
  have hdw : |(d : ℝ)| ≤ w := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast hd
  have hwE : (w : ℝ) * E + nearPlace w < 1 / n := by
    rw [hE, nearPlace, mul_one_div, div_add_div _ _ (by positivity) (by positivity),
      div_lt_div_iff₀ (by positivity) hn']
    nlinarith [mul_lt_mul_of_pos_left (show 2 * (w : ℝ) + n < 4 * ((w : ℝ) + 1) by linarith)
      (show (0 : ℝ) < 2 * n * (w + 1) by positivity)]
  set K := d * a + m * (n : ℤ) with hKdef
  by_cases hK : K = 0
  · obtain ⟨j, hj⟩ : (n : ℤ) ∣ d :=
      hco.symm.dvd_of_dvd_mul_right ⟨-m, by linear_combination hK⟩
    rw [hK, Int.cast_zero, zero_div, zero_sub, abs_neg, abs_mul, abs_of_pos hE0] at hv
    have hj0 : j = 0 := by
      by_contra h0
      have h1 : (1 : ℝ) ≤ |(j : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
      rw [hj, Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos hn'] at hv
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_pos hn' hE0).le,
        (nearPlace_bounds (hn.trans_le hnw)).1]
    rw [hK, hj, hj0]
    simp
  · exfalso
    have h1 : (1 : ℝ) / n ≤ |(K : ℝ) / n| := by
      rw [abs_div, abs_of_pos hn', div_le_div_iff_of_pos_right hn', ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hK
    have h2 : |(K : ℝ) / n| ≤ |(K : ℝ) / n - d * E| + |(d : ℝ) * E| := by
      simpa using abs_add_le ((K : ℝ) / n - d * E) (d * E)
    have h3 : |(d : ℝ) * E| ≤ w * E := by
      rw [abs_mul, abs_of_pos hE0]; exact mul_le_mul_of_nonneg_right hdw hE0.le
    linarith

/-- The gap behind the start. -/
theorem isGap_behind (hn : 0 < n) (hnw : n ≤ w) (hco : IsCoprime a (n : ℤ)) {L : ℕ}
    (hL : L ≤ w) : IsGap w a n L (-nearPlace w) (-lowAngle) := by
  have hw := hn.trans_le hnw
  obtain ⟨hμ, hμ1⟩ := nearPlace_bounds hw
  refine ⟨by linarith, fun d m hd hdw hv => eq_zero_of_abs_le hn hnw hco (by omega) ?_,
    Or.inl ⟨?_, by unfold lowAngle; linarith⟩, Or.inl meridRadius_lowAngle⟩
  · rw [abs_le]
    rcases mem_uIcc.1 hv with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> constructor <;> linarith
  · obtain ⟨hδ0, -⟩ := endPlace_mem (a := a) hw hn
    obtain ⟨hf, -⟩ := fract_mul_braidSlope (a := a) hn hw (le_refl w)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hnw' : (n : ℝ) ≤ w := by exact_mod_cast hnw
    have hδ : endPlace w a n < 1 - nearPlace w := by
      have h1 : (residue a n w : ℝ) / n ≤ 1 :=
        (div_le_one hn').2 (by exact_mod_cast (residue_mem hn a w).2)
      have h2 : nearPlace w < (w : ℝ) / (2 * n * (w + 1)) := by
        rw [nearPlace, div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      rw [endPlace, hf]
      linarith
    have hI : (1 - nearPlace w) ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [show -nearPlace w = 1 - nearPlace w + ((-1 : ℤ) : ℝ) by push_cast; ring, turnAngle_add_int,
      turnAngle, Int.fract_eq_self.2 hI, Int.floor_eq_zero_iff.2 hI]
    obtain ⟨e, he⟩ := bandAngle_upper hδ0 hδ (by linarith)
    rw [e]
    push_cast
    linarith [(abs_le.1 he).2, lowAngle_bounds.2]

/-- A gap ahead of the start ends near the rim. -/
theorem isGap_front (hw : 0 < w) (hn : 0 < n) {L : ℕ} {u : ℝ} (h0 : 0 < u) (h1 : u < 1)
    (hfree : ∀ d m : ℤ, -(L : ℤ) < d → d ≤ w → d * braidSlope w a n + m ∈ Icc 0 u →
      d * braidSlope w a n + m = 0) : IsGap w a n L u (-(1 / 2)) :=
  ⟨h0.ne', fun d m hd hdw hv => hfree d m hd hdw (uIcc_of_le h0.le ▸ hv),
    Or.inr ⟨by linarith [seamAngle_bounds.1],
      le_trans (by norm_num) (neg_quarter_le_turnAngle hw hn h0 h1)⟩,
    Or.inr highEnd_lt_meridRadius_half⟩

/-- The strip along the whole segment. -/
theorem isStrip_push (hn : 0 < n) (hnw : n ≤ w) (hco : IsCoprime a (n : ℤ)) :
    IsStrip w a n (-nearPlace w) (nearPlace w) w (-lowAngle) (-(1 / 2)) := by
  have hw := hn.trans_le hnw
  obtain ⟨hμ, hμ1⟩ := nearPlace_bounds hw
  refine ⟨hw, hn, hw, le_rfl, isGap_behind hn hnw hco le_rfl,
    isGap_front hw hn hμ hμ1 fun d m hd hdw hv => eq_zero_of_abs_le hn hnw hco (by omega) ?_,
    ⟨0, by simp⟩⟩
  rw [abs_le]
  exact ⟨by linarith [hv.1], hv.2⟩

/-- The strip behind the start. -/
theorem isStrip_behind (hn : 0 < n) (hnw : n < w) (hco : IsCoprime a (n : ℤ)) :
    IsStrip w a n (-nearPlace w) (-nearPlace w) (w - n) (-lowAngle) (-lowAngle) := by
  have hgap := isGap_behind hn hnw.le hco (Nat.sub_le w n)
  refine ⟨hn.trans hnw, hn, by omega, Nat.sub_le w n, hgap, hgap, -a, ?_⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Nat.cast_sub hnw.le, nearPlace, braidSlope]
  push_cast
  field_simp
  ring

/-- The strip ahead of the start, up to the first crossing `q` with `q a ≡ 1`. -/
theorem isStrip_ahead (hn : 0 < n) (hnw : n ≤ w) (hco : IsCoprime a (n : ℤ)) {q : ℕ}
    (hq : q < w) (hwq : w ≤ q + n) (hqa : (n : ℤ) ∣ q * a - 1) :
    IsStrip w a n (aheadPlace w n q) (aheadPlace w n q) (w - q) (-(1 / 2)) (-(1 / 2)) := by
  have hw := hn.trans_le hnw
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnw' : (n : ℝ) ≤ w := by exact_mod_cast hnw
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hqw : (q : ℝ) ≤ w := by exact_mod_cast hq.le
  set E := 1 / (2 * (n : ℝ) * (w + 1)) with hE
  have hE0 : 0 < E := by positivity
  have hv : aheadPlace w n q = (1 / n - q * E) / 2 := by rw [aheadPlace, hE, mul_one_div]
  have hqE : (q : ℝ) * E < 1 / n := by
    rw [hE, mul_one_div, div_lt_div_iff₀ (by positivity) hn']; nlinarith
  have hwE : (w : ℝ) * E < 1 / n / 2 := by
    rw [hE, mul_one_div, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hnE : (n : ℝ) * E < 1 / n := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right hnw' hE0.le) (hwE.trans (by linarith [one_div_pos.2 hn']))
  have hpos : 0 < aheadPlace w n q := by rw [hv]; linarith
  have h1n : (1 : ℝ) / n ≤ 1 := (div_le_one hn').2 hn1
  have hlt : aheadPlace w n q < 1 := by
    have : 0 ≤ (q : ℝ) * E := by positivity
    rw [hv]; linarith
  have hgap : IsGap w a n (w - q) (aheadPlace w n q) (-(1 / 2)) := by
    refine isGap_front hw hn hpos hlt fun d m hd hdw hI => ?_
    rw [hv, mul_braidSlope_add hn, ← hE] at hI
    rw [mul_braidSlope_add hn, ← hE]
    obtain ⟨i0, i1⟩ := hI
    set K := d * a + m * (n : ℤ) with hKdef
    have hdR : (d : ℝ) ≤ w := by exact_mod_cast hdw
    have hdn : -(n : ℝ) < d := by
      have : -(n : ℤ) < d := by omega
      exact_mod_cast this
    have hdE := mul_le_mul_of_nonneg_right hdR hE0.le
    have hdE' := mul_lt_mul_of_pos_right hdn hE0
    rcases lt_trichotomy K 0 with hK | hK | hK
    · exfalso
      have : (K : ℝ) / n ≤ -(1 / n) := by
        rw [← neg_div, div_le_div_iff_of_pos_right hn']
        exact_mod_cast (show K ≤ -1 by omega)
      linarith
    · obtain ⟨j, hj⟩ : (n : ℤ) ∣ d :=
        hco.symm.dvd_of_dvd_mul_right ⟨-m, by linear_combination hK⟩
      have hj0 : 0 ≤ j := by
        by_contra hneg
        have : (n : ℤ) * j ≤ (n : ℤ) * (-1) :=
          mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      have : (0 : ℝ) ≤ (d : ℝ) := by
        rw [hj]; exact_mod_cast mul_nonneg (Int.natCast_nonneg n) hj0
      rw [hK, Int.cast_zero, zero_div] at i0 ⊢
      linarith [mul_nonneg this hE0.le]
    · exfalso
      have : 1 / (n : ℝ) ≤ (K : ℝ) / n :=
        (div_le_div_iff_of_pos_right hn').2 (by exact_mod_cast hK)
      have : (0 : ℝ) ≤ (q : ℝ) * E := by positivity
      linarith
  obtain ⟨t, ht⟩ := hqa
  refine ⟨hw, hn, by omega, Nat.sub_le w q, hgap, hgap, -t, ?_⟩
  have htR : (q : ℝ) * a - 1 = n * t := by exact_mod_cast ht
  rw [Nat.cast_sub hq.le, hv, hE, braidSlope]
  push_cast
  field_simp
  linear_combination -(4 * ((w : ℝ) + 1)) * htR

end FloerLinks.Greene.SolidTorusBraid

end
