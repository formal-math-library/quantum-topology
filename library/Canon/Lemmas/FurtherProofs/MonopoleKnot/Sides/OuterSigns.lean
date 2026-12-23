/-
The signs on the edge of a rounded cut, by their height.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Signs on a rounded edge

A closure that is cut open along its surface is cut again along the annuli round the auxiliary
surface.  The new edge is rounded.  On it the sign is a function of the height `h` and of the angle
`θ` of the map to the circle, where `h = cos r - cos θ`.  For a narrow cut the sign changes twice on
the half where `sin θ` is not positive, and once on the other half.

## Main results

* `MonopoleKnot.Sides.exists_edge_signs`
-/

open Set

namespace FurtherProofs.MonopoleKnot.Sides

/-- A function that stays negative once it is not positive has one zero. -/
private theorem exists_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (ha : 0 < f a) (hb : f b < 0)
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → f x ≤ 0 → f y < 0) :
    ∃ z ∈ Ioo a b, ∀ x ∈ Icc a b, (0 < f x ↔ x < z) ∧ (f x = 0 ↔ x = z) := by
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hab hf ⟨hb.le, ha.le⟩
  have hz1 : ∀ x ∈ Icc a b, x < z → 0 < f x := fun x hx hxz =>
    not_le.1 fun h1 => (h x hx z hz hxz h1).ne hz0
  have hz2 : ∀ x ∈ Icc a b, z < x → f x < 0 := fun x hx hxz => h z hz x hx hxz hz0.le
  refine ⟨z, ⟨hz.1.lt_of_ne fun e => ha.ne' (e ▸ hz0), hz.2.lt_of_ne fun e => hb.ne (e ▸ hz0)⟩,
    fun x hx => ⟨⟨fun h1 => ?_, hz1 x hx⟩, fun h1 => ?_, fun e => e ▸ hz0⟩⟩
  · by_contra! h2
    rcases h2.eq_or_lt with rfl | h2
    exacts [h1.ne' hz0, (hz2 x hx h2).not_gt h1]
  · rcases lt_trichotomy x z with h2 | h2 | h2
    exacts [absurd h1 (hz1 x hx h2).ne', h2, absurd h1 (hz2 x hx h2).ne]

/-- A polynomial that has the signs of the difference of the squares of two terms with the sum that
gives the sign on the edge. -/
private def edgePoly (C c w h : ℝ) : ℝ :=
  4 * w * C ^ 2 * h ^ 2 * (1 - (c - h) ^ 2) - (4 * h - w) * (w * C - h ^ 2) ^ 2

variable {C c w : ℝ}

/-- The polynomial is continuous. -/
private theorem continuous_edgePoly : Continuous (edgePoly C c w) := by
  unfold edgePoly
  fun_prop

/-- For the smallest heights the polynomial falls. -/
private theorem edgePoly_low (hC : 0 < C) (hc : c ∈ Ioo (0 : ℝ) 1) (hw : 0 < w)
    (h1 : w * (6 * C + 4) < 4 * C * c ^ 2) {x y : ℝ} (hx : x ∈ Icc (w / 4) (w / 2))
    (hy : y ∈ Icc (w / 4) (w / 2)) (hxy : x < y) : edgePoly C c w y < edgePoly C c w x := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hwC : 0 < w * C := mul_pos hw hC
  have h2 : (1 - c ^ 2) * (x + y) + 2 * c * (x ^ 2 + x * y + y ^ 2) -
      (x + y) * (x ^ 2 + y ^ 2) ≤ (1 - c ^ 2) * w + 3 / 2 * c * w ^ 2 := by
    have h3 : x ^ 2 + x * y + y ^ 2 ≤ 3 / 4 * w ^ 2 := by nlinarith
    have h4 : (1 - c ^ 2) * (x + y) ≤ (1 - c ^ 2) * w :=
      mul_le_mul_of_nonneg_left (by linarith) (by nlinarith [hc.1, hc.2])
    have h5 : 2 * c * (x ^ 2 + x * y + y ^ 2) ≤ 2 * c * (3 / 4 * w ^ 2) :=
      mul_le_mul_of_nonneg_left h3 (by linarith [hc.1])
    have h6 : 0 ≤ (x + y) * (x ^ 2 + y ^ 2) := by positivity
    linarith
  have h3 : 4 * w ^ 2 * C ^ 2 - 4 * w ^ 3 * C ≤ 4 * (w * C - y ^ 2) ^ 2 -
      (4 * x - w) * ((x + y) * (2 * (w * C) - x ^ 2 - y ^ 2)) := by
    have h4 : 4 * w ^ 2 * C ^ 2 - 2 * w ^ 3 * C ≤ 4 * (w * C - y ^ 2) ^ 2 := by
      have : y ^ 2 ≤ w ^ 2 / 4 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this hwC.le, sq_nonneg (y ^ 2)]
    have h5 : (x + y) * (2 * (w * C) - x ^ 2 - y ^ 2) ≤ w * (2 * (w * C)) := by
      have h6 : (x + y) * (2 * (w * C)) ≤ w * (2 * (w * C)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h7 : 0 ≤ (x + y) * (x ^ 2 + y ^ 2) := by positivity
      linarith
    have h6 : (4 * x - w) * ((x + y) * (2 * (w * C) - x ^ 2 - y ^ 2)) ≤
        (4 * x - w) * (w * (2 * (w * C))) := mul_le_mul_of_nonneg_left h5 (by linarith)
    have h7 : (4 * x - w) * (w * (2 * (w * C))) ≤ w * (w * (2 * (w * C))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have h4 : edgePoly C c w y - edgePoly C c w x = (y - x) * (4 * w * C ^ 2 *
      ((1 - c ^ 2) * (x + y) + 2 * c * (x ^ 2 + x * y + y ^ 2) - (x + y) * (x ^ 2 + y ^ 2)) -
      (4 * (w * C - y ^ 2) ^ 2 - (4 * x - w) * ((x + y) * (2 * (w * C) - x ^ 2 - y ^ 2)))) := by
    unfold edgePoly
    ring
  have h5 : 4 * w * C ^ 2 * ((1 - c ^ 2) * w + 3 / 2 * c * w ^ 2) -
      (4 * w ^ 2 * C ^ 2 - 4 * w ^ 3 * C) < 0 := by
    have h6 : 6 * C * c * w + 4 * w < 4 * C * c ^ 2 := by nlinarith [hc.1, hc.2, mul_pos hw hC]
    have h7 : 4 * w * C ^ 2 * ((1 - c ^ 2) * w + 3 / 2 * c * w ^ 2) -
        (4 * w ^ 2 * C ^ 2 - 4 * w ^ 3 * C) =
          w ^ 2 * C * (6 * C * c * w + 4 * w - 4 * C * c ^ 2) := by ring
    rw [h7]
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have h6 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * w * C ^ 2 by positivity)
  refine sub_neg.1 (h4 ▸ mul_neg_of_pos_of_neg (sub_pos.2 hxy) ?_)
  linarith

/-- Up to the height `√(w C)` the polynomial then changes its sign from minus to plus. -/
private theorem edgePoly_middle (hC : 0 < C) (hc : c ∈ Ioo (0 : ℝ) 1) (hw : 0 < w)
    (h1 : w * C ≤ c ^ 2) {x y : ℝ} (hx : w / 2 ≤ x) (hxy : x < y) (hy : y ^ 2 ≤ w * C)
    (h2 : 0 ≤ edgePoly C c w x) : 0 < edgePoly C c w y := by
  have hx0 : 0 < x := by linarith
  have hyc : y ≤ c := abs_le_of_sq_le_sq' (hy.trans h1) hc.1.le |>.2
  have h3 : (4 * y - w) * x ^ 2 ≤ (4 * x - w) * y ^ 2 := by
    have : 0 ≤ (y - x) * (y * (2 * x - w) + x * (2 * y - w)) :=
      mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg hx0.le (by linarith)))
    linarith
  have h4 : (w * C - y ^ 2) ^ 2 ≤ (w * C - x ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by nlinarith) 2
  have h5 : 1 - (c - x) ^ 2 < 1 - (c - y) ^ 2 := by nlinarith
  have h6 : (4 * y - w) * x ^ 2 * (w * C - y ^ 2) ^ 2 ≤ (4 * x - w) * y ^ 2 * (w * C - x ^ 2) ^ 2 :=
    mul_le_mul h3 h4 (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
  have h7 : y ^ 2 * ((4 * x - w) * (w * C - x ^ 2) ^ 2) ≤
      y ^ 2 * (4 * w * C ^ 2 * x ^ 2 * (1 - (c - x) ^ 2)) :=
    mul_le_mul_of_nonneg_left (sub_nonneg.1 h2) (sq_nonneg _)
  have h8 : 4 * w * C ^ 2 * x ^ 2 * y ^ 2 * (1 - (c - x) ^ 2) <
      4 * w * C ^ 2 * x ^ 2 * y ^ 2 * (1 - (c - y) ^ 2) :=
    mul_lt_mul_of_pos_left h5 (by have := hx0.trans hxy; positivity)
  refine pos_of_mul_pos_right (a := x ^ 2) ?_ (sq_nonneg _)
  unfold edgePoly
  linarith

/-- Above this height it changes its sign from plus to minus. -/
private theorem edgePoly_high (hC : 0 < C) (hc : c ∈ Ioo (0 : ℝ) 1) (hw : 0 < w)
    {x y : ℝ} (hx : 0 < x) (hxw : w / 4 ≤ x) (hxC : w * C ≤ x ^ 2) (hxy : x < y)
    (h2 : edgePoly C c w x ≤ 0) : edgePoly C c w y < 0 := by
  have hy : 0 < y := hx.trans hxy
  have h3 : (1 - (c - y) ^ 2) * x ^ 2 < (1 - (c - x) ^ 2) * y ^ 2 := by
    have : 0 < (y - x) * ((1 - c ^ 2) * (x + y) + 2 * c * (x * y)) :=
      mul_pos (by linarith) (add_pos (mul_pos (by nlinarith [hc.1, hc.2]) (by linarith))
        (mul_pos (by linarith [hc.1]) (mul_pos hx hy)))
    linarith
  have h4 : (x ^ 2 - w * C) * y ^ 2 ≤ (y ^ 2 - w * C) * x ^ 2 := by
    have : 0 ≤ w * C * (y ^ 2 - x ^ 2) := mul_nonneg (by positivity) (by nlinarith)
    linarith
  have h5 : ((x ^ 2 - w * C) * y ^ 2) ^ 2 ≤ ((y ^ 2 - w * C) * x ^ 2) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) (sq_nonneg _)) h4 2
  have h6 : (4 * x - w) * ((x ^ 2 - w * C) * y ^ 2) ^ 2 ≤
      (4 * y - w) * ((y ^ 2 - w * C) * x ^ 2) ^ 2 :=
    mul_le_mul (by linarith) h5 (sq_nonneg _) (by linarith)
  have h7 : 4 * w * C ^ 2 * x ^ 2 * y ^ 2 * ((1 - (c - y) ^ 2) * x ^ 2) <
      4 * w * C ^ 2 * x ^ 2 * y ^ 2 * ((1 - (c - x) ^ 2) * y ^ 2) :=
    mul_lt_mul_of_pos_left h3 (by positivity)
  have h8 : y ^ 4 * (4 * w * C ^ 2 * x ^ 2 * (1 - (c - x) ^ 2)) ≤
      y ^ 4 * ((4 * x - w) * (w * C - x ^ 2) ^ 2) :=
    mul_le_mul_of_nonneg_left (sub_nonpos.1 h2) (by positivity)
  refine neg_of_mul_neg_right (a := x ^ 4) ?_ (by positivity)
  unfold edgePoly
  linarith

/-- The polynomial has three zeros. -/
private theorem exists_three_zeros (hC : 0 < C) (hc : c ∈ Ioo (0 : ℝ) 1) : ∃ ε > 0, ∀ w ∈ Ioo 0 ε,
    ∃ x₀ x₁ x₂, w / 4 < x₀ ∧ x₀ < x₁ ∧ x₁ ^ 2 < w * C ∧ w * C < x₂ ^ 2 ∧ x₁ < x₂ ∧ x₂ < 1 + c ∧
      (∀ h ≥ w / 4, h ^ 2 ≤ w * C → (0 < edgePoly C c w h ↔ h < x₀ ∨ x₁ < h) ∧
        (edgePoly C c w h = 0 ↔ h = x₀ ∨ h = x₁)) ∧
      ∀ h ≤ 1 + c, 0 < h → w * C ≤ h ^ 2 → (edgePoly C c w h < 0 ↔ x₂ < h) ∧
        (edgePoly C c w h = 0 ↔ h = x₂) := by
  have hc0 := hc.1
  have hc1 := hc.2
  refine ⟨min (min c (C * c ^ 2 / 2)) (min (c ^ 2 / C) (4 * C * c ^ 2 / (6 * C + 4))),
    by positivity, fun w ⟨hw, hwε⟩ => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ : (w < c ∧ w < C * c ^ 2 / 2) ∧ w < c ^ 2 / C ∧
      w < 4 * C * c ^ 2 / (6 * C + 4) := by simpa only [lt_min_iff] using hwε
  rw [lt_div_iff₀ hC] at h3
  rw [lt_div_iff₀ (by positivity)] at h4
  obtain ⟨T, hT, hTw⟩ : ∃ T > 0, T ^ 2 = w * C :=
    ⟨√(w * C), by positivity, Real.sq_sqrt (by positivity)⟩
  have hTc : T < c := lt_of_pow_lt_pow_left₀ 2 hc0.le (by rwa [hTw])
  have hwT : w / 2 < T := by
    have h5 := mul_pos hC (show 0 < 1 - c ^ 2 / 2 by nlinarith)
    refine lt_of_pow_lt_pow_left₀ 2 hT.le ?_
    rw [hTw]
    nlinarith
  have hneg : edgePoly C c w (w / 2) < 0 := by
    have h5 : edgePoly C c w (w / 2) =
        w ^ 3 * (C * w / 2 - w ^ 2 / 16 - C ^ 2 * (c - w / 2) ^ 2) := by
      unfold edgePoly
      ring
    have h6 : (c / 2) ^ 2 ≤ (c - w / 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg C)
    have h8 : C * w < C * (C * c ^ 2 / 2) := mul_lt_mul_of_pos_left h2 hC
    rw [h5]
    exact mul_neg_of_pos_of_neg (by positivity) (by nlinarith [sq_nonneg w])
  have hpos : 0 < edgePoly C c w T := by
    rw [edgePoly, hTw, sub_self, sq (0 : ℝ), zero_mul, mul_zero, sub_zero]
    exact mul_pos (by positivity) (by nlinarith)
  obtain ⟨x₀, hx₀, H₀⟩ := exists_zero (f := edgePoly C c w) (a := w / 4) (b := w / 2)
    (by linarith) continuous_edgePoly.continuousOn (by
      have h5 : edgePoly C c w (w / 4) = w ^ 3 * C ^ 2 / 4 * (1 - (c - w / 4) ^ 2) := by
        unfold edgePoly
        ring
      rw [h5]
      exact mul_pos (by positivity) (by nlinarith)) hneg
    fun x hx y hy hxy h => (edgePoly_low hC hc hw h4 hx hy hxy).trans_le h
  obtain ⟨x₁, hx₁, H₁⟩ := exists_zero (f := fun h => -edgePoly C c w h) (a := w / 2) (b := T)
    hwT.le continuous_edgePoly.neg.continuousOn (neg_pos.2 hneg) (neg_lt_zero.2 hpos)
    fun x hx y hy hxy h => neg_neg_of_pos (edgePoly_middle hC hc hw h3.le hx.1 hxy
        (hTw ▸ pow_le_pow_left₀ (by linarith [hx.1]) hy.2 2) (by simpa using h))
  obtain ⟨x₂, hx₂, H₂⟩ := exists_zero (f := edgePoly C c w) (a := T) (b := 1 + c)
    (by linarith) continuous_edgePoly.continuousOn hpos (by
      have h5 : edgePoly C c w (1 + c) = -((4 * (1 + c) - w) * ((1 + c) ^ 2 - w * C) ^ 2) := by
        unfold edgePoly
        ring
      rw [h5]
      exact neg_lt_zero.2 (mul_pos (by linarith) (pow_pos (by nlinarith) 2)))
    fun x hx y hy hxy h => edgePoly_high hC hc hw (hT.trans_le hx.1)
        (by linarith [hx.1]) (hTw ▸ pow_le_pow_left₀ hT.le hx.1 2) hxy h
  refine ⟨x₀, x₁, x₂, hx₀.1, hx₀.2.trans hx₁.1, hTw ▸ pow_lt_pow_left₀ hx₁.2
    (by linarith [hx₁.1]) two_ne_zero, hTw ▸ pow_lt_pow_left₀ hx₂.1 hT.le two_ne_zero,
    hx₁.2.trans hx₂.1, hx₂.2, fun h h5 h6 => ?_, fun h h5 h6 h7 => ?_⟩
  · have h7 : h ≤ T := (abs_le_of_sq_le_sq' (hTw ▸ h6) hT.le).2
    rcases le_total h (w / 2) with h8 | h8
    · have h9 := H₀ h ⟨h5, h8⟩
      have h10 : h < x₁ := h8.trans_lt hx₁.1
      exact ⟨by rw [h9.1, or_iff_left h10.not_gt], by rw [h9.2, or_iff_left h10.ne]⟩
    · have h9 := H₁ h ⟨h8, h7⟩
      have h10 : x₀ < h := hx₀.2.trans_le h8
      rw [neg_pos, neg_eq_zero] at h9
      refine ⟨?_, by rw [h9.2, or_iff_right h10.ne']⟩
      rw [or_iff_right h10.not_gt, ← not_iff_not, not_lt, not_lt, le_iff_lt_or_eq, h9.1, h9.2,
        le_iff_lt_or_eq]
  · have h8 : T ≤ h := (abs_le_of_sq_le_sq' (hTw ▸ h7) h6.le).2
    have h9 := H₂ h ⟨h8, h5⟩
    refine ⟨?_, h9.2⟩
    rw [← not_iff_not, not_lt, not_lt, le_iff_lt_or_eq, eq_comm, h9.1, h9.2, le_iff_lt_or_eq]

/-- **The signs on a rounded edge.**  Here `S` and `y` are the negative sine of the angle of the
sheet and the sine of the angle of the map to the circle. -/
theorem exists_edge_signs (hC : 0 < C) (hc : c ∈ Ioo (0 : ℝ) 1) : ∃ ε > 0, ∀ w ∈ Ioo 0 ε,
    ∃ x₀ x₁ x₂, w / 4 < x₀ ∧ x₀ < x₁ ∧ x₁ < 1 + c ∧ w / 4 < x₂ ∧ x₂ < 1 + c ∧
      ∀ h ∈ Icc (w / 4) (1 + c), ∀ S y, 0 ≤ S → 4 * h ^ 2 * S ^ 2 = w * (4 * h - w) →
        y ^ 2 = 1 - (c - h) ^ 2 →
        (y ≤ 0 → (0 < S * (h ^ 2 - w * C) - w * C * y ↔ h < x₀ ∨ x₁ < h) ∧
          (S * (h ^ 2 - w * C) - w * C * y = 0 ↔ h = x₀ ∨ h = x₁)) ∧
        (0 ≤ y → (0 < S * (h ^ 2 - w * C) - w * C * y ↔ x₂ < h) ∧
          (S * (h ^ 2 - w * C) - w * C * y = 0 ↔ h = x₂)) := by
  obtain ⟨ε, hε, H⟩ := exists_three_zeros hC hc
  refine ⟨ε, hε, fun w hw => ?_⟩
  obtain ⟨x₀, x₁, x₂, h0, h01, h1, h2, h12, h2c, H1, H2⟩ := H w hw
  have hw0 := hw.1
  have hwC : 0 < w * C := mul_pos hw0 hC
  refine ⟨x₀, x₁, x₂, h0, h01, h12.trans h2c, by linarith, h2c, fun h hh S y hS hSh hy => ?_⟩
  have hh0 : 0 < h := by linarith [hh.1]
  have key : 4 * h ^ 2 * ((w * C * y) ^ 2 - (S * (h ^ 2 - w * C)) ^ 2) =
      w * edgePoly C c w h := by
    rw [mul_pow (w * C), hy, mul_pow S]
    unfold edgePoly
    linear_combination -(h ^ 2 - w * C) ^ 2 * hSh
  have hsign : (0 < edgePoly C c w h ↔ (S * (h ^ 2 - w * C)) ^ 2 < (w * C * y) ^ 2) ∧
      (edgePoly C c w h = 0 ↔ (S * (h ^ 2 - w * C)) ^ 2 = (w * C * y) ^ 2) ∧
      (edgePoly C c w h < 0 ↔ (w * C * y) ^ 2 < (S * (h ^ 2 - w * C)) ^ 2) := by
    have h4 : (0 : ℝ) < 4 * h ^ 2 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [← mul_pos_iff_of_pos_left hw0, ← key, mul_pos_iff_of_pos_left h4, sub_pos]
    · rw [← mul_eq_zero_iff_left hw0.ne', ← key, mul_eq_zero_iff_left h4.ne', sub_eq_zero, eq_comm]
    · exact ⟨fun h5 => sub_neg.1 (neg_of_mul_neg_right
        (key.trans_lt (mul_neg_of_pos_of_neg hw0 h5)) h4.le), fun h5 => neg_of_mul_neg_right
        (key.symm.trans_lt (mul_neg_of_pos_of_neg h4 (sub_neg.2 h5))) hw0.le⟩
  refine ⟨fun hy0 => ?_, fun hy0 => ?_⟩
  · rcases le_or_gt (h ^ 2) (w * C) with h3 | h3
    · rw [← (H1 h hh.1 h3).1, ← (H1 h hh.1 h3).2, hsign.1, hsign.2.1]
      rw [sq_lt_sq, sq_eq_sq_iff_abs_eq_abs, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hS
        (sub_nonpos.2 h3)), abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hwC.le hy0),
        neg_lt_neg_iff, neg_inj, sub_pos, sub_eq_zero]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · have h4 : x₁ < h := lt_of_pow_lt_pow_left₀ 2 hh0.le (h1.trans h3)
      have h5 : S ≠ 0 := fun h5 => by
        rw [h5, zero_pow two_ne_zero, mul_zero, eq_comm, mul_eq_zero, or_iff_right hw0.ne'] at hSh
        linarith
      have h6 : 0 < S * (h ^ 2 - w * C) := mul_pos (hS.lt_of_ne' h5) (sub_pos.2 h3)
      have h7 : 0 < S * (h ^ 2 - w * C) - w * C * y := by
        linarith [mul_nonpos_of_nonneg_of_nonpos hwC.le hy0]
      exact ⟨iff_of_true h7 (.inr h4), iff_of_false h7.ne'
        (not_or.2 ⟨(h01.trans h4).ne', h4.ne'⟩)⟩
  · rcases le_or_gt (w * C) (h ^ 2) with h3 | h3
    · rw [← (H2 h hh.2 hh0 h3).1, ← (H2 h hh.2 hh0 h3).2, hsign.2.2, hsign.2.1]
      have h4 : 0 ≤ S * (h ^ 2 - w * C) := mul_nonneg hS (sub_nonneg.2 h3)
      have h5 : 0 ≤ w * C * y := mul_nonneg hwC.le hy0
      rw [pow_lt_pow_iff_left₀ h5 h4 two_ne_zero, pow_left_inj₀ h4 h5 two_ne_zero, sub_pos,
        sub_eq_zero]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · have h4 : h < x₂ := lt_of_pow_lt_pow_left₀ 2 (by linarith) (h3.trans h2)
      have h5 : y ≠ 0 := fun h5 => by
        rw [h5] at hy
        nlinarith [hc.1, hc.2]
      have h6 : S * (h ^ 2 - w * C) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hS (by linarith)
      have h7 : S * (h ^ 2 - w * C) - w * C * y < 0 := by
        linarith [mul_pos hwC (hy0.lt_of_ne' h5)]
      exact ⟨iff_of_false h7.not_gt h4.not_gt, iff_of_false h7.ne h4.ne⟩

end FurtherProofs.MonopoleKnot.Sides
