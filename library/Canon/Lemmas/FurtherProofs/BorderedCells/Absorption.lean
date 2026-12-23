/-
Inequalities for the energy of the logarithm of a difference.
-/
import Canon.Lemmas.FurtherProofs.BorderedCells.CutOff

/-!
# Absorption

The pointwise inequality behind the bound of the energy of a logarithm: with the cut-off
`(1 - δ / t)²` the terms that are linear in the derivative of the difference are absorbed by its
square, up to a multiple of `δ`.

## Main results

* `FurtherProofs.BorderedCells.absorb`: the inequality.
-/

open Set

noncomputable section

namespace FurtherProofs.BorderedCells

/-- Against the derivative of the cut-off the square is small. -/
theorem cutOffDeriv_mul_sq_le {w P δ : ℝ} (hw : 0 < w) (hδ : 0 < δ) (hR : δ < P * w) :
    cutOffDeriv δ (P * w) * P ^ 2 ≤ 2 * δ / w ^ 2 := by
  have hR0 : 0 < P * w := hδ.trans hR
  have h0 : 0 < δ / (P * w) := div_pos hδ hR0
  rw [le_div_iff₀ (by positivity), cutOffDeriv, max_eq_left hR.le]
  calc 2 * (1 - δ / (P * w)) * (δ / (P * w) ^ 2) * P ^ 2 * w ^ 2
      = 2 * (1 - δ / (P * w)) * δ * ((P * w) ^ 2 / (P * w) ^ 2) := by ring
    _ = 2 * (1 - δ / (P * w)) * δ := by rw [div_self (by positivity), mul_one]
    _ ≤ 2 * δ := by nlinarith

/-- The square of the cut-off is at most a multiple of its derivative. -/
theorem cutOff_sq_le {R δ : ℝ} (hδ : 0 < δ) (hR : δ < R) (hR1 : R ≤ 1) :
    2 * δ * cutOff δ R ^ 2 ≤ cutOffDeriv δ R := by
  have hR0 : 0 < R := hδ.trans hR
  obtain ⟨ht0, ht1⟩ := one_sub_div_max_mem hδ R
  rw [cutOff, cutOffDeriv]
  rw [max_eq_left hR.le] at ht0 ht1 ⊢
  set t := 1 - δ / R
  have h3 : t ^ 3 ≤ 1 := pow_le_one₀ ht0 ht1
  have h4 : 1 ≤ 1 / R ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact pow_le_one₀ hR0.le hR1
  calc 2 * δ * (t ^ 2) ^ 2 = 2 * t * δ * t ^ 3 := by ring
    _ ≤ 2 * t * δ * (1 / R ^ 2) := mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
    _ = _ := by ring

/-- The product with the error of the structures is absorbed. -/
theorem cutOff_mul_le {M w D W R δ ε : ℝ} (hM : 0 < M) (hw : 0 < w) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hεδ : ε ≤ δ) (hR : δ < R) (hR1 : R ≤ 1) :
    4 * ε * cutOff δ R * (w * W) * D ≤ cutOffDeriv δ R * (w ^ 3 * D ^ 2) / (24 * M) +
      48 * M * δ * (W ^ 2 / w) := by
  have h := cutOff_sq_le hδ hR hR1
  obtain ⟨h0, h1⟩ := cutOff_mem hδ R
  set q := cutOffDeriv δ R
  set φ := cutOff δ R
  have e : 2 * δ * φ ^ 2 * (w ^ 3 * D ^ 2) / (24 * M) + 48 * M * δ * (W ^ 2 / w) -
      4 * δ * φ * (w * |W|) * |D| = δ / (12 * M * w) * (φ * w ^ 2 * |D| - 24 * M * |W|) ^ 2 := by
    rw [← sq_abs W, ← sq_abs D]
    field_simp
    ring
  have e' : 0 ≤ δ / (12 * M * w) * (φ * w ^ 2 * |D| - 24 * M * |W|) ^ 2 := by positivity
  have h2 : 2 * δ * φ ^ 2 * (w ^ 3 * D ^ 2) / (24 * M) ≤ q * (w ^ 3 * D ^ 2) / (24 * M) := by
    gcongr
  have h3 : 4 * ε * φ * (w * W) * D ≤ 4 * δ * φ * (w * |W|) * |D| := by
    calc 4 * ε * φ * (w * W) * D = 4 * φ * w * ε * (W * D) := by ring
      _ ≤ 4 * φ * w * ε * (|W| * |D|) := by
          rw [← abs_mul]
          exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ ≤ 4 * φ * w * δ * (|W| * |D|) := by gcongr
      _ = _ := by ring
  linarith

/-- **Absorption.**  The terms with the derivative `D` of the difference are absorbed by its square. -/
theorem absorb {M L w D A W P δ ε : ℝ} (hM : 1 ≤ M) (hL : 0 ≤ L) (hw : 0 < w) (hw1 : w ≤ 1)
    (hP1 : P ≤ 1) (hA : 0 ≤ A) (hW : 0 ≤ W) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hεδ : ε ≤ δ) (hR : δ < P * w) :
    cutOffDeriv δ (P * w) * (w ^ 3 * D ^ 2) / (8 * M) ≤
      cutOffDeriv δ (P * w) * (w ^ 3 * D ^ 2 / (4 * M) - 2 * (L + 1) * (w ^ 3 * D * A * P) -
        6 * M * (w ^ 2 * P * W * D) - 2 * (L + 1) * (w ^ 2 * P ^ 2 * W * A) -
          4 * M * (w * P ^ 2 * W ^ 2)) - 4 * ε * cutOff δ (P * w) * (w * W) * (D + A) +
      500 * M ^ 3 * (L + 1) ^ 2 * δ * (w * A ^ 2 + W ^ 2 / w) := by
  have hP0 : 0 < P := by
    by_contra h
    nlinarith
  have hR1 : P * w ≤ 1 := by nlinarith
  have hM0 : 0 < M := one_pos.trans_le hM
  have hqP := cutOffDeriv_mul_sq_le hw hδ hR
  have c3 := cutOff_mul_le (M := M) (D := D) (W := W) hM0 hw hδ hε hεδ hR hR1
  obtain ⟨hφ0, hφ1⟩ := cutOff_mem hδ (P * w)
  have hq0 : 0 ≤ cutOffDeriv δ (P * w) := cutOffDeriv_nonneg hδ _
  set q := cutOffDeriv δ (P * w)
  set φ := cutOff δ (P * w)
  set X := w * A ^ 2 with hX
  set Y := W ^ 2 / w with hY
  set N := q * (w ^ 3 * D ^ 2) / (24 * M) with hN
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have b1 : q * (w ^ 3 * A ^ 2 * P ^ 2) ≤ 2 * δ * X := by
    calc q * (w ^ 3 * A ^ 2 * P ^ 2) = q * P ^ 2 * (w ^ 3 * A ^ 2) := by ring
      _ ≤ 2 * δ / w ^ 2 * (w ^ 3 * A ^ 2) := mul_le_mul_of_nonneg_right hqP (by positivity)
      _ = _ := by rw [hX]; field_simp
  have b2 : q * (w * P ^ 2 * W ^ 2) ≤ 2 * δ * Y := by
    calc q * (w * P ^ 2 * W ^ 2) = q * P ^ 2 * (w * W ^ 2) := by ring
      _ ≤ 2 * δ / w ^ 2 * (w * W ^ 2) := mul_le_mul_of_nonneg_right hqP (by positivity)
      _ = _ := by rw [hY]; field_simp
  have c1 : q * (2 * (L + 1) * (w ^ 3 * D * A * P)) ≤ N + 48 * M * (L + 1) ^ 2 * δ * X := by
    have h' : 0 ≤ q * w ^ 3 * (24 * M) * (D / (24 * M) - (L + 1) * (A * P)) ^ 2 := by positivity
    have e : q * w ^ 3 * (24 * M) * (D / (24 * M) - (L + 1) * (A * P)) ^ 2 = N -
        q * (2 * (L + 1) * (w ^ 3 * D * A * P)) +
          24 * M * (L + 1) ^ 2 * (q * (w ^ 3 * A ^ 2 * P ^ 2)) := by
      rw [hN]
      field_simp
      ring
    have := mul_le_mul_of_nonneg_left b1 (show 0 ≤ 24 * M * (L + 1) ^ 2 by positivity)
    linarith
  have c2 : q * (6 * M * (w ^ 2 * P * W * D)) ≤ N + 432 * M ^ 3 * δ * Y := by
    have h' : 0 ≤ q * (24 * M * w) * (w * D / (24 * M) - 3 * M * (P * W)) ^ 2 := by positivity
    have e : q * (24 * M * w) * (w * D / (24 * M) - 3 * M * (P * W)) ^ 2 = N -
        q * (6 * M * (w ^ 2 * P * W * D)) + 216 * M ^ 3 * (q * (w * P ^ 2 * W ^ 2)) := by
      rw [hN]
      field_simp
      ring
    have := mul_le_mul_of_nonneg_left b2 (show 0 ≤ 216 * M ^ 3 by positivity)
    linarith
  have c4 : q * (2 * (L + 1) * (w ^ 2 * P ^ 2 * W * A)) ≤ (L + 1) * (2 * δ * X + 2 * δ * Y) := by
    have h' : 0 ≤ (L + 1) * q * (w * P ^ 2 * (w * A - W) ^ 2) := by positivity
    have e : (L + 1) * q * (w * P ^ 2 * (w * A - W) ^ 2) = (L + 1) * (q * (w ^ 3 * A ^ 2 * P ^ 2) +
        q * (w * P ^ 2 * W ^ 2)) - q * (2 * (L + 1) * (w ^ 2 * P ^ 2 * W * A)) := by ring
    have := mul_le_mul_of_nonneg_left (add_le_add b1 b2) (show 0 ≤ L + 1 by positivity)
    linarith
  have c5 : q * (4 * M * (w * P ^ 2 * W ^ 2)) ≤ 8 * M * δ * Y := by
    have := mul_le_mul_of_nonneg_left b2 (show 0 ≤ 4 * M by positivity)
    linarith
  have c6 : 4 * ε * φ * (w * W) * A ≤ 2 * δ * (X + Y) := by
    have h2 : ε * φ ≤ δ := (mul_le_of_le_one_right hε hφ1).trans hεδ
    have h3 : w * W ^ 2 ≤ Y := by
      rw [hY, le_div_iff₀ hw]
      nlinarith [mul_nonneg (sq_nonneg W) (sub_nonneg.2 (pow_le_one₀ hw.le hw1 : w ^ 2 ≤ 1))]
    have h4 : 2 * (w * W * A) ≤ X + w * W ^ 2 := by nlinarith [mul_nonneg hw.le (sq_nonneg (A - W))]
    calc 4 * ε * φ * (w * W) * A = 4 * (ε * φ) * (w * W * A) := by ring
      _ ≤ 4 * δ * (w * W * A) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 2 * δ * (2 * (w * W * A)) := by ring
      _ ≤ 2 * δ * (X + Y) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hL2 : L + 1 ≤ (L + 1) ^ 2 := by nlinarith
  have h3 : (1 : ℝ) ≤ M ^ 3 := one_le_pow₀ hM
  have hM3 : M ≤ M ^ 3 := le_self_pow₀ hM (by norm_num)
  have h0 : (1 : ℝ) ≤ (L + 1) ^ 2 := one_le_pow₀ (by linarith)
  have m1 : M * (L + 1) ^ 2 ≤ M ^ 3 * (L + 1) ^ 2 := mul_le_mul_of_nonneg_right hM3 (by positivity)
  have m2 : L + 1 ≤ M ^ 3 * (L + 1) ^ 2 := hL2.trans (le_mul_of_one_le_left (by positivity) h3)
  have m3 : M ^ 3 ≤ M ^ 3 * (L + 1) ^ 2 := le_mul_of_one_le_right (by positivity) h0
  have t1 := mul_le_mul_of_nonneg_right (show 48 * M * (L + 1) ^ 2 + 2 * (L + 1) + 2 ≤
    500 * M ^ 3 * (L + 1) ^ 2 by linarith) (mul_nonneg hδ.le hX0)
  have t2 := mul_le_mul_of_nonneg_right (show 432 * M ^ 3 + 2 * (L + 1) + 8 * M + 48 * M + 2 ≤
    500 * M ^ 3 * (L + 1) ^ 2 by linarith) (mul_nonneg hδ.le hY0)
  have e8 : q * (w ^ 3 * D ^ 2) / (8 * M) = 3 * N := by
    rw [hN]
    field_simp
    ring
  have e4 : q * (w ^ 3 * D ^ 2 / (4 * M)) = 6 * N := by
    rw [hN]
    field_simp
    ring
  rw [e8, mul_sub, mul_sub, mul_sub, mul_sub, e4, mul_add (4 * ε * φ * (w * W))]
  linarith

end FurtherProofs.BorderedCells
