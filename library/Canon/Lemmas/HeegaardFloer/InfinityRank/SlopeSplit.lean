/-
A slope as the sum of two neighbours nearer to the rational longitude.
-/
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Splitting a surgery slope

Slopes on a torus are primitive vectors of `ℤ²`, and the order of the first homology of a filling
is proportional to the absolute determinant of the slope and the rational longitude.  A slope at
distance at least two from the longitude is the sum of two slopes of a triangle of surgeries whose
distances from the longitude are positive and add up to its own.

## Main result

* `FloerAnalysis.exists_slope_split`: the two neighbours.
-/

namespace FloerAnalysis

/-- **A slope is the sum of two neighbours nearer to the longitude.**  For primitive `g` and `l`
with `2 ≤ |det (g, l)|` there are `a` and `b` with `a + b = g`, `det (a, b) = 1`, and determinants
with `l` that are not zero and whose absolute values add up to `|det (g, l)|`. -/
theorem exists_slope_split {g l : ℤ × ℤ} (hg : IsCoprime g.1 g.2) (hl : IsCoprime l.1 l.2)
    (hd : 2 ≤ |g.1 * l.2 - g.2 * l.1|) :
    ∃ a b : ℤ × ℤ, a + b = g ∧ a.1 * b.2 - a.2 * b.1 = 1 ∧
      a.1 * l.2 - a.2 * l.1 ≠ 0 ∧ b.1 * l.2 - b.2 * l.1 ≠ 0 ∧
      |a.1 * l.2 - a.2 * l.1| + |b.1 * l.2 - b.2 * l.1| = |g.1 * l.2 - g.2 * l.1| := by
  obtain ⟨u, v, huv⟩ := hg
  set D := g.1 * l.2 - g.2 * l.1 with hD
  set e := v * l.2 + u * l.1 with he
  have hne : ¬D ∣ e := by
    rintro ⟨k, hk⟩
    have h₁ : D ∣ l.1 := ⟨-v + k * g.1, by linear_combination g.1 * hk + (-l.1) * huv⟩
    have h₂ : D ∣ l.2 := ⟨u + k * g.2, by linear_combination g.2 * hk + (-l.2) * huv⟩
    have := Int.abs_eq_natAbs D
    have := Int.isUnit_iff_natAbs_eq.1 (hl.isUnit_of_dvd' h₁ h₂)
    omega
  have hD0 : D ≠ 0 := fun h => by rw [h, abs_zero] at hd; omega
  -- `(v + k g.1, -u + k g.2)` has determinant `e + k D` with `l`; take `k` to land in between
  obtain ⟨k, hk⟩ : ∃ k : ℤ, 0 < (e + k * D) * D ∧ |e + k * D| < |D| := by
    have h1 := Int.emod_add_ediv_mul e D
    have h2 : 0 < e % D := (Int.emod_nonneg _ hD0).lt_of_ne fun h0 =>
      hne (Int.dvd_of_emod_eq_zero h0.symm)
    have h3 := Int.emod_lt_abs e hD0
    rcases lt_or_gt_of_ne hD0 with h | h
    · refine ⟨-(e / D) + 1, ?_⟩
      rw [show e + (-(e / D) + 1) * D = e % D + D by linear_combination -h1]
      rw [abs_of_neg h] at h3 ⊢
      refine ⟨mul_pos_of_neg_of_neg (by omega) h, ?_⟩
      rw [abs_of_neg (show e % D + D < 0 by omega)]
      omega
    · refine ⟨-(e / D), ?_⟩
      rw [show e + -(e / D) * D = e % D by linear_combination -h1, abs_of_pos h2]
      exact ⟨mul_pos h2 h, h3⟩
  refine ⟨(v + k * g.1, -u + k * g.2), (g.1 - (v + k * g.1), g.2 - (-u + k * g.2)), ?_, ?_, ?_⟩
  · ext <;> simp
  · linear_combination huv
  rw [show (v + k * g.1) * l.2 - (-u + k * g.2) * l.1 = e + k * D by rw [he, hD]; ring,
    show (g.1 - (v + k * g.1)) * l.2 - (g.2 - (-u + k * g.2)) * l.1 = D - (e + k * D) by
      rw [he, hD]; ring]
  obtain ⟨hpos, hlt⟩ := hk
  generalize e + k * D = r at hpos hlt
  rcases lt_or_gt_of_ne hD0 with h | h
  · have hr : r < 0 := by nlinarith
    rw [abs_of_neg hr, abs_of_neg h] at hlt ⊢
    rw [abs_of_neg (show D - r < 0 by omega)]
    omega
  · have hr : 0 < r := by nlinarith
    rw [abs_of_pos hr, abs_of_pos h] at hlt ⊢
    rw [abs_of_pos (show 0 < D - r by omega)]
    omega

end FloerAnalysis
