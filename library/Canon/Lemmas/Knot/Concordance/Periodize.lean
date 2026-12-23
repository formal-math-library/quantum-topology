/-
Periodization of a function supported near a point of the periodic strip.
-/
import Canon.Lemmas.Knot.Concordance.Height
import Mathlib.Algebra.Order.Round

/-!
# Periodization

A smooth function on the plane which vanishes outside a small disc about a point `c` has a
unique extension by the deck translations: a smooth function, invariant under the deck
translations, which agrees with it near `c` and vanishes outside the discs about the deck
translates of `c`.  It is used to modify a concordance near a point of the annulus.

## Main results

* `Knot.exists_periodization`: the periodization of a function supported in a small disc.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Knot

/-- An integer at distance less than `1 / 2` from a real number is its rounding. -/
theorem round_eq_of_abs_sub_lt {x : ℝ} {z : ℤ} (h : |x - z| < 1 / 2) : round x = z := by
  have h1 : |x - round x| ≤ 1 / 2 := abs_sub_round x
  have h2 : |((round x - z : ℤ) : ℝ)| < 1 := by
    have e : ((round x - z : ℤ) : ℝ) = (x - z) - (x - round x) := by
      push_cast
      ring
    rw [e]
    calc |(x - z) - (x - round x)| ≤ |x - z| + |x - round x| := abs_sub _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add_of_lt_of_le h h1
      _ = 1 := by norm_num
  have h3 : |round x - z| < 1 := by exact_mod_cast h2
  have h4 : round x - z = 0 := Int.abs_lt_one_iff.1 h3
  exact sub_eq_zero.1 h4

/-- **Periodization.**  A smooth function `P₀` on the plane which vanishes outside the disc of
radius `r ≤ 1` about `c` gives a smooth function `P` which is invariant under the deck
translations, agrees with `P₀` on the strip `|t - c.1| < π` and vanishes outside the discs of
radius `r` about the deck translates of `c`. -/
theorem exists_periodization {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {c : ℝ × ℝ}
    {r : ℝ} (hr : r ≤ 1) {P₀ : ℝ × ℝ → V} (hP₀ : ContDiff ℝ ∞ P₀)
    (hsupp : ∀ q, r ≤ ‖q - c‖ → P₀ q = 0) :
    ∃ P : ℝ × ℝ → V, ContDiff ℝ ∞ P ∧ (∀ p, P (p + deck 1) = P p) ∧
      (∀ p : ℝ × ℝ, |p.1 - c.1| < Real.pi → P p = P₀ p) ∧
      ∀ p, (∀ k : ℤ, r ≤ ‖p - (c + deck k)‖) → P p = 0 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set κ : ℝ × ℝ → ℤ := fun p => round ((p.1 - c.1) / (2 * Real.pi)) with hκ
  have hxcont : Continuous fun p : ℝ × ℝ => (p.1 - c.1) / (2 * Real.pi) := by fun_prop
  -- the first coordinate of the reduced point, in terms of the rounding
  have hfst : ∀ (p : ℝ × ℝ) (k : ℤ), (p - deck k - c).1 =
      2 * Real.pi * ((p.1 - c.1) / (2 * Real.pi) - k) := fun p k => by
    simp only [Prod.fst_sub, deck_fst]
    field_simp
    ring
  refine ⟨fun p => P₀ (p - deck (κ p)), ?_, fun p => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p₀
    by_cases hcase : |(p₀.1 - c.1) / (2 * Real.pi) - κ p₀| < 1 / 2
    · -- near `p₀` the rounding is constant
      have hopen : IsOpen {p : ℝ × ℝ | |(p.1 - c.1) / (2 * Real.pi) - κ p₀| < 1 / 2} :=
        isOpen_lt (hxcont.sub continuous_const).abs continuous_const
      have hev : (fun p => P₀ (p - deck (κ p))) =ᶠ[𝓝 p₀] fun p => P₀ (p - deck (κ p₀)) := by
        filter_upwards [hopen.mem_nhds hcase] with p hp
        have : κ p = κ p₀ := round_eq_of_abs_sub_lt hp
        rw [this]
      exact (hP₀.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq hev
    · -- near `p₀` the function vanishes
      have hhalf : (1 : ℝ) / 2 ≤ |(p₀.1 - c.1) / (2 * Real.pi) - κ p₀| := not_lt.1 hcase
      have hopen : IsOpen {p : ℝ × ℝ |
          |(p.1 - c.1) / (2 * Real.pi) - (p₀.1 - c.1) / (2 * Real.pi)| < 1 / 8} :=
        isOpen_lt (hxcont.sub continuous_const).abs continuous_const
      have hmem : p₀ ∈ {p : ℝ × ℝ |
          |(p.1 - c.1) / (2 * Real.pi) - (p₀.1 - c.1) / (2 * Real.pi)| < 1 / 8} := by
        show |(p₀.1 - c.1) / (2 * Real.pi) - (p₀.1 - c.1) / (2 * Real.pi)| < 1 / 8
        rw [sub_self, abs_zero]
        norm_num
      have hev : (fun p => P₀ (p - deck (κ p))) =ᶠ[𝓝 p₀] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds hmem] with p hp
        have hp' : |(p.1 - c.1) / (2 * Real.pi) - (p₀.1 - c.1) / (2 * Real.pi)| < 1 / 8 := hp
        apply hsupp
        have h1 : (1 : ℝ) / 2 ≤ |(p₀.1 - c.1) / (2 * Real.pi) - κ p| :=
          hhalf.trans (round_le _ _)
        have h2 : (3 : ℝ) / 8 ≤ |(p.1 - c.1) / (2 * Real.pi) - κ p| := by
          have e : (p₀.1 - c.1) / (2 * Real.pi) - κ p =
              ((p.1 - c.1) / (2 * Real.pi) - κ p) -
                ((p.1 - c.1) / (2 * Real.pi) - (p₀.1 - c.1) / (2 * Real.pi)) := by ring
          rw [e] at h1
          have h3 := abs_sub ((p.1 - c.1) / (2 * Real.pi) - κ p)
            ((p.1 - c.1) / (2 * Real.pi) - (p₀.1 - c.1) / (2 * Real.pi))
          linarith
        have h3 : r ≤ |(p - deck (κ p) - c).1| := by
          rw [hfst, abs_mul, abs_of_pos hpi]
          nlinarith [Real.two_le_pi]
        exact h3.trans (norm_fst_le (p - deck (κ p) - c))
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · have h1 : κ (p + deck 1) = κ p + 1 := by
      simp only [hκ, Prod.fst_add, deck_fst, Int.cast_one, one_mul]
      rw [show (p.1 + 2 * Real.pi - c.1) / (2 * Real.pi) = (p.1 - c.1) / (2 * Real.pi) + 1 by
        field_simp
        ring, round_add_one]
    show P₀ (p + deck 1 - deck (κ (p + deck 1))) = P₀ (p - deck (κ p))
    rw [h1, deck_add]
    congr 1
    abel
  · have h1 : κ p = 0 := by
      apply round_eq_of_abs_sub_lt
      rw [Int.cast_zero, sub_zero, abs_div, abs_of_pos hpi, div_lt_iff₀ hpi]
      linarith
    show P₀ (p - deck (κ p)) = P₀ p
    rw [h1, deck_zero, sub_zero]
  · apply hsupp
    have := hp (κ p)
    rwa [show p - (c + deck (κ p)) = p - deck (κ p) - c by abel] at this

end Knot
