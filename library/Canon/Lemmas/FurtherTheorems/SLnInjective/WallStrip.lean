/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PlacedPoints
import Canon.Lemmas.Skein.CompressInterval

/-!
# Places and heights at the ports

Neighbouring strands through a port lie in a strip, in which their places are those of standard
strands, and the other strands through the port are outside the strip.

## Main definitions

* `FurtherTheorems.SLnInjective.Strip`: strips.

## Main results

* `FurtherTheorems.SLnInjective.nonempty_strip`: neighbouring strands have a strip.
-/

open scoped ContDiff
open Set Skein.WebPicture Real

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- A *strip* at a port for `m` neighbouring ones of `N` strands, from the strand `j` on: the line
is squeezed and moved into the window of the port so that standard strands go to these strands and
no point goes to another one. -/
structure Strip (N j m : ℕ) where
  /-- The middle of the strip. -/
  mid : ℝ
  /-- Half of the width of the strip. -/
  scale : ℝ
  /-- The line is squeezed. -/
  squeeze : ℝ → ℝ
  /-- The width is positive. -/
  scale_pos : 0 < scale
  /-- The line is squeezed smoothly. -/
  contDiff_squeeze : ContDiff ℝ ∞ squeeze
  /-- The line is squeezed with positive speed. -/
  deriv_squeeze_pos : ∀ y, 0 < deriv squeeze y
  /-- The places of standard strands stay. -/
  squeeze_eq : ∀ y ∈ Icc (-1 : ℝ) 1, squeeze y = y
  /-- The strip is in the window. -/
  abs_lt : ∀ y, |mid + scale * squeeze y| < 3 / 8
  /-- Standard strands go to the strands of the strip. -/
  strand : ∀ (i : Fin m) (l : Fin N), (l : ℕ) = j + i →
    strandPos N l / 4 = mid + scale * strandPos m i
  /-- The other strands are outside the strip, and outside the reflected one. -/
  other : ∀ l : Fin N, (∀ i : Fin m, (l : ℕ) ≠ j + i) → ∀ y,
    strandPos N l / 4 ≠ mid + scale * squeeze y ∧ strandPos N l / 4 ≠ mid - scale * squeeze y

/-- **Neighbouring strands have a strip** which is not much wider than they need. -/
theorem exists_strip {N j m : ℕ} (hm : 0 < m) (hjm : j + m ≤ N) :
    ∃ T : Strip N j m, ∀ y, |T.squeeze y| < 1 + 1 / (2 * (m : ℝ)) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hjm' : (j : ℝ) + m ≤ N := by exact_mod_cast hjm
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hd : 0 < 1 / (2 * (m : ℝ)) := by positivity
  obtain ⟨G, hG, hG', hGm, hGid⟩ := Skein.Bigon.exists_compressLineIcc
    (l := -(1 + 1 / (2 * (m : ℝ)))) (lo := -1) (hi := 1) (r := 1 + 1 / (2 * (m : ℝ)))
    (by linarith) (by norm_num) (by linarith)
  have hb : ∀ y, |m / (4 * N) * G y| < (2 * m + 1) / (8 * N) := fun y => by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < m / (4 * N))]
    refine (mul_lt_mul_of_pos_left (abs_lt.2 (hGm y)) (by positivity)).trans_le (le_of_eq ?_)
    field_simp
    ring
  refine ⟨⟨(2 * j + m - N) / (4 * N), m / (4 * N), G, by positivity, hG, hG', hGid, fun y => ?_,
    fun i l hl => ?_, fun l hl y => ?_⟩, fun y => abs_lt.2 (hGm y)⟩
  · have h1 := abs_lt.1 (hb y)
    have h2 : (2 * j + m - N) / (4 * N) + (2 * m + 1) / (8 * N) ≤ (3 : ℝ) / 8 := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by norm_num)]
      nlinarith
    have h3 : -(3 / 8 : ℝ) ≤ (2 * j + m - N) / (4 * N) - (2 * m + 1) / (8 * N) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
      nlinarith
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · rw [strandPos, strandPos, hl]
    push_cast
    field_simp
    ring
  · have h1 := abs_lt.1 (hb y)
    have hl' : (l : ℝ) + 1 ≤ j ∨ (j : ℝ) + m ≤ l := by
      rcases lt_or_ge (l : ℕ) j with h | h
      · exact Or.inl (by exact_mod_cast h)
      · right
        by_contra hc
        have : (l : ℕ) < j + m := by
          have := not_le.1 hc
          exact_mod_cast this
        exact hl ⟨l - j, by omega⟩ (by simp; omega)
    have key : (2 * m + 1) / (8 * N) < |strandPos N l / 4 - (2 * j + m - N) / (4 * N)| := by
      have e : strandPos N l / 4 - (2 * j + m - N) / (4 * N) =
          (2 * (l : ℝ) + 1 - 2 * j - m) / (4 * N) := by
        rw [strandPos]
        field_simp
        ring
      rw [e, lt_abs, ← neg_div, div_lt_div_iff₀ (by positivity) (by positivity),
        div_lt_div_iff₀ (by positivity) (by positivity)]
      rcases hl' with h | h
      · right; nlinarith
      · left; nlinarith
    constructor
    · intro h
      rw [h, add_sub_cancel_left] at key
      exact lt_asymm key (hb y)
    · intro h
      rw [h, sub_sub_cancel_left, abs_neg] at key
      exact lt_asymm key (hb y)

/-- Neighbouring strands have a strip. -/
theorem nonempty_strip {N j m : ℕ} (hm : 0 < m) (hjm : j + m ≤ N) : Nonempty (Strip N j m) :=
  (exists_strip hm hjm).nonempty

end FurtherTheorems.SLnInjective
