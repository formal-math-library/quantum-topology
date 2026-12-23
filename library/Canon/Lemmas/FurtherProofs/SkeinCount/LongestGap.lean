/-
The longest gap between the values of a function below one of them.
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# The longest gap below a value

The longest interval without values of a real function between two values of it that are at most
`f a` depends continuously on the function and is the same for all `a` in a connected set.
-/

open Set

noncomputable section

namespace SkeinCount

/-- The lengths of the intervals without values of `f` that lie above some value of `f` and end at
most at `f a`. -/
def gapLengths {A : Type*} (f : A → ℝ) (a : A) : Set ℝ :=
  {s | ∃ t, (∃ b, f b ≤ t) ∧ t + s ≤ f a ∧ ∀ b, f b ∉ Ioo t (t + s)}

/-- The length of the longest gap between the values of `f` up to `f a`. -/
def longestGap {A : Type*} (f : A → ℝ) (a : A) : ℝ :=
  sSup (gapLengths f a)

variable {A B : Type*} {f : A → ℝ} {g : B → ℝ} {a a' : A} {b : B}

/-- The length zero is a gap. -/
theorem zero_mem_gapLengths : 0 ∈ gapLengths f a :=
  ⟨f a, ⟨a, le_rfl⟩, by simp, by simp⟩

/-- The gaps of a function that is bounded below are bounded. -/
theorem bddAbove_gapLengths (hf : BddBelow (range f)) : BddAbove (gapLengths f a) := by
  obtain ⟨m, hm⟩ := hf
  refine ⟨f a - m, ?_⟩
  rintro s ⟨t, ⟨b, hb⟩, h, -⟩
  linarith [hm ⟨b, rfl⟩]

/-- The longest gap depends continuously on the function. -/
theorem longestGap_le {δ : ℝ} (hg : BddBelow (range g)) (h₁ : ∀ a, ∃ b, |f a - g b| ≤ δ)
    (h₂ : ∀ b, ∃ a, |f a - g b| ≤ δ) (h : |f a - g b| ≤ δ) :
    longestGap f a ≤ longestGap g b + 2 * δ := by
  refine csSup_le ⟨0, zero_mem_gapLengths⟩ fun s ⟨t, ⟨c, hc⟩, hs, hn⟩ => ?_
  refine sub_le_iff_le_add.1 (le_csSup (bddAbove_gapLengths hg) ⟨t + δ, ?_, ?_, fun d hd => ?_⟩)
  · obtain ⟨d, hd⟩ := h₁ c
    exact ⟨d, by linarith [(abs_le.1 hd).1]⟩
  · linarith [(abs_le.1 h).2]
  · obtain ⟨c, hc⟩ := h₂ d
    exact hn c ⟨by linarith [hd.1, (abs_le.1 hc).1], by linarith [hd.2, (abs_le.1 hc).2]⟩

/-- In a connected set the longest gap does not change. -/
theorem longestGap_eq [TopologicalSpace A] {S : Set A} (hS : IsPreconnected S)
    (hf : ContinuousOn f S) (hb : BddBelow (range f)) (ha : a ∈ S) (ha' : a' ∈ S) :
    longestGap f a = longestGap f a' := by
  wlog h : f a ≤ f a' generalizing a a'
  · exact (this ha' ha (le_of_not_ge h)).symm
  refine le_antisymm (csSup_le_csSup (bddAbove_gapLengths hb) ⟨0, zero_mem_gapLengths⟩
    fun s ⟨t, ht, hs, hn⟩ => ⟨t, ht, hs.trans h, hn⟩) (csSup_le ⟨0, zero_mem_gapLengths⟩ ?_)
  rintro s ⟨t, ht, hs, hn⟩
  rcases le_or_gt s 0 with h0 | h0
  · exact h0.trans (le_csSup (bddAbove_gapLengths hb) zero_mem_gapLengths)
  refine le_csSup (bddAbove_gapLengths hb) ⟨t, ht, not_lt.1 fun hlt => ?_, hn⟩
  obtain ⟨c, -, hc⟩ := hS.intermediate_value ha ha' hf
    (show (max t (f a) + (t + s)) / 2 ∈ Icc (f a) (f a') from
      ⟨by linarith [le_max_right t (f a)], by linarith [max_lt (by linarith : t < t + s) hlt]⟩)
  exact hn c (hc ▸ ⟨by linarith [le_max_left t (f a)],
    by linarith [max_lt (by linarith : t < t + s) hlt]⟩)

end SkeinCount
