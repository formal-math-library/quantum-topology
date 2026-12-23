/-
Short loops in the slices of intervals of noncrossing partitions of at most four points.
-/
import Canon.Lemmas.Combinatorics.NoncrossingPartition
import Canon.Lemmas.Geometry.OrthoschemeCone.LowRankLoops
import Canon.Lemmas.Geometry.OrthoschemeCone.NoncrossingReduction

/-!
# No short loops for at most four points

An interval of noncrossing partitions of at most four points has rank at most three, and the
lattice property excludes squares.

## Main results

* `NoncrossingPartition.not_isShortLoop_of_le_four`: no short loop in any interval.
-/

open Set

namespace NoncrossingPartition

open Geometry Geometry.OrthoschemeCone

variable {n : ℕ}

/-- **Intervals for at most four points have no short loop.** -/
theorem not_isShortLoop_of_le_four [Fintype (NoncrossingPartition n)] (hn4 : n ≤ 4)
    {a b : NoncrossingPartition n} (θ : ℝ) (ζ : ℝ → Slice (n - 1) rank a b) :
    ¬ (sliceRadial strictMono_rank rank_le_pred).IsShortLoop θ ζ := by
  have hb := rank_le_pred b
  refine not_isShortLoop_of_rank_le _ _ (by omega) (fun _ x₁ x₂ y₁ y₂ _ _ _ _ r₁ r₂ r₃ r₄ hx hy
      h₁ h₂ h₃ h₄ => ?_) θ ζ
  obtain ⟨m, hm⟩ := exists_isLUB x₁ x₂
  have m₁ : m ≤ y₁ := hm.2 fun z hz => by rcases hz with rfl | rfl <;> [exact h₁.le; exact h₃.le]
  have m₂ : m ≤ y₂ := hm.2 fun z hz => by rcases hz with rfl | rfl <;> [exact h₂.le; exact h₄.le]
  have hx₁ : x₁ < m := lt_of_le_of_ne (hm.1 (Or.inl rfl)) fun e => hx <| Eq.symm <|
    eq_of_le_of_not_lt (e ▸ hm.1 (Or.inr rfl)) fun hlt => by
      have := strictMono_rank hlt
      omega
  have := strictMono_rank hx₁
  refine hy ?_
  rw [← eq_of_le_of_not_lt m₁ fun hlt => by have := strictMono_rank hlt; omega]
  exact eq_of_le_of_not_lt m₂ fun hlt => by have := strictMono_rank hlt; omega

end NoncrossingPartition
