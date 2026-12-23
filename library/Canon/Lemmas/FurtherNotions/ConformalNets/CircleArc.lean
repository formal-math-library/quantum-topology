/-
Open arcs of a circle of length four.
-/
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Arcs of the circle of length four

## Main definitions

* `FurtherNotions.CircleArc.arc`: the image of an open interval of the line.

## Main results

* `FurtherNotions.CircleArc.disjoint_iff`: two arcs are disjoint when their ends follow one another
  around the circle.
-/

open Set

namespace FurtherNotions.CircleArc

/-- The points of the circle of length four between `a` and `b`. -/
def arc (a b : ℝ) : Set (AddCircle (4 : ℝ)) := (↑) '' Ioo a b

variable {a b c d : ℝ}

/-- Two arcs, each of which begins before the other ends, are disjoint when the second begins after
the end of the first and ends before the first begins again. -/
theorem disjoint_iff (hab : a < b) (hcd : c < d) (h : a < d) (h' : c < b + 4) :
    Disjoint (arc a b) (arc c d) ↔ b ≤ c ∧ d ≤ a + 4 := by
  constructor
  · refine fun hd => ⟨not_lt.1 fun hbc => ?_, not_lt.1 fun had => ?_⟩
    · obtain ⟨x, hx, hx'⟩ := exists_between (max_lt (lt_min hab h) (lt_min hbc hcd))
      rw [max_lt_iff] at hx
      rw [lt_min_iff] at hx'
      exact disjoint_left.1 hd ⟨x, ⟨hx.1, hx'.1⟩, rfl⟩ ⟨x, ⟨hx.2, hx'.2⟩, rfl⟩
    · obtain ⟨x, hx, hx'⟩ := exists_between (show max a (c - 4) < min b (d - 4) from
        max_lt (lt_min hab (by linarith)) (lt_min (by linarith) (by linarith)))
      rw [max_lt_iff] at hx
      rw [lt_min_iff] at hx'
      exact disjoint_left.1 hd ⟨x, ⟨hx.1, hx'.1⟩, rfl⟩
        ⟨x + 4, ⟨by linarith [hx.2], by linarith [hx'.2]⟩, AddCircle.coe_add_period 4 x⟩
  · rintro ⟨h₁, h₂⟩
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at he
    obtain ⟨n, hn⟩ := he
    rw [zsmul_eq_mul] at hn
    have h1 : (0 : ℝ) < n := by linarith [hx.2, hy.1]
    have h2 : (n : ℝ) < 1 := by linarith [hx.1, hy.2]
    have h3 : (0 : ℤ) < n := by exact_mod_cast h1
    have h4 : n < 1 := by exact_mod_cast h2
    omega

end FurtherNotions.CircleArc
