/-
The full twist of three neighbouring strands.
-/
import Canon.Braid.Positive
import Canon.Bridge.Proofs.Braid.Group
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.SlotReduction
import Canon.Published3.Braid.Shift

/-!
# The full twist of three neighbouring strands

`Canon.BraidGroup.tripleTwist N a` is written as a product of Artin generators.  Officially the half
twist of three strands is `Braid.garside 3`, and `Published3.Braid.shift` performs a braid on
strands further to the right.

## Main result

* `Published2.Links.Braid.tripleTwist_eq`: the twist of the proofs is the shifted square of the half
  twist.
-/

namespace Published2.Links.Braid

/-- **The full twist of three neighbouring strands.**  When the strands `a`, `a + 1` and `a + 2` are
among the `N` strands, their full twist in the proofs is the official shift by `a` strands of the
square of the half twist of three strands. -/
theorem tripleTwist_eq {N a : ℕ} (h : a + 3 ≤ N) :
    Canon.BraidGroup.tripleTwist N a =
      Bridge.Braid.groupEquiv N (Published3.Braid.shift a h (_root_.Braid.garside 3 ^ 2)) := by
  have h0 : a < N - 1 := by omega
  have h1 : a + 1 < N - 1 := by omega
  have hb := Canon.BraidGroup.σ_braid (i := ⟨a, h0⟩) (j := ⟨a + 1, h1⟩) rfl
  have hg : Bridge.Braid.groupEquiv N (Published3.Braid.shift a h (_root_.Braid.garside 3)) =
      Canon.BraidGroup.σ ⟨a + 1, h1⟩ * Canon.BraidGroup.σ ⟨a, h0⟩ *
        Canon.BraidGroup.σ ⟨a + 1, h1⟩ := by
    rw [show _root_.Braid.garside 3 = _root_.Braid.BraidGroup.σ 1 * _root_.Braid.BraidGroup.σ 0 *
      _root_.Braid.BraidGroup.σ 1 from rfl]
    simp [Published3.Braid.shift]
  rw [map_pow, map_pow, hg, Canon.BraidGroup.tripleTwist, Canon.BraidGroup.natGen_of_lt h0,
    Canon.BraidGroup.natGen_of_lt h1]
  generalize Canon.BraidGroup.σ ⟨a, h0⟩ = x at hb ⊢
  generalize Canon.BraidGroup.σ ⟨a + 1, h1⟩ = y at hb ⊢
  calc y * y * x * y * y * x = y * (y * x * y) * y * x := by simp only [mul_assoc]
    _ = y * (x * y * x) * y * x := by rw [hb]
    _ = y * x * y * (x * y * x) := by simp only [mul_assoc]
    _ = (y * x * y) ^ 2 := by rw [hb, pow_two]

end Published2.Links.Braid
