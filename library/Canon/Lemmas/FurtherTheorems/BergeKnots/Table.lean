/-
Elementary properties of the pairs in Berge's table.
-/
import Canon.FurtherTheorems.BergePair
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.Order.Units
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The pairs in Berge's table

The first number `p` of a pair `(p, k)` in Berge's table is positive and prime to `k`, so that `k`
generates the first homology of the lens space.

## Main results

* `FurtherTheorems.BergeKnots.IsBergePair.isCoprime`
* `FurtherTheorems.BergeKnots.IsBergePair.pos`
-/

namespace FurtherTheorems.BergeKnots.IsBergePair

/-- A class in the table generates the first homology of the lens space. -/
theorem isCoprime {p : ℕ} {k : ℤ} (h : IsBergePair p k) : IsCoprime (p : ℤ) k := by
  have hε (ε : ℤˣ) : (ε : ℤ) * ε = 1 := Int.units_coe_mul_self ε
  have hI {i : ℤ} {ε : ℤˣ} (h : (p : ℤ) = i * k + ε) : IsCoprime (p : ℤ) k :=
    ⟨ε, -(ε * i), by linear_combination ε * h + hε ε⟩
  -- the cofactor of the divisor is, up to sign, an inverse of `p` modulo `k`
  have hIII {d b n s m : ℤ} {ε : ℤˣ} (hd : d ∣ n) (h : (p : ℤ) ≡ ε * (b * d) [ZMOD k ^ 2])
      (hm : b * n = s + k * m) (hs : s * s = 1) : IsCoprime (p : ℤ) k := by
    obtain ⟨e, hn⟩ := hd
    obtain ⟨x, hx⟩ := h.symm.dvd
    exact ⟨ε * s * e, -(s * m + ε * s * k * x * e), by
      linear_combination ε * s * e * hx - ε * ε * s * b * hn + s * b * n * hε ε + s * hm + hs⟩
  rcases h with ⟨i, ε, -, -, -, h⟩ | ⟨i, ε, -, -, -, h⟩ | ⟨d, ε, -, -, hd, -, h⟩ |
    ⟨d, ε, -, -, hd, -, h⟩ | ⟨d, ε, -, -, hd, h⟩ | ⟨d, ε, -, -, hd, h⟩ |
    ⟨d, ε, -, -, hd, -, h⟩ | ⟨d, ε, -, -, hd, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact hI h
  · exact hI h
  · exact hIII (s := -1) (m := 2 * k + 1) hd h (by ring) (by ring)
  · exact hIII (s := -1) (m := 2 * k - 1) hd h (by ring) (by ring)
  · exact hIII (s := -1) (m := 2 * k - 1) hd h (by ring) (by ring)
  · exact hIII (s := -1) (m := 2 * k + 1) hd h (by ring) (by ring)
  · exact hIII (s := 1) (m := k + 2) hd h (by ring) (by ring)
  · exact hIII (s := 1) (m := k - 2) hd h (by ring) (by ring)
  · obtain ⟨a, ha⟩ := h.dvd
    exact ⟨-a, -(k + 1), by linear_combination ha⟩
  · obtain ⟨a, ha⟩ := h.dvd
    exact ⟨a, k - 1, by linear_combination -ha⟩
  · exact ⟨11, -(2 * k + 1), by linear_combination h⟩
  · exact ⟨11, -(2 * k + 1), by linear_combination h⟩

/-- A pair of the table belongs to a positive integer. -/
theorem pos {p : ℕ} {k : ℤ} (h : IsBergePair p k) : 0 < p := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  subst h0
  have hε (ε : ℤˣ) : -1 ≤ (ε : ℤ) := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  rcases h with ⟨-, -, h, -⟩ | ⟨i, ε, hi, hk, -, h⟩ | ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ |
    ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ | ⟨hk, h⟩ | ⟨hk, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
  any_goals exact absurd h (lt_irrefl 0)
  · push_cast at h
    nlinarith [hε ε]
  · have := zero_dvd_iff.1 (Int.modEq_zero_iff_dvd.1 h)
    nlinarith
  · have := zero_dvd_iff.1 (Int.modEq_zero_iff_dvd.1 h)
    have h1 : k = 1 ∨ 2 ≤ k := by omega
    rcases h1 with rfl | h1
    · norm_num at this
    · nlinarith
  all_goals
    push_cast at h
    nlinarith [sq_nonneg (4 * k + 1)]

end FurtherTheorems.BergeKnots.IsBergePair
