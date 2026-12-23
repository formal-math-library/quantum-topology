/-
The dilaton equation of vertices with marked points.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.StringEquation
import Canon.Lemmas.GromovWitten.AnyLift.MarksOfParts

/-!
# The dilaton equation of vertices with marked points

One marked point more, with `ψ`, multiplies the number of a vertex with a flag or a marked point by
`w₀ w₁ w₂` and by the Euler number `2 g - 2 + n`, the unstable vertices included.

## Main results

* `GromovWitten.AnyLift.markedNumber_one_cons`, `GromovWitten.AnyLift.markedVertex_one_cons`: the
  dilaton equation.
-/

noncomputable section

open Finset TopologicalVertex.HodgeSide

namespace GromovWitten.AnyLift

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- **The dilaton equation of a vertex** with a flag or a marked point. -/
theorem markedNumber_one_cons (g : ℕ) (w : Fin 3 → K) {m : ℕ} (z : Fin m → K) (k : Multiset ℕ)
    (h : 0 < m + k.card) :
    markedNumber g w z (1 ::ₘ k) =
      (∏ i, w i) * (2 * g - 2 + (m + k.card : ℕ)) * markedNumber g w z k := by
  have hd : ∀ e : Fin m → ℕ, ¬(g = 1 ∧ univ.val.map e + k = 0) := fun e he => by
    have := congrArg Multiset.card he.2
    rw [Multiset.card_add, Multiset.card_map, card_val, card_univ, Fintype.card_fin,
      Multiset.card_zero] at this
    omega
  obtain ⟨n, hn⟩ : ∃ n, m + k.card = n + 1 := ⟨m + k.card - 1, by omega⟩
  by_cases h1 : 1 < 2 * g + m + k.card
  · have hL := markedNumber_eq_sum (g := g) (N := 3 * g + m + k.card) w z (1 ::ₘ k)
      (by rw [Multiset.card_cons]; omega) (by rw [Multiset.card_cons]; omega)
    simp only [Multiset.add_cons, hodgeNumber_one_cons g _ (hd _), Multiset.card_add,
      Multiset.card_map, card_val, card_univ, Fintype.card_fin, Multiset.card_cons] at hL
    simp only [mul_left_comm _ (2 * (g : K) - 2 + _), ← mul_sum] at hL
    rw [hL]
    by_cases h2 : 2 < 2 * g + m + k.card
    · rw [markedNumber_eq_sum (N := 3 * g + m + k.card) w z k h2 (by omega), ← add_assoc m, hn,
        show (((n + 1 + 1 : ℕ) : ℤ) - 1) = (n + 1 : ℕ) by push_cast; ring,
        show (((n + 1 : ℕ) : ℤ) - 1) = (n : ℕ) by push_cast; ring, zpow_natCast, zpow_natCast]
      ring
    · obtain ⟨rfl, h3⟩ : g = 0 ∧ m + k.card = 2 := by omega
      norm_num [h3]
  · obtain rfl : g = 0 := by omega
    obtain ⟨rfl, hk⟩ | ⟨rfl, hk⟩ : m = 1 ∧ k.card = 0 ∨ m = 0 ∧ k.card = 1 := by omega
    · rw [Multiset.card_eq_zero.1 hk]
      norm_num [markedNumber, flagNumber_zero_one]
    · have hk0 : k ≠ 0 := fun h0 => by simp [h0] at hk
      norm_num [markedNumber, hk0, hk, hodgeNumber_one_cons 0 k fun h0 => hk0 h0.2]

/-- The dilaton equation in terms of the markings of the flags. -/
theorem markedVertex_one_cons (g : ℕ) (w : Fin 3 → K) (L : Multiset (Fin 3 × ℕ)) (k : Multiset ℕ)
    (h : 0 < L.card + k.card) :
    markedVertex g w L (1 ::ₘ k) =
      (∏ i, w i) * (2 * g - 2 + (L.card + k.card : ℕ)) * markedVertex g w L k := by
  rw [← L.length_toList] at h ⊢
  exact markedNumber_one_cons g w _ k h

end GromovWitten.AnyLift
