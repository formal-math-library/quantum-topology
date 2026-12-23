import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.LowerThom

/-!
# The number of entries below the diagonal

The matrices of the edges of a web have as many entries below the diagonal for one order of the
lines as for any other.

## Main results

* `FurtherNotions.WebsterWilliamson.natCard_lowerEntry`
-/

open WebsterWilliamson

namespace FurtherNotions.WebsterWilliamson

variable {N : ℕ} {W : Web N} {ρ : W.Edge → Fin N → ℕ}

/-- The number of entries below the diagonal is the same for all orders of the lines. -/
theorem natCard_lowerEntry
    (hρ : ∀ x i j, W.edge x i = W.edge x j → ρ x i = ρ x j → i = j) :
    Nat.card (LowerEntry ρ) = Nat.card (LowerEntry (W := W) fun _ i ↦ (i : ℕ)) :=
  Nat.card_congr
    { toFun p := if h : p.1.2.2 < p.1.2.1 then ⟨p.1, p.2.1, h⟩ else
        ⟨(p.1.1, p.1.2.swap), p.2.1.symm, (not_lt.1 h).lt_of_ne fun e ↦ p.2.2.ne' (by rw [e])⟩
      invFun p := if h : ρ p.1.1 p.1.2.2 < ρ p.1.1 p.1.2.1 then ⟨p.1, p.2.1, h⟩ else
        ⟨(p.1.1, p.1.2.swap), p.2.1.symm, (not_lt.1 h).lt_of_ne fun e ↦
          p.2.2.ne' (congrArg Fin.val (hρ _ _ _ p.2.1 e))⟩
      left_inv := by
        rintro ⟨⟨x, i, j⟩, h₁, h₂⟩
        by_cases h : j < i
        · simp [h, show ρ x j < ρ x i from h₂]
        · simp [h, (show ρ x j < ρ x i from h₂).not_gt]
      right_inv := by
        rintro ⟨⟨x, i, j⟩, h₁, h₂⟩
        by_cases h : ρ x j < ρ x i
        · simp [h, show j < i from h₂]
        · simp [h, (show j < i from h₂).not_gt] }

end FurtherNotions.WebsterWilliamson
