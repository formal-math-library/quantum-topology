/-
The weights on the ladders of two and three letters `E`.
-/
import Canon.Lemmas.FoamCategories.Foamation.DiagramFoam

/-!
# Weights on short words of `E`

* `FoamCat.isBounded_E_iff`: when `E_i` leads to a bounded weight, in terms of the labels.
* `FoamCat.exists_cut_three`, `FoamCat.exists_cut_four`: the labels of three and four uprights.
* `FoamCat.wordBounded_reversed`: if `E_i E_j E_l` and `E_l E_j E_i` go through bounded weights
  and `i ≠ l`, so does every order of the three letters.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {m n : ℕ} {lam : Fin m → ℤ}

/-- The weight after `E_i`, entry by entry. -/
theorem act_E_apply (i : Fin (m - 1)) (lam : Fin m → ℤ) (a : Fin m) :
    act (glRoot m) (1, i) lam a =
      lam a + if (a : ℕ) = i then 1 else if (a : ℕ) = i + 1 then -1 else 0 := by
  have h : act (glRoot m) (1, i) lam a = lam a + signedRoot 1 i a := rfl
  rw [h, signedRoot_apply]
  rfl

/-- Two letters `E` commute on weights. -/
theorem act_E_comm (i j : Fin (m - 1)) (lam : Fin m → ℤ) :
    act (glRoot m) (1, i) (act (glRoot m) (1, j) lam) =
      act (glRoot m) (1, j) (act (glRoot m) (1, i) lam) :=
  add_right_comm _ _ _

/-- `E_i` leads from a bounded weight to a bounded one when the left upright is not full and the
right one is not empty. -/
theorem isBounded_E_iff {i : Fin (m - 1)} {L R : List ℕ} {a b : ℕ} (hi : L.length = i)
    (hd : labels lam = L ++ a :: b :: R) (h : IsBounded n lam) :
    IsBounded n (act (glRoot m) (1, i) lam) ↔ a + 1 ≤ n ∧ 1 ≤ b := by
  obtain ⟨-, ha, hb, -⟩ := toNat_of_cut hi hd
  have hl := h (leftUpright i)
  have hr := h (rightUpright i)
  constructor
  · intro h'
    have hl' := h' (leftUpright i)
    have hr' := h' (rightUpright i)
    simp only [act_E_apply, leftUpright, rightUpright] at hl' hr' ha hb hl hr
    simp only [Nat.succ_ne_self, ↓reduceIte] at hl' hr'
    omega
  · intro h' p
    have hp := h p
    rw [act_E_apply]
    split_ifs with h₁ h₂
    · obtain rfl : p = leftUpright i := Fin.ext h₁
      omega
    · obtain rfl : p = rightUpright i := Fin.ext h₂
      omega
    · omega

/-- A word of two letters goes through bounded weights when three weights are bounded. -/
theorem wordBounded_two_iff {i j : Fin (m - 1)} :
    WordBounded n [((1 : ℤˣ), i), (1, j)] lam ↔
      IsBounded n lam ∧ IsBounded n (act (glRoot m) (1, j) lam) ∧
        IsBounded n (act (glRoot m) (1, i) (act (glRoot m) (1, j) lam)) := by
  simp [WordBounded, Translation.Good, wordAct_cons, wordAct_nil, and_assoc]

/-- A word of three letters goes through bounded weights when four weights are bounded. -/
theorem wordBounded_three_iff {i j l : Fin (m - 1)} :
    WordBounded n [((1 : ℤˣ), i), (1, j), (1, l)] lam ↔
      IsBounded n lam ∧ IsBounded n (act (glRoot m) (1, l) lam) ∧
        IsBounded n (act (glRoot m) (1, j) (act (glRoot m) (1, l) lam)) ∧
        IsBounded n
          (act (glRoot m) (1, i) (act (glRoot m) (1, j) (act (glRoot m) (1, l) lam))) := by
  simp [WordBounded, Translation.Good, wordAct_cons, wordAct_nil, and_assoc]

/-- If both orders of three letters with different ends go through bounded weights, so do the
weights between them. -/
theorem isBounded_between {i j l : Fin (m - 1)} (hil : i ≠ l)
    (hx : WordBounded n [((1 : ℤˣ), i), (1, j), (1, l)] lam)
    (hy : WordBounded n [((1 : ℤˣ), l), (1, j), (1, i)] lam) :
    IsBounded n (act (glRoot m) (1, j) lam) ∧
      IsBounded n (act (glRoot m) (1, i) (act (glRoot m) (1, l) lam)) := by
  obtain ⟨h₀, hl, hjl, hijl⟩ := wordBounded_three_iff.1 hx
  obtain ⟨-, hi, hji, -⟩ := wordBounded_three_iff.1 hy
  have hne : (i : ℕ) ≠ l := fun h => hil (Fin.ext h)
  constructor <;> intro p <;> have := h₀ p <;> have := hl p <;> have := hjl p <;>
    have := hijl p <;> have := hi p <;> have := hji p <;>
    simp only [act_E_apply] at * <;> split_ifs at * <;> omega

/-- If both orders of three letters with different ends go through bounded weights, so do the
other four orders. -/
theorem wordBounded_reversed {i j l : Fin (m - 1)} (hil : i ≠ l)
    (hx : WordBounded n [((1 : ℤˣ), i), (1, j), (1, l)] lam)
    (hy : WordBounded n [((1 : ℤˣ), l), (1, j), (1, i)] lam) :
    WordBounded n [((1 : ℤˣ), i), (1, l), (1, j)] lam ∧
      WordBounded n [((1 : ℤˣ), j), (1, i), (1, l)] lam ∧
      WordBounded n [((1 : ℤˣ), j), (1, l), (1, i)] lam ∧
      WordBounded n [((1 : ℤˣ), l), (1, i), (1, j)] lam := by
  obtain ⟨hj, hil'⟩ := isBounded_between hil hx hy
  obtain ⟨h₀, hl, hjl, hijl⟩ := wordBounded_three_iff.1 hx
  obtain ⟨-, hi, hji, hlji⟩ := wordBounded_three_iff.1 hy
  simp only [wordBounded_three_iff]
  refine ⟨⟨h₀, hj, ?_, ?_⟩, ⟨h₀, hl, hil', ?_⟩, ⟨h₀, hi, ?_, ?_⟩, h₀, hj, ?_, ?_⟩
  · rwa [act_E_comm]
  · rwa [act_E_comm l j]
  · rwa [act_E_comm j i]
  · rwa [act_E_comm]
  · rwa [act_E_comm l i, act_E_comm j i]
  · rwa [act_E_comm]
  · rwa [act_E_comm i j]

/-- The labels around three uprights from `i` on. -/
theorem exists_cut_three {i j : Fin (m - 1)} (hij : (j : ℕ) = i + 1) :
    ∃ L a b c R, labels lam = L ++ a :: b :: c :: R ∧ L.length = (i : ℕ) :=
  ⟨_, _, _, _, _, labels_eq_cut₃ lam i (by omega), by simp [labels]; omega⟩

/-- The labels around four uprights from `i` on. -/
theorem exists_cut_four {i j : Fin (m - 1)} (hij : (j : ℕ) = i + 2) :
    ∃ L a b c d R, labels lam = L ++ a :: b :: c :: d :: R ∧ L.length = (i : ℕ) := by
  obtain ⟨L, a, b, c, R, hd, hi⟩ := exists_cut_three (lam := lam) (i := i)
    (j := ⟨i + 1, by omega⟩) rfl
  have hl : R ≠ [] := by
    intro hR
    have e := congrArg List.length hd
    simp [labels, hR, hi] at e
    omega
  obtain ⟨d, R', rfl⟩ := List.exists_cons_of_ne_nil hl
  exact ⟨L, a, b, c, d, R', hd, hi⟩

end FoamCat
