/-
Rungs on the uprights listed from the left.
-/
import Canon.FoamCategories.Sl2.LadderWeb
import Mathlib.Data.List.OfFn

/-!
# Rungs on listed labels

Any two labels of neighbouring uprights are turned by one rung into any two others with the same
sum.  With the list of all labels from the left this gives the moves by which link diagrams are
drawn on uprights: exchanging neighbours, turning `2, 0` into `1, 1` and back.

## Main results

* `FoamCat.Sl2.exists_rung`: the rung.
-/

namespace FoamCat.Sl2

variable {m : ℕ}

/-- Two neighbouring labels are turned by one rung into any two other labels with the same
sum. -/
theorem exists_rung {ℓ : Labels m} {u v : List (Fin 3)} {a b a' b' : Fin 3}
    (hℓ : List.ofFn ℓ = u ++ a :: b :: v) (hsum : (a : ℕ) + b = a' + b') (hne : a ≠ a') :
    ∃ (l : Rung m) (ℓ' : Labels m), l.act (some ℓ) = some ℓ' ∧ (l.step.2 : ℕ) = u.length ∧
      List.ofFn ℓ' = u ++ a' :: b' :: v := by
  have hlen := congrArg List.length hℓ
  simp only [List.length_ofFn, List.length_append, List.length_cons] at hlen
  have hget : ∀ (k : ℕ) (hk : k < m), ℓ ⟨k, hk⟩ = (u ++ a :: b :: v)[k]'(by simp; omega) :=
    fun k hk => by simp [← hℓ]
  have hne' : (a : ℕ) ≠ a' := fun e => hne (Fin.ext e)
  have := a.isLt
  have := a'.isLt
  have := b'.isLt
  let i : Fin (m - 1) := ⟨u.length, by omega⟩
  let L : Fin m := ⟨u.length, by omega⟩
  let R : Fin m := ⟨u.length + 1, by omega⟩
  have hL : ℓ L = a := by simp [L, hget]
  have hR : ℓ R = b := by simp [R, hget, List.getElem_append_right]
  obtain ⟨l, s, t, hstep, hs, ht, hst, hd⟩ : ∃ (l : Rung m) (s t : Fin m), l.step.2 = i ∧
      l.step.source = s ∧ l.step.target = t ∧
      ((s = R ∧ t = L) ∨ (s = L ∧ t = R)) ∧
      ((s = R ∧ (a : ℕ) + l.label = a') ∨ (s = L ∧ (a' : ℕ) + l.label = a)) := by
    rcases Nat.lt_or_ge (a : ℕ) a' with h | h
    · rcases (show (a : ℕ) + 1 = a' ∨ (a : ℕ) + 2 = a' by omega) with h1 | h2
      · exact ⟨.single (1, i), R, L, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, h1⟩⟩
      · exact ⟨.double (1, i), R, L, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, h2⟩⟩
    · rcases (show (a' : ℕ) + 1 = a ∨ (a' : ℕ) + 2 = a by omega) with h1 | h2
      · exact ⟨.single (-1, i), L, R, rfl, rfl, rfl, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, h1⟩⟩
      · exact ⟨.double (-1, i), L, R, rfl, rfl, rfl, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, h2⟩⟩
  have hLR : L ≠ R := fun e => by simp [L, R] at e
  have h : l.label ≤ (ℓ l.step.source : ℕ) ∧ (ℓ l.step.target : ℕ) + l.label ≤ 2 := by
    rw [hs, ht]
    rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hL, hR] <;>
      rcases hd with ⟨e, hd⟩ | ⟨e, hd⟩
    all_goals first
      | exact absurd e hLR
      | exact absurd e.symm hLR
      | omega
  refine ⟨l, _, by rw [Rung.act, dif_pos h], by rw [hstep], ?_⟩
  refine List.ext_getElem (by simp; omega) fun k h₁ h₂ => ?_
  simp only [List.length_ofFn] at h₁
  rw [List.getElem_ofFn]
  apply Fin.ext
  simp only [hs, ht]
  by_cases hkL : (⟨k, h₁⟩ : Fin m) = L
  · rw [hkL]
    obtain rfl : k = u.length := congrArg Fin.val hkL
    rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hd with ⟨-, hd⟩ | ⟨e, -⟩
      · simp [hL, hd]
      · exact absurd e.symm hLR
    · rcases hd with ⟨e, -⟩ | ⟨-, hd⟩
      · exact absurd e hLR
      · simp [Function.update_of_ne hLR, hL, ← hd]
  by_cases hkR : (⟨k, h₁⟩ : Fin m) = R
  · rw [hkR]
    obtain rfl : k = u.length + 1 := congrArg Fin.val hkR
    rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hd with ⟨-, hd⟩ | ⟨e, -⟩
      · simp [Function.update_of_ne hLR.symm, hR, List.getElem_append_right]
        omega
      · exact absurd e.symm hLR
    · rcases hd with ⟨e, -⟩ | ⟨-, hd⟩
      · exact absurd e hLR
      · simp [hR, List.getElem_append_right]
        omega
  have hk : (⟨k, h₁⟩ : Fin m) ≠ s ∧ (⟨k, h₁⟩ : Fin m) ≠ t := by
    rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hkR, hkL⟩
    · exact ⟨hkL, hkR⟩
  rw [Function.update_of_ne hk.2, Function.update_of_ne hk.1, hget k h₁]
  rcases Nat.lt_or_ge k u.length with h' | h'
  · rw [List.getElem_append_left h', List.getElem_append_left h']
  · obtain ⟨j, rfl⟩ : ∃ j, k = u.length + 2 + j := by
      have h1 : k ≠ u.length := fun e => hkL (Fin.ext e)
      have h2 : k ≠ u.length + 1 := fun e => hkR (Fin.ext e)
      exact ⟨k - u.length - 2, by omega⟩
    simp [List.getElem_append_right, Nat.add_assoc, show 2 + j = j + 2 by omega]

end FoamCat.Sl2
