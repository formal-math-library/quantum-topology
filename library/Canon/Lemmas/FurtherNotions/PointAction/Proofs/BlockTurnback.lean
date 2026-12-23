/-
Planar matchings of two blocks of different sizes.
-/
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.Fusion

/-!
# Planar matchings of two blocks of different sizes

## Main results

* `FurtherNotions.PointAction.exists_block_turnback`: a planar matching of `a` points and `b` further
  points to their right, `a ≠ b`, joins two neighbours of one block.
-/

open Canon (PlanarMatching)
open Canon.PlanarMatching (rowMap rowMap_involutive rowMap_ne rowMap_not_separated)

namespace FurtherNotions.PointAction

/-- **A planar matching of two blocks** of different sizes joins two neighbours of one block. -/
theorem exists_block_turnback {a b : ℕ} (hab : a ≠ b) (m : PlanarMatching 0 (a + b)) :
    ∃ k k' : Fin (a + b), (k' : ℕ) = k + 1 ∧ ((k' : ℕ) < a ∨ a ≤ (k : ℕ)) ∧ rowMap m k = k' := by
  classical
  let T : Finset (Fin (a + b)) := Finset.univ.filter fun i =>
    i < rowMap m i ∧ ((rowMap m i : ℕ) < a ∨ a ≤ (i : ℕ))
  have hT : ∀ i, i ∈ T ↔ i < rowMap m i ∧ ((rowMap m i : ℕ) < a ∨ a ≤ (i : ℕ)) := fun i => by
    simp [T]
  have hne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hcross : ∀ i : Fin (a + b), (i : ℕ) < a ↔ a ≤ (rowMap m i : ℕ) := by
      intro i
      have h1 := (hT i).not.1 (by simp [h])
      have h2 := (hT (rowMap m i)).not.1 (by simp [h])
      rw [rowMap_involutive] at h2
      have h3 : i ≠ rowMap m i := (rowMap_ne m i).symm
      rcases lt_or_gt_of_ne h3 with h4 | h4
      · have : ¬((rowMap m i : ℕ) < a ∨ a ≤ (i : ℕ)) := fun h => h1 ⟨h4, h⟩
        omega
      · have : ¬((i : ℕ) < a ∨ a ≤ (rowMap m i : ℕ)) := fun h => h2 ⟨h4, h⟩
        omega
    have hinj := (rowMap_involutive m).injective
    refine hab (le_antisymm ?_ ?_)
    · have h1 : Function.Injective fun i : Fin a => (⟨rowMap m (Fin.castAdd b i) - a, by
          have := (hcross (Fin.castAdd b i)).1 i.2
          have := (rowMap m (Fin.castAdd b i)).2
          omega⟩ : Fin b) := fun i i' h => by
        have h2 := (hcross (Fin.castAdd b i)).1 i.2
        have h3 := (hcross (Fin.castAdd b i')).1 i'.2
        have h4 := congrArg Fin.val h
        exact Fin.castAdd_injective a b (hinj (Fin.ext (by dsimp only at h4; omega)))
      simpa using Fintype.card_le_of_injective _ h1
    · have h0 : ∀ i : Fin b, (rowMap m (Fin.natAdd a i) : ℕ) < a := fun i => by
        rw [hcross, rowMap_involutive]
        exact Nat.le_add_right a i
      have h1 : Function.Injective fun i : Fin b => (⟨rowMap m (Fin.natAdd a i), h0 i⟩ : Fin a) :=
        fun i i' h => by
          have h2 := congrArg Fin.val h
          exact Fin.natAdd_injective b a (hinj (Fin.ext h2))
      simpa using Fintype.card_le_of_injective _ h1
  obtain ⟨i, hi, hmin⟩ := T.exists_min_image (fun i => (rowMap m i : ℕ) - i) hne
  obtain ⟨h1, h2⟩ := (hT i).1 hi
  refine ⟨i, rowMap m i, ?_, h2, rfl⟩
  by_contra h3
  have h4 : (i : ℕ) + 1 < rowMap m i := by
    have : (i : ℕ) < rowMap m i := h1
    omega
  let j : Fin (a + b) := ⟨i + 1, h4.trans (rowMap m i).2⟩
  have h5 := rowMap_not_separated m i j
  have h6 := rowMap_not_separated m (rowMap m j) i
  rw [rowMap_involutive] at h6
  simp only [Fin.lt_def, show (j : ℕ) = i + 1 from rfl] at h5 h6
  have h7 : (rowMap m j : ℕ) ≠ i + 1 := fun h => rowMap_ne m j (Fin.ext h)
  have h8 : (rowMap m j : ℕ) ≠ i := fun h => h3 (congrArg Fin.val
    ((rowMap_involutive m j).symm.trans (congrArg (rowMap m) (Fin.ext h))).symm)
  have h9 : (rowMap m j : ℕ) ≠ rowMap m i := fun h => by
    have := congrArg Fin.val ((rowMap_involutive m).injective (Fin.ext h))
    simp [j] at this
  have h10 := hmin j ((hT j).2 ⟨Fin.lt_def.2 (by change (i : ℕ) + 1 < _; omega), by
    change _ ∨ a ≤ (i : ℕ) + 1; omega⟩)
  change _ ≤ (rowMap m j : ℕ) - (i + 1) at h10
  omega

end FurtherNotions.PointAction
