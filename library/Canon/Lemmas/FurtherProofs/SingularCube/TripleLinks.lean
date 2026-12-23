/-
The links before and after three successive changes.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Changes
import Canon.Lemmas.FurtherProofs.SingularCube.TripleTimes

/-!
# The links before and after three successive changes

Three successive changes in one ball lead back to the first picture.

## Main results

* `FurtherProofs.SingularCube.pictures_eq_of_add_three`: the pictures are the same.
* `FurtherProofs.SingularCube.IsTriple.exists_eq`: the number of the picture falls by three.
-/

namespace FurtherProofs.SingularCube

variable {n m : ℕ}

/-- The pictures of two links are the same, if three changes in one ball lie between them. -/
theorem pictures_eq_of_add_three {v u : Fin n → Fin (m + 1)} {k : Fin n} (hvu : (v k : ℕ) = u k + 3)
    (hvu' : ∀ l ≠ k, v l = u l) : pictures v = pictures u := funext fun l => by
  obtain rfl | hl := eq_or_ne l k
  · rw [pictures, pictures, hvu, Nat.cast_add]
    exact add_zero _
  · rw [pictures, pictures, hvu' l hl]

/-- A link after one change in a ball is the former one elsewhere. -/
private theorem eq_of_changes_eq {v u : Fin n → Fin (m + 1)} {x : Fin n × Fin m} (h : u ≤ v)
    (hx : changes v u = {x}) {l : Fin n} (hl : l ≠ x.1) : v l = u l := by
  by_contra h1
  have h2 : (u l : ℕ) < v l := (h l).lt_of_ne fun h => h1 h.symm
  have h3 : (l, (⟨u l, by omega⟩ : Fin m)) ∈ changes v u := mem_changes.2 ⟨le_rfl, h2⟩
  rw [hx, Finset.mem_singleton] at h3
  exact hl (congrArg Prod.fst h3)

/-- **Three successive changes** in the ball `k` end with the picture `b`. -/
theorem IsTriple.exists_eq {z z' : Fin n × Fin 4} {v w w' u : Fin n → Fin 6}
    (h : IsTriple z z' v w w' u) : ∃ (k : Fin n) (b : Fin 3), z = (k, b.succ) ∧
      z' = (k, b.castSucc) ∧ (v k : ℕ) = b + 3 ∧ (u k : ℕ) = b ∧ (∀ l ≠ k, v l = u l) ∧
        u ∈ tower 5 k := by
  obtain ⟨k, i⟩ := z
  obtain ⟨k', i'⟩ := z'
  obtain ⟨rfl, h1⟩ := Prod.mk.inj h.firstChange_eq
  have h2 : (i' : ℕ) + 1 = i := congrArg Fin.val h1
  refine ⟨k', ⟨i', by omega⟩, Prod.ext rfl (Fin.ext h2.symm), rfl, ?_, h.isDouble_last.eq,
    fun l hl => ?_, h.isDouble_last.happenBetween.right_mem⟩
  · exact h.isDouble_first.eq_add_two.trans (by dsimp only; omega)
  · exact (eq_of_changes_eq h.lt_first.le h.changes_first hl).trans
      ((eq_of_changes_eq h.lt_second.le h.changes_second hl).trans
        (eq_of_changes_eq h.lt_third.le h.changes_third hl))

end FurtherProofs.SingularCube
