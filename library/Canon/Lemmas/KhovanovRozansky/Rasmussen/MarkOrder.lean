import Canon.Lemmas.KhovanovRozansky.Rasmussen.CubeHomology

/-!
# The marks of a closed braid in the order of the tensor factors

The normal form `rowPieces` of the level wiring of the closed braid of a word `w` lists its
tensor factors in the order: the letters of the word, then the marks that are not second marks of
letters, in increasing order. Counting the marks in this order gives a bijection from an initial
segment of the natural numbers to the marks, which is the reordering of the variables of the
exterior powers between the two normal forms.

## Main results

* `KhovanovRozansky.Rasmussen.mem_plainMarks`: the marks listed by `plainMarks` are those that
  are not second marks.
* `KhovanovRozansky.Rasmussen.exists_markEquiv`: the marks in the order of the tensor factors.
* `KhovanovRozansky.Rasmussen.plainMarks_ne_nil`: a word with a letter has a mark that is not a
  second mark.
-/

namespace KhovanovRozansky

namespace Rasmussen

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- A mark is listed in `plainMarks` exactly when it is not the second mark of a letter. -/
theorem mem_plainMarks {r : Mark w} : r ∈ plainMarks w ↔ ∀ j, r ≠ secondMark w j := by
  simp [plainMarks]

/-- The list `plainMarks` has no repetition. -/
theorem nodup_plainMarks : (plainMarks w).Nodup :=
  Finset.sort_nodup _ _

/-- The marks in the order of the tensor factors of `rowPieces`, counted from the front: the
second marks of the letters, then the marks that are not second marks in increasing order. -/
theorem exists_markEquiv :
    ∃ σ : Fin ((plainMarks w).length + w.length) ≃ Mark w,
      (∀ i : Fin w.length, σ (Fin.castLE (Nat.le_add_left _ _) i) = secondMark w i) ∧
      ∀ q : Fin (plainMarks w).length,
        σ ⟨w.length + q, by have := q.isLt; omega⟩ = (plainMarks w).get q := by
  classical
  let f : Fin ((plainMarks w).length + w.length) → Mark w := fun k =>
    if h : k.val < w.length then secondMark w ⟨k.val, h⟩
    else (plainMarks w).get ⟨k.val - w.length, by have := k.isLt; omega⟩
  have hf1 : ∀ i : Fin w.length, f (Fin.castLE (Nat.le_add_left _ _) i) = secondMark w i := by
    intro i
    have h : (Fin.castLE (Nat.le_add_left w.length (plainMarks w).length) i).val < w.length :=
      i.isLt
    simp only [f, dif_pos h]
    rfl
  have hf2 : ∀ q : Fin (plainMarks w).length,
      f ⟨w.length + q, by have := q.isLt; omega⟩ = (plainMarks w).get q := by
    intro q
    have h : ¬ w.length + q.val < w.length := by omega
    simp only [f, dif_neg h]
    congr 1
    exact Fin.ext (by simp)
  have hinj : Function.Injective f := by
    intro k k' hk
    by_cases h : k.val < w.length <;> by_cases h' : k'.val < w.length
    · simp only [f, dif_pos h, dif_pos h'] at hk
      have hkk : (⟨k.val, h⟩ : Fin w.length) = ⟨k'.val, h'⟩ := secondMark_injective w hk
      exact Fin.ext (Fin.mk.inj hkk)
    · simp only [f, dif_pos h, dif_neg h'] at hk
      exact absurd hk.symm ((mem_plainMarks w).1 (List.get_mem _ _) _)
    · simp only [f, dif_neg h, dif_pos h'] at hk
      exact absurd hk ((mem_plainMarks w).1 (List.get_mem _ _) _)
    · simp only [f, dif_neg h, dif_neg h'] at hk
      have := congrArg Fin.val ((nodup_plainMarks w).get_inj_iff.1 hk)
      simp only at this
      exact Fin.ext (by omega)
  have hsurj : Function.Surjective f := by
    intro r
    by_cases hr : ∀ j, r ≠ secondMark w j
    · obtain ⟨q, hq⟩ := List.mem_iff_get.1 ((mem_plainMarks w).2 hr)
      exact ⟨⟨w.length + q, by have := q.isLt; omega⟩, (hf2 q).trans hq⟩
    · push Not at hr
      obtain ⟨j, rfl⟩ := hr
      exact ⟨Fin.castLE (Nat.le_add_left _ _) j, hf1 j⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf1, hf2⟩

/-- If the word has a letter, some mark is not a second mark: a mark of the level `0`. -/
theorem plainMarks_ne_nil (h : w ≠ []) : plainMarks w ≠ [] := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h
  have hm : 0 < m := by have := a.1.isLt; omega
  exact List.ne_nil_of_mem ((mem_plainMarks _).2 fun j => (secondMark_ne_zero _ ⟨0, hm⟩ j).symm)

end Rasmussen

end KhovanovRozansky
