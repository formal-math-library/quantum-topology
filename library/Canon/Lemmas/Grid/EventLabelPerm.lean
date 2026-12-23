/-
The colours of the strands of a braid word, carried along its crossings.
-/
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.Grid.EventLabel

/-!
# The colours of the strands along a braid word

The jump of a crossing exchanges the colours of the two strands that cross.  Hence the jumps of
the crossings of a braid word carry the colours of the slots along the permutation of the
strands of the word: the slot in which a strand ends receives the colour of the slot in which
it starts.  In particular the colours return to themselves exactly if they are constant on the
cycles of that permutation.
-/

namespace Grid

namespace Events

variable {κ : Type*} {n : ℕ}

/-- The jump of a crossing exchanges the colours of the two strands that cross. -/
theorem labelStep_ofFn_unitJump (lab : Fin n → κ) (i : Fin (n - 1)) (b : Bool) :
    labelStep (List.ofFn lab) (unitJump (i.val, b)) =
      List.ofFn (lab ∘ Braid.BraidGroup.adjSwap n i) := by
  have hi : i.val + 1 < n := by omega
  apply List.ext_getElem?
  intro k
  have hR : (List.ofFn (lab ∘ Braid.BraidGroup.adjSwap n i))[k]? =
      if h : k < n then some (lab (if k = i.val then ⟨i.val + 1, hi⟩
        else if k = i.val + 1 then ⟨i.val, by omega⟩ else ⟨k, h⟩)) else none := by
    rw [List.getElem?_ofFn]
    split_ifs with h1 h2 h3
    · subst h2
      simp [Braid.BraidGroup.adjSwap]
    · subst h3
      simp [Braid.BraidGroup.adjSwap]
    · have a : (⟨k, h1⟩ : Fin n) ≠ ⟨i.val, by omega⟩ := fun e => h2 (Fin.mk.inj e)
      have a' : (⟨k, h1⟩ : Fin n) ≠ ⟨i.val + 1, hi⟩ := fun e => h3 (Fin.mk.inj e)
      simp [Braid.BraidGroup.adjSwap, Equiv.swap_apply_of_ne_of_ne a a']
    · rfl
  rw [hR]
  cases b
  · simp only [unitJump, labelStep, List.length_ofFn, Bool.false_eq_true, if_false]
    rw [dif_pos (by omega), List.getElem?_insertIdx, List.getElem?_eraseIdx,
      List.getElem?_eraseIdx]
    simp only [List.getElem?_ofFn, List.length_eraseIdx, List.length_ofFn, List.getElem_ofFn]
    by_cases h1 : k < i.val
    · have h1' : k < n := by omega
      simp [h1, h1', show k < i.val + 1 by omega, show k ≠ i.val by omega,
        show k ≠ i.val + 1 by omega]
    · by_cases h2 : k = i.val
      · subst h2
        simp [hi, show (i : ℕ) < n by omega]
      · by_cases h3 : k = i.val + 1
        · subst h3
          simp [hi, show (i : ℕ) < n by omega, show (i : ℕ) + 1 ≤ n - 1 by omega]
        · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
          have h4 : ¬ m < i.val := by omega
          have h5 : ¬ m + 1 < i.val + 1 := by omega
          have h6 : ¬ m = i.val := by omega
          have h7 : ¬ m + 1 = i.val := by omega
          simp [h4, h5, h6, h7]
  · simp only [unitJump, labelStep, List.length_ofFn, if_true]
    rw [dif_pos (by omega), List.getElem?_insertIdx, List.getElem?_eraseIdx,
      List.getElem?_eraseIdx]
    simp only [List.getElem?_ofFn, List.length_eraseIdx, List.length_ofFn, List.getElem_ofFn]
    by_cases h1 : k < i.val
    · have h1' : k < n := by omega
      simp [h1, h1', show k < i.val + 1 by omega, show k ≠ i.val by omega,
        show k ≠ i.val + 1 by omega]
    · by_cases h2 : k = i.val
      · subst h2
        simp [hi, show (i : ℕ) < n by omega, show (i : ℕ) ≤ n - 1 by omega]
      · by_cases h3 : k = i.val + 1
        · subst h3
          simp [hi, show (i : ℕ) < n by omega]
        · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
          have h4 : ¬ m < i.val + 1 := by omega
          have h5 : ¬ m + 1 < i.val := by omega
          have h6 : ¬ m = i.val := by omega
          have h7 : ¬ m + 1 = i.val := by omega
          simp [h4, h5, h6, h7]

/-- The jumps of the crossings of a braid word carry the colours of the slots along the
permutation of the strands of the word. -/
theorem labelsAfter_ofFn_map_unitJump (lab : Fin n → κ) (w : List (Fin (n - 1) × Bool)) :
    labelsAfter (List.ofFn lab) ((w.map (Prod.map Fin.val id)).map unitJump) =
      List.ofFn (lab ∘ ⇑(Braid.strandPerm w)⁻¹) := by
  induction w generalizing lab with
  | nil => simp [labelsAfter_nil]
  | cons a w ih =>
    rw [List.map_cons, List.map_cons, labelsAfter_cons, Prod.map_apply, id_eq,
      labelStep_ofFn_unitJump, ih, Braid.strandPerm_cons, mul_inv_rev]
    have h : (Braid.BraidGroup.adjSwap n a.1)⁻¹ = Braid.BraidGroup.adjSwap n a.1 :=
      Equiv.swap_inv _ _
    rw [h]
    rfl

/-- The jumps of the crossings of a braid word return the colours of the slots to themselves
exactly if the colours are constant on the cycles of the permutation of the strands. -/
theorem labelsAfter_ofFn_eq_self_iff (lab : Fin n → κ) (w : List (Fin (n - 1) × Bool)) :
    labelsAfter (List.ofFn lab) ((w.map (Prod.map Fin.val id)).map unitJump) = List.ofFn lab ↔
      ∀ k, lab (Braid.strandPerm w k) = lab k := by
  rw [labelsAfter_ofFn_map_unitJump, List.ofFn_inj]
  constructor
  · intro h k
    have := congrFun h (Braid.strandPerm w k)
    simpa using this.symm
  · intro h
    funext k
    have := h ((Braid.strandPerm w)⁻¹ k)
    simpa using this.symm

end Events

end Grid
