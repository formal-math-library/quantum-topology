import Canon.KnotsQuivers.CabledWord
import Canon.Lemmas.Braid.HMWords
import Canon.Other.Proofs.Lemmas.Braid.BlockCable

/-!
# Cables of braid words with blocks of given sizes

`Canon.BraidWord.blockCable w s` and `KnotsQuivers.labelledCableWord s w` replace the strand that
starts at each position `k` of a braid word by `s k` parallel strands.  At an inverse letter the two
words agree letter by letter; at a positive letter the crossings of the two blocks are listed row by
row in one word and column by column in the other.  So both words spell the same braid.

## Main results

* `Published3.Links.BlockCable.blockCable_agreement`
-/

namespace Published3.Links.BlockCable

open Braid Canon.BraidWord Canon.CableFormula Garside KnotsQuivers

variable {n : ℕ}

/-- The braid of a word is the value of its numbered letters in the generators. -/
theorem mk_eq_evalWord (w : List (Fin (n - 1) × Bool)) :
    BraidGroup.mk n (FreeGroup.mk w) =
      evalWord (BraidGroup.σNat n) (w.map fun y => (y.1.val, y.2)) := by
  induction w with
  | nil => exact map_one _
  | cons x w ih =>
    rw [List.map_cons, evalWord_cons, ← ih, ← List.singleton_append, ← FreeGroup.mul_mk, map_mul]
    obtain ⟨i, e⟩ := x
    have h : BraidGroup.mk n (FreeGroup.mk [(i, true)]) = BraidGroup.σNat n i :=
      (BraidGroup.σNat_of_lt i.isLt).symm
    cases e
    · rw [show FreeGroup.mk [(i, false)] = (FreeGroup.mk [(i, true)])⁻¹ from rfl, map_inv, h]
      rfl
    · rw [h]
      rfl

/-- The crossing of two blocks, as a list of descending words. -/
theorem blockCrossingWord_eq_flatMap (a p q : ℕ) :
    blockCrossingWord a p q =
      (List.range p).flatMap fun j => (List.range q).reverse.map fun k => (a + j + k, true) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [blockCrossingWord_succ_left, ih, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, descWord, List.range'_eq_map_range, ← List.map_reverse, List.map_map]
    rfl

/-- The numbered letters of the crossing of two neighbouring blocks. -/
theorem map_labelledLetter (l : Fin n → ℕ) (i : Fin (n - 1)) :
    (labelledLetter l i).map (fun y => (y.1.val, y.2)) =
      blockCrossingWord (blockStart l (Canon.BraidGroup.left i)) (l (Canon.BraidGroup.right i))
        (l (Canon.BraidGroup.left i)) := by
  rw [blockCrossingWord_eq_flatMap, ← List.map_coe_finRange_eq_range,
    ← List.map_coe_finRange_eq_range, List.flatMap_map, labelledLetter, List.map_flatMap]
  simp only [← List.map_reverse, List.map_map]
  rfl

/-- The inverse letters of a grid, row by row, are the inverse word of a crossing of two blocks. -/
theorem gridLetters_false (a p q : ℕ) :
    (gridLetters p q).map (fun k => (a + k, false)) = invWord (blockCrossingWord a p q) := by
  induction p generalizing a with
  | zero => rfl
  | succ p ih =>
    rw [blockCrossingWord_succ_left', gridLetters, List.map_append, List.map_map, rowLetters]
    have h := ih (a + 1)
    simp only [add_assoc] at h
    simp only [invWord, List.map_append, List.reverse_append, Function.comp_def] at h ⊢
    rw [h]
    simp [descWord, List.range'_eq_map_range]

/-- The positive letters of a grid, row by row, spell the crossing of two blocks. -/
theorem evalWord_gridLetters_true {G : Type*} [Group G] {σ : ℕ → G} {M : ℕ} (h : ArtinFamily σ M)
    {a p q : ℕ} (hM : a + p + q ≤ M + 1) :
    evalWord σ ((gridLetters p q).map fun k => (a + k, true)) =
      evalWord σ (blockCrossingWord a q p) := by
  induction p generalizing a with
  | zero => simp [gridLetters]
  | succ p ih =>
    rw [h.evalWord_blockCrossingWord_succ_right' (by omega), ← ih (by omega), gridLetters,
      List.map_append, List.map_map, evalWord_append, rowLetters, ← evalWord_ascWord, ascWord,
      List.range'_eq_map_range, List.map_map]
    simp only [Function.comp_def, add_assoc]

/-- Both cables of a letter spell the same braid. -/
theorem evalWord_blockGrid (s : Fin n → ℕ) (i : Fin (n - 1)) (e : Bool) :
    evalWord (BraidGroup.σNat (∑ k, s k)) (blockGrid s (i, e)) =
      evalWord (BraidGroup.σNat (∑ k, s k))
        (if e then (labelledLetter s i).map fun y => (y.1.val, y.2)
        else ((labelledLetter (s ∘ BraidGroup.adjSwap n i) i).map fun y =>
          (y.1.val, false)).reverse) := by
  have hg : blockGrid s (i, e) = (gridLetters (s (Canon.BraidGroup.left i))
      (s (Canon.BraidGroup.right i))).map fun k =>
        (blockStart s (Canon.BraidGroup.left i) + k, e) := by
    simp [blockGrid, Function.comp_def]
  rw [hg]
  cases e
  · have hsw : BraidGroup.adjSwap n i =
        Equiv.swap (Canon.BraidGroup.left i) (Canon.BraidGroup.right i) := rfl
    have hw := map_labelledLetter (s ∘ BraidGroup.adjSwap n i) i
    have hpos : ∀ y ∈ labelledLetter (s ∘ BraidGroup.adjSwap n i) i, y.2 = true := fun y hy =>
      (mem_blockCrossingWord (hw ▸ List.mem_map_of_mem hy)).2.2
    rw [hsw, blockStart_comp_swap s i (by simp [Fin.ext_iff, Canon.BraidGroup.left,
      Canon.BraidGroup.right]), Function.comp_apply, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right, ← hsw] at hw
    rw [gridLetters_false, ← hw, invWord, List.map_map, if_neg (by simp)]
    refine congrArg (fun l => evalWord _ (List.reverse l)) (List.map_congr_left fun y hy => ?_)
    simp [hpos y hy]
  · have h := add_le_sum s (Canon.BraidGroup.right i)
    rw [blockStart_right] at h
    rw [if_pos rfl, map_labelledLetter, evalWord_gridLetters_true (artinFamily_σNat _) (by omega)]

/-- The numbered letters of the two cables of a word spell the same braid. -/
theorem evalWord_blockLetters (w : List (Fin (n - 1) × Bool)) {s : Fin n → ℕ} {N : ℕ}
    (hN : ∑ k, s k = N) :
    evalWord (BraidGroup.σNat N) ((labelledCableWord s w).map fun y => (y.1.val, y.2)) =
      evalWord (BraidGroup.σNat N) (blockLetters w s) := by
  induction w generalizing s with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨i, e⟩ := x
    rw [blockLetters_cons, evalWord_append]
    have h := ih (s := s ∘ BraidGroup.adjSwap n i)
      ((Equiv.sum_comp (BraidGroup.adjSwap n i) s).trans hN)
    subst hN
    have h' : evalWord (BraidGroup.σNat (∑ k, s k)) (blockLetters w
        (s ∘ Equiv.swap (Canon.BraidGroup.left i) (Canon.BraidGroup.right i))) = _ := h.symm
    rw [evalWord_blockGrid, h', ← evalWord_append, labelledCableWord, List.map_append, List.map_map]
    cases e <;> simp [Function.comp_def]

/-- **Cables with blocks of given sizes.** The two cables of a braid word spell the same braid. -/
theorem blockCable_agreement (w : List (Fin (n - 1) × Bool)) (s : Fin n → ℕ) :
    BraidGroup.mk _ (FreeGroup.mk (labelledCableWord s w)) =
      BraidGroup.mk _ (FreeGroup.mk (blockCable w s)) := by
  rw [mk_eq_evalWord, mk_eq_evalWord, evalWord_blockLetters w rfl, ← natLetters_blockCable]
  rfl

end Published3.Links.BlockCable
