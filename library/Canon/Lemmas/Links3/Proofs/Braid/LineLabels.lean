import Canon.Lemmas.Links3.Proofs.Braid.BlockWordLetters
import Canon.Lemmas.Links3.Proofs.Braid.PosPerm
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidLine.Cable

/-!
# Braid words on lines of labels

A proof of the library lets a braid word act on a line of labels.  The labels above the word are
those below it, composed with the official permutation of the braid.  When each label stands for a
block of strands, the word of the strands spells the braid of the official cable.

## Main results

* `Published3.Links.LineLabels.top_ofFn`: the labels above a word.
* `Published3.Links.LineLabels.blockWord_agreement`: the word of blocks.
-/

namespace Published3.Links.LineLabels

open Braid Canon.BraidWord Canon.CableFormula Canon.SlicedTangle Garside KnotsQuivers

variable {α β : Type*} {n : ℕ}

/-- The line above one crossing. -/
private theorem swapAt_ofFn (l : Fin n → α) (i : Fin (n - 1)) :
    swapAt (List.ofFn l) i = List.ofFn (l ∘ BraidGroup.adjSwap n i) := by
  refine List.ext_getElem? fun k => ?_
  have hi := i.isLt
  rw [getElem?_swapAt _ _ _ (by rw [List.length_ofFn]; omega)]
  by_cases hk : k < n
  · have h : Equiv.swap (i : ℕ) (i + 1) k = BraidGroup.adjSwap n i ⟨k, hk⟩ := by
      simp only [BraidGroup.adjSwap, Equiv.swap_apply_def, Fin.ext_iff]
      split_ifs <;> rfl
    simp [h, hk]
  · have h : Equiv.swap (i : ℕ) (i + 1) k = k :=
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    simp [h, hk]

/-- **The labels above a braid word** are those below it, composed with the permutation of the
braid. -/
theorem top_ofFn (l : Fin n → α) (w : List (Fin (n - 1) × Bool)) :
    Canon.BraidLine.top (List.ofFn l) (PosPerm.letters w) =
      List.ofFn (l ∘ BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w))) := by
  induction w generalizing l with
  | nil =>
    rw [show BraidGroup.mk n (FreeGroup.mk []) = 1 from map_one _, map_one]
    rfl
  | cons x w ih =>
    rw [PosPerm.toPerm_mk_cons]
    exact (congrArg (Canon.BraidLine.top · (PosPerm.letters w)) (swapAt_ofFn l x.1)).trans (ih _)

/-- The word of blocks and the official cable have the same value in the Artin generators. -/
private theorem evalWord_blockWord (B : α → List β) (l : Fin n → α)
    (w : List (Fin (n - 1) × Bool)) {N : ℕ} (hN : ∑ k, (B (l k)).length = N) :
    evalWord (BraidGroup.σNat N) (Canon.BraidLine.blockWord B (List.ofFn l) (PosPerm.letters w)) =
      evalWord (BraidGroup.σNat N) (blockLetters w fun k => (B (l k)).length) := by
  induction w generalizing l with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨i, e⟩ := x
    have hi := i.isLt
    have hle := add_le_sum (fun k => (B (l k)).length) (Canon.BraidGroup.right i)
    rw [blockStart_right, hN] at hle
    have htake : (((List.ofFn l).take i).flatMap B).length =
        blockStart (fun k => (B (l k)).length) (Canon.BraidGroup.left i) := by
      rw [List.length_flatMap, List.map_take, List.map_ofFn, List.sum_take_ofFn, blockStart]
      refine Finset.sum_congr (Finset.ext fun k => ?_) fun _ _ => rfl
      simp [Fin.lt_def, Canon.BraidGroup.left]
    have hget (j : Fin n) : ((List.ofFn l).map fun a => (B a).length).getD j 0 =
        (B (l j)).length := by
      simp [List.getD_eq_getElem?_getD]
    have hword : Canon.BraidLine.blockWord B (List.ofFn l) (PosPerm.letters ((i, e) :: w)) =
        ((revGrid (B (l (Canon.BraidGroup.right i))).length
          (B (l (Canon.BraidGroup.left i))).length).map fun k =>
            (blockStart (fun k => (B (l k)).length) (Canon.BraidGroup.left i) + k, e)) ++
          Canon.BraidLine.blockWord B (List.ofFn (l ∘ BraidGroup.adjSwap n i))
            (PosPerm.letters w) := by
      have hl := hget (Canon.BraidGroup.left i)
      have hr := hget (Canon.BraidGroup.right i)
      dsimp only [Canon.BraidGroup.left, Canon.BraidGroup.right] at hl hr
      rw [show PosPerm.letters ((i, e) :: w) = ((i : ℕ), e) :: PosPerm.letters w from rfl,
        Canon.BraidLine.blockWord, htake, swapAt_ofFn, hl, hr, Canon.BraidLine.shift,
        List.map_map]
      rfl
    have hblock : blockGrid (fun k => (B (l k)).length) (i, e) =
        (gridLetters (B (l (Canon.BraidGroup.left i))).length
          (B (l (Canon.BraidGroup.right i))).length).map fun k =>
            (blockStart (fun k => (B (l k)).length) (Canon.BraidGroup.left i) + k, e) := by
      rw [blockGrid, List.map_map]
      rfl
    rw [hword, evalWord_append, blockLetters_cons, evalWord_append, hblock,
      BlockWordLetters.evalWord_revGrid (artinFamily_σNat N) (by omega), ih (l ∘ _)
        ((Equiv.sum_comp (BraidGroup.adjSwap n i) fun k => (B (l k)).length).trans hN)]
    rfl

/-- **Words of blocks.** If each label of a line stands for a block of strands, the word of the
strands spells the braid of the official cable, whose labels are the sizes of the blocks. -/
theorem blockWord_agreement (B : α → List β) (l : Fin n → α) (w : List (Fin (n - 1) × Bool)) :
    evalWord (BraidGroup.σNat (∑ k, (B (l k)).length))
        (Canon.BraidLine.blockWord B (List.ofFn l) (PosPerm.letters w)) =
      BraidGroup.mk _ (FreeGroup.mk (labelledCableWord (fun k => (B (l k)).length) w)) := by
  rw [evalWord_blockWord B l w rfl, BlockCable.mk_eq_evalWord,
    BlockCable.evalWord_blockLetters w rfl]

end Published3.Links.LineLabels
