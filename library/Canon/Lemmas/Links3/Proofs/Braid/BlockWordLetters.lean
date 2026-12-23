import Canon.Lemmas.Links3.Proofs.Braid.BlockCable
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Block.WordMap

/-!
# Words of blocks of strands

`Canon.BraidWord.blockWordLetters B c w` replaces the strand of a braid word that has the label `k`
by a block of strands, as many as the row `B k` has ends.  It spells the same braid as the official
cable `KnotsQuivers.labelledCableWord`.

## Main results

* `Published3.Links.BlockWordLetters.blockWordLetters_agreement`
-/

namespace Published3.Links.BlockWordLetters

open Braid Canon.BraidWord Canon.CableFormula Canon.SlicedTangle Garside KnotsQuivers

section Grid

variable {G : Type*} [Group G] {σ : ℕ → G} {M : ℕ}

/-- The inverses of a family of Artin generators satisfy the same relations. -/
theorem artinFamily_inv (h : ArtinFamily σ M) : ArtinFamily (fun i => (σ i)⁻¹) M where
  comm i j hij hj := by
    rw [← mul_inv_rev, ← mul_inv_rev, h.comm i j hij hj]
  braid i hi := by
    rw [← mul_inv_rev, ← mul_inv_rev, ← mul_inv_rev, ← mul_inv_rev, ← mul_assoc, ← mul_assoc,
      h.braid i hi]

/-- Inverse letters have the value of letters in the inverse generators. -/
theorem evalWord_map_false (l : List ℕ) (a : ℕ) :
    evalWord σ (l.map fun k => (a + k, false)) =
      evalWord (fun i => (σ i)⁻¹) (l.map fun k => (a + k, true)) := by
  induction l with
  | nil => rfl
  | cons k l ih => rw [List.map_cons, List.map_cons, evalWord_cons, evalWord_cons, ih]; rfl

/-- The grid of two blocks read from the other side is the crossing of the blocks. -/
theorem map_revGrid (a p q : ℕ) :
    (revGrid p q).map (fun k => (a + k, true)) = blockCrossingWord a p q := by
  rw [BlockCable.blockCrossingWord_eq_flatMap]
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [revGrid_succ, List.map_append, ih, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, List.map_map]
    refine congrArg _ (List.ext_getElem (by simp) fun i h₁ h₂ => ?_)
    simp at h₁ h₂ ⊢
    omega

/-- The two grids of the crossings of two blocks have the same value. -/
theorem evalWord_revGrid (h : ArtinFamily σ M) {a p q : ℕ} (hM : a + p + q ≤ M + 1) (e : Bool) :
    evalWord σ ((revGrid p q).map fun k => (a + k, e)) =
      evalWord σ ((gridLetters q p).map fun k => (a + k, e)) := by
  cases e
  · rw [evalWord_map_false, evalWord_map_false, map_revGrid,
      BlockCable.evalWord_gridLetters_true (artinFamily_inv h) (by omega)]
  · rw [map_revGrid, BlockCable.evalWord_gridLetters_true h (by omega)]

end Grid

universe u

variable {κ : Type u} {κ' : Type*} (B : κ → List (Canon.TangleEnd κ')) {n : ℕ}

/-- The number of strands in the blocks before a place. -/
theorem length_take_upEnds (c : Fin (n + 1) → κ) (i : Fin n) :
    (((upEnds c).take i).flatMap fun e => B e.1).length =
      blockStart (fun k => (B (c k)).length) (Canon.BraidGroup.left (n := n + 1) i) := by
  rw [List.length_flatMap, upEnds_eq_ofFn, List.map_take, List.map_ofFn, List.sum_take_ofFn,
    blockStart]
  refine Finset.sum_congr (Finset.ext fun k => ?_) fun _ _ => rfl
  simp [Fin.lt_def, Canon.BraidGroup.left]

/-- The word of blocks and the official cable have the same value in the Artin generators. -/
theorem evalWord_blockWordLetters (w : Canon.BraidWord (n + 1)) (c : Fin (n + 1) → κ) {N : ℕ}
    (hN : ∑ k, (B (c k)).length = N) :
    evalWord (BraidGroup.σNat N) (blockWordLetters B c w) =
      evalWord (BraidGroup.σNat N)
        ((labelledCableWord (n := n + 1) (fun k => (B (c k)).length) w).map
          fun y => (y.1.val, y.2)) := by
  rw [BlockCable.evalWord_blockLetters w hN]
  induction w generalizing c with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨i, e⟩ := l
    have hN' : ∑ k, (B (coloursAbove c i k)).length = N :=
      (Equiv.sum_comp (Equiv.swap i.castSucc i.succ) fun k => (B (c k)).length).trans hN
    have hle := add_le_sum (fun k => (B (c k)).length) (Canon.BraidGroup.right (n := n + 1) i)
    rw [blockStart_right, hN] at hle
    simp only [show Canon.BraidGroup.left (n := n + 1) i = i.castSucc from rfl,
      show Canon.BraidGroup.right (n := n + 1) i = i.succ from rfl] at hle
    have hM : blockStart (fun k => (B (c k)).length) (Canon.BraidGroup.left (n := n + 1) i) +
        (B (c i.succ)).length + (B (c i.castSucc)).length ≤ N - 1 + 1 := by
      simp only [show Canon.BraidGroup.left (n := n + 1) i = i.castSucc from rfl]
      omega
    have hgrid : letterGrid B c (i, e) = (revGrid (B (c i.succ)).length
        (B (c i.castSucc)).length).map fun k => (blockStart (fun k => (B (c k)).length)
          (Canon.BraidGroup.left (n := n + 1) i) + k, e) := by
      rw [letterGrid, length_take_upEnds, List.map_map]
      rfl
    have hblock : blockGrid (n := n + 1) (fun k => (B (c k)).length) (i, e) =
        (gridLetters (B (c i.castSucc)).length (B (c i.succ)).length).map fun k =>
          (blockStart (fun k => (B (c k)).length) (Canon.BraidGroup.left (n := n + 1) i) + k,
            e) := by
      rw [blockGrid, List.map_map]
      rfl
    rw [blockWordLetters, evalWord_append, blockLetters_cons, evalWord_append, ih _ hN', hgrid,
      hblock, evalWord_revGrid (artinFamily_σNat N) hM]
    rfl

/-- **Words of blocks.**  The word in which the strand of each label is replaced by a block of
strands spells the braid of the official cable, whose labels are the sizes of the blocks. -/
theorem blockWordLetters_agreement (w : Canon.BraidWord (n + 1)) (c : Fin (n + 1) → κ) :
    evalWord (BraidGroup.σNat (∑ k, (B (c k)).length)) (blockWordLetters B c w) =
      BraidGroup.mk _ (FreeGroup.mk
        (labelledCableWord (n := n + 1) (fun k => (B (c k)).length) w)) :=
  (evalWord_blockWordLetters B w c rfl).trans (BlockCable.mk_eq_evalWord _).symm

end Published3.Links.BlockWordLetters
