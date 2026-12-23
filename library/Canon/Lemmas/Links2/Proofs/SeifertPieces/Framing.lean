/-
The pieces of the model link of a Seifert decomposition as the strands of the surgery braid.
-/
import Canon.Export.Invariant.SeifertSurgeryBraid
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.ModelPieces
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD

/-!
# The framings of the pieces of a Seifert decomposition

The components of the surgery link of Seifert type come in two forms: as the pieces
`Canon.SeifertPiece`, which are the centre, the members of the chains and the pairs of the
handles, and as the strands of the braid `Export.seifertSurgeryBraid`, numbered in this order. The
framings `Canon.pieceFraming` are the framings `Export.seifertSurgeryFraming` with central
decoration zero.

## Main definition

* `Published2.Links.SeifertPieces.strand`: the strand of a piece.

## Main result

* `Published2.Links.SeifertPieces.seifertSurgeryFraming_strand`
-/

open Canon Export

namespace Published2.Links.SeifertPieces

variable (cs : List (List ℤ)) (h : ℕ)

theorem sum_length_get : ∑ i : Fin cs.length, (cs.get i).length = cs.flatten.length := by
  have e := List.map_ofFn (f := cs.get) (g := List.length)
  rw [List.ofFn_get] at e
  rw [List.length_flatten, e, List.sum_ofFn]
  rfl

/-- The strand of a piece: first the centre, then the members of the chains one chain after
another, then the two strands of each handle. -/
def strand : SeifertPiece cs h ≃ Fin (1 + cs.flatten.length + 2 * h) :=
  (((Equiv.ofUnique Unit (Fin 1)).sumCongr ((finSigmaFinEquiv.trans
    (finCongr (sum_length_get cs))).sumCongr (finProdFinEquiv.trans
      (finCongr (mul_comm h 2))))).trans (Equiv.sumAssoc _ _ _).symm).trans
        ((finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv)

theorem strand_inl (u : Unit) : (strand cs h (.inl u) : ℕ) = 0 := rfl

theorem strand_chain (x : Σ i : Fin cs.length, Fin (cs.get i).length) :
    (strand cs h (.inr (.inl x)) : ℕ) =
      (∑ j ∈ Finset.range x.1, (cs.getD j []).length) + x.2 + 1 := by
  have e : (strand cs h (.inr (.inl x)) : ℕ) = 1 + (finSigmaFinEquiv x : ℕ) := rfl
  have hs : ∑ i : Fin x.1, (cs.get (Fin.castLE x.1.2.le i)).length =
      ∑ j ∈ Finset.range x.1, (cs.getD j []).length := by
    rw [← Fin.sum_univ_eq_sum_range fun j => (cs.getD j []).length]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.getD_eq_getElem _ _ (i.2.trans x.1.2)]
    rfl
  rw [e, finSigmaFinEquiv_apply, hs]
  omega

theorem strand_handle (x : Fin h × Fin 2) :
    (strand cs h (.inr (.inr x)) : ℕ) = cs.flatten.length + 2 * x.1 + x.2 + 1 := by
  have e : (strand cs h (.inr (.inr x)) : ℕ) = 1 + cs.flatten.length + (x.2 + 2 * x.1) := rfl
  omega

theorem getD_flatten : ∀ (cs : List (List ℤ)) (i k : ℕ), k < (cs.getD i []).length →
    cs.flatten.getD ((∑ j ∈ Finset.range i, (cs.getD j []).length) + k) 0 = (cs.getD i []).getD k 0
  | [], i, k, h => by simp at h
  | c :: cs, 0, k, h => by
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, List.flatten_cons,
      List.getD_cons_zero] at h ⊢
    rw [List.getD_append _ _ _ _ h]
  | c :: cs, i + 1, k, h => by
    simp only [List.getD_cons_succ, Finset.sum_range_succ', List.getD_cons_zero,
      List.flatten_cons] at h ⊢
    rw [List.getD_append_right _ _ _ _ (by omega),
      show (∑ j ∈ Finset.range i, (cs.getD j []).length) + c.length + k - c.length =
        (∑ j ∈ Finset.range i, (cs.getD j []).length) + k by omega, getD_flatten cs i k h]

/-- The framing of a piece is the framing of its strand in the surgery link of Seifert type with
central decoration zero. -/
theorem seifertSurgeryFraming_strand (x : SeifertPiece cs h) :
    seifertSurgeryFraming cs h 0 (strand cs h x) = pieceFraming x := by
  rw [seifertSurgeryFraming]
  rcases x with u | x | x
  · rw [strand_inl]; rfl
  · rw [strand_chain, List.getD_cons_succ, getD_flatten cs _ _ (by simp)]
    simp [pieceFraming]
  · rw [strand_handle, List.getD_cons_succ, List.getD_eq_default _ _ (by omega)]
    rfl

end Published2.Links.SeifertPieces
