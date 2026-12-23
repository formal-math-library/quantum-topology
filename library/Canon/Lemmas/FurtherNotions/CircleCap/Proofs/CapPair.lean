/-
The annulus that caps a circle, in composites.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.CellSurface
import Canon.Lemmas.ChainFactorization.Cellular.ClosedGlueTerm
import Canon.Lemmas.ChainFactorization.CellularUnion.GlueRightUnion
import Canon.Lemmas.FurtherNotions.CircleCap.CapCell

/-!
# The annulus that caps a circle

The incoming circle of the annulus has three corners.  When the word `w :: rest` of an outgoing
circle is glued to it, the slot `w` goes to the marked corner and `rest` is cut into three blocks.

## Main definitions

* `FurtherNotions.CircleCap.capPair`: the annulus with a word glued to its circle.

## Main results

* `FurtherNotions.CircleCap.map_snd_glueRight_capCell`: the terms when a word is glued to its circle.
-/

universe u

noncomputable section

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem ChainFactorization.CellList

variable {L : Type u} {d : ℤ} {α : OpenClosedBoundary L} {b : L}

/-- The three corners on the incoming circle of the annulus. -/
theorem faceStep_capCell (b : L) : (capCell b).faceStep 3 = 1 ∧ (capCell b).faceStep 1 = 5 ∧
    (capCell b).faceStep 5 = 3 := by
  simp [capCell, faceStep, next, nextSlot, word, opposite, oppositeEnd, CellItem.flip,
    Equiv.swap_apply_def]

/-- The corners on the incoming circle, in a pair. -/
theorem circleCorners_capCell (b : L) :
    circleCorners (pairList ([] : CellList α (circleBoundary L)) (capCell b)) 7 = [7, 3, 11] := by
  obtain ⟨h₁, h₂, h₃⟩ := faceStep_capCell b
  have h₀ : ((pairList ([] : CellList α (circleBoundary L)) (capCell b)).flatMap word).length = 6 :=
    rfl
  have key := iterate_step_pairList ([] : CellList α (circleBoundary L)) (capCell b) 3
  norm_num only at key
  unfold circleCorners
  simp only [h₀, key]
  simp [List.range_succ, Function.iterate_succ_apply, h₁, h₂, h₃]

variable (α b) in
/-- The annulus without its circle, in a pair. -/
def capItems : List (PairItem α (circleBoundary L) (capInterval b)) :=
  [disc [(1, some b), (3, none), (5, some b)], disc [(7, none), (9, some b), (11, none)],
    edge 3 9, edge 5 11, openOut (.inl 0) 1]

/-- **Gluing a word to the circle of the annulus**: the slots but the first one are distributed on
the three corners. -/
theorem map_snd_glueRight_capCell {V : Fin 1 → List (ℕ × Option L)} {w : ℕ × Option L}
    {rest : List (ℕ × Option L)} (hV : V 0 = w :: rest) (hw : ∀ z ∈ rest, Even z.1) :
    (glueRight (α := α) d (capCell b) V (List.finRange (circleBoundary L).numClosed)).map Prod.snd =
      (distributions [true, true, true] rest).map fun p =>
        insertCircle 7 w ([7, 3, 11].zip p) (capItems α b) := by
  set g := pairList ([] : CellList α (circleBoundary L)) (capCell b) with hg
  have hl : (g.filterMap closedInIndex).lookup (.inr 0) = some 7 := rfl
  have hroom : [7, 3, 11].map (fun x => g.any fun y => y.isStable && y.word.any fun z => z.1 = x) =
    [true, true, true] := rfl
  have hC : circleCorners g 7 = [7, 3, 11] := circleCorners_capCell b
  have h₀ : List.finRange (circleBoundary L).numClosed = [0] := rfl
  have h₁ : joinOpen g = g := rfl
  have hann : g.filterMap annulusIndex = [] := rfl
  have hn : (itemSlots g).Nodup := (by decide : [1, 3, 5, 7, 9, 11].Nodup)
  have hf : g.filter (fun x => (x.closedInIndex.map Prod.fst) != some (Sum.inr 0)) = capItems α b :=
    rfl
  rw [glueRight, ← hg, h₁, ← hf]
  clear_value g
  have ha (y) (hy : y ∈ g) (c) : y.annulusIndex ≠ some c := fun h => by
    have : c ∈ g.filterMap annulusIndex := List.mem_filterMap.2 ⟨y, hy, h⟩
    simp [hann] at this
  have h₂ := glueClosed_split d (g₀ := g) (c := (0 : Fin 1)) (e := 0) (g := g) (A := []) (C := [])
    (w := w :: rest) (fun y hy => ha y hy _) (fun s hs x hx hr => by
      obtain ⟨y, hy, h⟩ := List.any_eq_true.1 hr
      refine ⟨y, hy, ?_⟩
      simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
      obtain ⟨-, z, hz, rfl⟩ := h
      exact List.mem_map_of_mem hz) (by simp) (by simp)
  have h₃ := map_snd_glueClosed d (g₀ := g) (c := (0 : Fin 1)) (e := 0) (pre := g) (post := [])
    (first := w) (rest := rest) hl (fun y hy => ha y hy _) (by rw [hC]; decide) (by
      rw [hC]
      intro x hx hx'
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx'
      have := hw z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx | hx <;> rw [hx] at this <;> exact absurd this (by decide))
    (by simpa using hn)
  rw [List.nil_append] at h₂
  rw [h₂, hC, hroom, List.map_map] at h₃
  simp only [List.append_nil] at h₃
  rw [← h₃, h₀, List.foldl_cons, List.foldl_nil, List.flatMap_singleton, rightStep, ← hg, hV,
    List.map_map]
  rfl

variable (α b) in
/-- The annulus with the blocks `P`, `B` and `R` of the word `w :: P ++ B ++ R` at its corners, in a
pair. -/
def capPair (w : ℕ × Option L) (P B R : List (ℕ × Option L)) :
    List (PairItem α (circleBoundary L) (capInterval b)) :=
  [disc ((1, some b) :: (3, lastBrane (w :: P)) :: (B ++ [(5, some b)])),
    disc (w :: (P ++ (9, some b) :: (11, lastBrane (w :: (P ++ B))) :: R)),
    edge 3 9, edge 5 11, openOut (.inl 0) 1]

/-- The last brane of a word. -/
theorem lastBrane_cons (z : ℕ × Option L) (A : List (ℕ × Option L)) :
    lastBrane (z :: A) = (A.getLast?.map Prod.snd).getD z.2 := by
  rcases List.eq_nil_or_concat' A with rfl | ⟨A, y, rfl⟩ <;> simp [lastBrane, List.getLast?_cons]

/-- The items of a term. -/
theorem insertCircle_capItems (w : ℕ × Option L) (P B R : List (ℕ × Option L)) :
    insertCircle 7 w ([7, 3, 11].zip [P, B, R]) (capItems α b) = capPair α b w P B R := by
  simp [insertCircle, expandSlot, cornerRelabel, cornerLabels, blockAt, List.lookup_cons,
    modifyWord, capPair, capItems, lastBrane_cons]

end FurtherNotions.CircleCap

end
