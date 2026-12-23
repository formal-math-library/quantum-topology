/-
Composites with the annulus that caps a circle, beside an identity.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.CutGraft
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.UnitUnion
import Canon.Lemmas.FurtherNotions.CircleCap.Proofs.CapPair

/-!
# Gluing the annulus beside an identity

The items on the side of the annulus in a composite are the strips of the identity and the items of
the annulus, with the blocks of a word at its corners.

## Main definitions

* `FurtherNotions.CircleCap.capUnion`: the annulus beside the identity of `X`.
* `FurtherNotions.CircleCap.capSide`: its items in a composite.

## Main results

* `FurtherNotions.CircleCap.map_snd_glueRight_capUnion`: the terms on the side of the annulus.
* `FurtherNotions.CircleCap.lower_capSide`: their items.
-/

universe u

noncomputable section

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem ChainFactorization.CellList

variable {L : Type u} {d : ℤ} {α β γ X : OpenClosedBoundary L} {b : L}

/-- The boundary type of the empty surface. -/
abbrev noBoundary (L : Type u) : OpenClosedBoundary L := ⟨0, 0, Fin.elim0, Fin.elim0⟩

/-- The side of the second cell does not see the first object. -/
theorem glueRight_noBoundary (r : CellList β γ) (V) (cs : List (Fin β.numClosed)) :
    glueRight (α := α.union (noBoundary L)) d r V cs = glueRight (α := α) d r V cs := by
  have h : joinOpen (pairList ([] : CellList (α.union (noBoundary L)) β) r) =
      joinOpen (pairList ([] : CellList α β) r) :=
    (joinOpen_pairList_nil_eq_map r).trans (joinOpen_pairList_nil_eq_map (α := α) r).symm
  exact (congrArg (fun g => cs.foldl
    (fun ts c => ts.flatMap (rightStep (α := α.union (noBoundary L)) d r V c)) [(0, g)]) h).trans
      rfl

/-- The last circle. -/
abbrev capCircle (X : OpenClosedBoundary L) : Fin (X.union (circleBoundary L)).numClosed :=
  Fin.natAdd X.numClosed 0

/-- The identity of intervals and circles. -/
abbrev idCell (X : OpenClosedBoundary L) : CellList X X :=
  relabelling X X (Equiv.refl _) (Equiv.refl _)

/-- The identity is a surface. -/
theorem isNodal_idCell (X : OpenClosedBoundary L) : (idCell X).IsNodal :=
  isNodal_relabelling X X _ _ (fun _ => rfl) fun _ => rfl

/-- The identity beside the annulus. -/
abbrev capUnion (X : OpenClosedBoundary L) (b : L) :
    CellList (X.union (circleBoundary L)) (X.union (capInterval b)) :=
  (idCell X).disjointUnion (capCell b)

/-- The items of the identity in a composite. -/
abbrev idPair (α X : OpenClosedBoundary L) (b : L) : List (PairItem (α.union (noBoundary L))
    (X.union (circleBoundary L)) (X.union (capInterval b))) :=
  (joinOpen (pairList ([] : CellList α X) (idCell X))).map
    (pairUnionLeft α X X (noBoundary L) (circleBoundary L) (capInterval b))

/-- The side of the second cell in a composite with the annulus beside the identity, with the blocks
`p` of the word `w :: rest` at the corners of the annulus. -/
def capSide (α X : OpenClosedBoundary L) (b : L) (w : ℕ × Option L)
    (p : List (List (ℕ × Option L))) :
    List (PairItem α (X.union (circleBoundary L)) (X.union (capInterval b))) :=
  idPair α X b ++ (insertCircle 7 w ([7, 3, 11].zip p) (capItems (noBoundary L) b)).map
    (pairUnionRight α X X (noBoundary L) (circleBoundary L) (capInterval b))

/-- **The terms on the side of the annulus** beside the identity. -/
theorem map_snd_glueRight_capUnion (hX : X.numClosed = 0)
    {W : Fin (X.union (circleBoundary L)).numClosed → List (ℕ × Option L)} {w : ℕ × Option L}
    {rest : List (ℕ × Option L)} (hW : W (capCircle X) = (w :: rest).map (Prod.map quadRight id))
    (hw : ∀ z ∈ w :: rest, Even z.1) :
    (glueRight (α := α) d (capUnion X b) W (List.finRange _)).map Prod.snd =
      (distributions [true, true, true] rest).map (capSide α X b w) := by
  rw [← glueRight_noBoundary]
  have h := glueRight_union (α := α) (α' := noBoundary L) d (isNodal_idCell X)
    (isNodal_capCell b) (V := fun _ => []) (V' := fun _ => w :: rest) (by simp)
    (by simpa using hw) (W := W) (fun c => (Fin.cast hX c).elim0) fun c => by
      obtain rfl : c = 0 := Subsingleton.elim _ _
      exact hW
  have h₀ : glueRight (α := α) d (idCell X) (fun _ => []) [] =
      [(0, joinOpen (pairList [] (idCell X)))] := rfl
  rw [List.finRange_eq_nil_iff.2 hX, h₀, List.flatMap_singleton] at h
  have h₁ := congrArg (List.map fun g => idPair α X b ++ g.map (pairUnionRight α X X (noBoundary L)
    (circleBoundary L) (capInterval b))) (map_snd_glueRight_capCell (α := noBoundary L) (d := d)
      (b := b) (V := fun _ => w :: rest) rfl fun z hz => hw z (List.mem_cons_of_mem w hz))
  rw [List.map_map, List.map_map] at h₁
  refine (congrArg (List.map Prod.snd) h).trans ?_
  rw [List.map_map]
  exact h₁

/-- The items of the annulus in a composite. -/
def capBlocks (α X : OpenClosedBoundary L) (b : L) (w : ℕ × Option L)
    (P B R : List (ℕ × Option L)) : CellList α (X.union (capInterval b)) :=
  [disc ((3, some b) :: (7, lastBrane (w :: P)) :: (B ++ [(11, some b)])),
    disc (w :: (P ++ (19, some b) :: (23, lastBrane (w :: (P ++ B))) :: R)),
      edge 7 19, edge 11 23, openOut (capSlot X b) 3]

/-- The items of the annulus are those of its pair. -/
theorem lower_capPair (w : ℕ × Option L) (P B R : List (ℕ × Option L)) :
    ((capPair (noBoundary L) b w P B R).map
      (pairUnionRight α X X (noBoundary L) (circleBoundary L) (capInterval b))).filterMap
        (lowerItem (α := α) (β := X.union (circleBoundary L)) (γ := X.union (capInterval b))) =
      capBlocks α X b (w.map quadRight id) (P.map (Prod.map quadRight id))
        (B.map (Prod.map quadRight id)) (R.map (Prod.map quadRight id)) := by
  rw [capBlocks, ← List.map_append, ← List.map_cons, ← List.map_cons, lastBrane_map, lastBrane_map]
  simp [capPair, transport, quadRight]
  rfl

/-- The strips of the identity of `X`. -/
def idStrips (α X : OpenClosedBoundary L) (b : L) : CellList α (X.union (capInterval b)) :=
  (List.finRange X.numOpen).flatMap fun o =>
    [disc [(16 * o.val + 1, some (X.tgt o)), (16 * o.val + 9, some (X.src o))],
      openOut (Fin.castAdd 1 o) (16 * o.val + 9)]

/-- The items of the identity in a composite are strips. -/
theorem lower_idPair (hX : X.numClosed = 0) :
    (idPair α X b).filterMap (lowerItem (α := α) (β := X.union (circleBoundary L))
      (γ := X.union (capInterval b))) = idStrips α X b := by
  have h₁ (a : ℕ) : quadLeft (2 * (2 * (2 * a)) + 1) = 16 * a + 1 := by
    simp only [quadLeft]; omega
  have h₂ (a : ℕ) : quadLeft (2 * (2 * (2 * a + 1)) + 1) = 16 * a + 9 := by
    simp only [quadLeft]; omega
  rw [idPair, joinOpen_pairList_nil_eq_map, idCell, relabelling, List.finRange_eq_nil_iff.2 hX,
    List.flatMap_nil, List.append_nil, List.filter_flatMap, List.map_flatMap, List.map_flatMap]
  refine List.filterMap_flatMap.trans (List.flatMap_congr fun o _ => ?_)
  simp [openInIndex, mapSlots, mapIndex, transport, h₁, h₂]
  rfl

/-- **The items on the side of the annulus** beside the identity. -/
theorem lower_capSide (hX : X.numClosed = 0) (w : ℕ × Option L) (P B R : List (ℕ × Option L)) :
    (capSide α X b w [P, B, R]).filterMap
        (lowerItem (α := α) (β := X.union (circleBoundary L)) (γ := X.union (capInterval b))) =
      idStrips α X b ++ capBlocks α X b (w.map quadRight id) (P.map (Prod.map quadRight id))
        (B.map (Prod.map quadRight id)) (R.map (Prod.map quadRight id)) := by
  rw [capSide, insertCircle_capItems]
  exact List.filterMap_append.trans (congrArg₂ _ (lower_idPair hX) (lower_capPair w P B R))

end FurtherNotions.CircleCap

end
