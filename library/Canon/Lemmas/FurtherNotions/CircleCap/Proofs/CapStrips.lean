/-
The identity beside the annulus that caps a circle is absorbed in composites.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Proofs.CapGlue

/-!
# Absorbing the identity beside the annulus

When a surface with an outgoing circle beside the intervals `X` is glued to the annulus beside the
identity of `X`, the strips of the identity disappear.

## Main definitions

* `FurtherNotions.CircleCap.besideInterval`: the items beside the circle, beside the interval instead.

## Main results

* `FurtherNotions.CircleCap.chainClass_absorb_identity`: the strips are absorbed.
-/

universe w u

noncomputable section

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem ChainFactorization.CellList

variable {L : Type u} {K : Type w} [Field K] [CharZero K] {d : ℤ} {α β X : OpenClosedBoundary L}
  {b : L}

/-- The items beside a circle, beside an interval instead. The annulus at the circle itself becomes
a disc; those at the circles of `X` stay. -/
def besideInterval (X : OpenClosedBoundary L) (b : L) :
    CellItem L (Fin (X.union (circleBoundary L)).numClosed) (Fin α.numClosed) (Fin α.numOpen)
        (Fin (X.union (circleBoundary L)).numOpen) →
      CellItem L (Fin (X.union (capInterval b)).numClosed) (Fin α.numClosed) (Fin α.numOpen)
        (Fin (X.union (capInterval b)).numOpen)
  | freeDisc l => freeDisc l
  | disc w => disc w
  | annulus c w => if h : c.val < X.numClosed then annulus ⟨c.val, h⟩ w else disc w
  | edge a c => edge a c
  | closedIn c a => closedIn c a
  | openIn o a => openIn o a
  | openOut o a => openOut (Fin.castAdd 1 o) a

omit [CharZero K] in
/-- Turning the strips at outgoing intervals. -/
theorem chainClass_turn_outStrips {ι : Type*} (o : ι → Fin β.numOpen) (p q : ι → ℕ)
    (lp lq : ι → Option L) (post : CellList α β) : ∀ (l : List ι) (pre : CellList α β),
      CellList.IsNodal (pre ++ ((l.flatMap fun z =>
        [disc [(q z, lq z), (p z, lp z)], openOut (o z) (p z)]) ++ post)) →
      chainClass K d (pre ++ ((l.flatMap fun z =>
        [disc [(q z, lq z), (p z, lp z)], openOut (o z) (p z)]) ++ post)) =
      chainClass K d (pre ++ ((l.flatMap fun z =>
        [disc [(p z, lp z), (q z, lq z)], openOut (o z) (p z)]) ++ post)) ∧
      CellList.IsNodal (pre ++ ((l.flatMap fun z =>
        [disc [(p z, lp z), (q z, lq z)], openOut (o z) (p z)]) ++ post))
  | [], pre, h => ⟨rfl, h⟩
  | z :: l, pre, h => by
    obtain ⟨e₁, h₁⟩ := chainClass_turn_strip (K := K) (d := d) pre _ _ _ _ _ h
    have := chainClass_turn_outStrips o p q lp lq post l
      (pre ++ [disc [(p z, lp z), (q z, lq z)], openOut (o z) (p z)]) (by
        simpa [List.flatMap_def] using h₁)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at this
    exact ⟨e₁.trans this.1, this.2⟩

/-- The strips of the identity, as pairs of an incoming and an outgoing interval. -/
def idStripList (X : OpenClosedBoundary L) (b : L) :
    List (Strip (X.union (circleBoundary L)) (X.union (capInterval b))) :=
  (List.finRange X.numOpen).map fun o =>
    (Fin.castAdd 0 o, Fin.castAdd 1 o, 8 * o.val + 4, 8 * o.val)

/-- The strips end at the intervals of the identity. -/
theorem inSlot_of_mem_idStripList {z} (hz : z ∈ idStripList X b) :
    inSlot (capUnion X b) z.1 = some z.2.2.2 := by
  obtain ⟨o, -, rfl⟩ := List.mem_map.1 hz
  refine IsNodal.inSlot_eq ((isNodal_idCell X).disjointUnion (isNodal_capCell b)) ?_
  rw [disjointUnion_eq]
  refine List.mem_append_left _ (List.mem_map.2 ⟨openIn o (2 * (2 * o.val)), ?_, ?_⟩)
  · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨o, List.mem_finRange o, by simp⟩)
  · have h : 2 * (2 * (2 * o.val)) = 8 * o.val := by omega
    simp only [leftItem, transport, h]

/-- The strips after turning. -/
theorem filterMap_idStripList :
    ((idStripList X b).flatMap stripItems).filterMap (glueRightItem (α := α)) =
      (List.finRange X.numOpen).flatMap fun o =>
        [disc [(16 * o.val + 9, some (X.src o)), (16 * o.val + 1, some (X.tgt o))],
          openOut (Fin.castAdd 1 o) (16 * o.val + 9)] := by
  have hsrc (o : Fin X.numOpen) : (X.union (capInterval b)).src (Fin.castAdd 1 o) = X.src o :=
    Fin.append_left _ _ o
  have htgt (o : Fin X.numOpen) : (X.union (capInterval b)).tgt (Fin.castAdd 1 o) = X.tgt o :=
    Fin.append_left _ _ o
  rw [idStripList, List.flatMap_map, List.filterMap_flatMap]
  refine List.flatMap_congr fun o _ => ?_
  have h₁ : 2 * (8 * o.val + 4) + 1 = 16 * o.val + 9 := by omega
  have h₂ : 2 * (8 * o.val) + 1 = 16 * o.val + 1 := by omega
  simp [stripItems, glueRightItem, hsrc, htgt, h₁, h₂]
  rfl

omit [CharZero K] in
/-- **The strips of the identity are absorbed.** -/
theorem chainClass_absorb_identity (C : CellList α (X.union (capInterval b)))
    {l : CellList α (X.union (circleBoundary L))} (hl : l.IsNodal)
    (h : CellList.IsNodal (idStrips α X b ++
      (C ++ l.filterMap (glueLeftItem (inSlot (capUnion X b)))))) :
    chainClass K d (idStrips α X b ++
        (C ++ l.filterMap (glueLeftItem (inSlot (capUnion X b))))) =
      chainClass K d (C ++ (l.filter fun x => x.annulusIndex.isNone).map
        fun x => besideInterval X b (x.mapSlots (2 * ·))) ∧
      CellList.IsNodal (C ++ (l.filter fun x => x.annulusIndex.isNone).map
        fun x => besideInterval X b (x.mapSlots (2 * ·))) := by
  set s := inSlot (capUnion X b)
  have hdeg : (idStrips α X b).degree d = 0 := by
    rw [idStrips, CellList.degree, List.flatMap_def]
    simp [CellItem.degree, cellDim, detCount, Function.comp_def, List.sum_flatten]
  -- the strips move behind `C` and are turned
  have e₁ := chainClass_move_block (K := K) (d := d) [] (idStrips α X b) C
    (l.filterMap (glueLeftItem s)) hdeg
  have h₁ : CellList.IsNodal (C ++ (idStrips α X b ++ l.filterMap (glueLeftItem s))) :=
    h.of_perm (List.perm_append_comm_assoc _ C _)
  unfold idStrips at h₁
  obtain ⟨e₂, h₂⟩ := chainClass_turn_outStrips (K := K) (d := d)
    (fun o : Fin X.numOpen => (Fin.castAdd 1 o : Fin (X.union (capInterval b)).numOpen))
    (fun o => 16 * o.val + 9) (fun o => 16 * o.val + 1) (fun o => some (X.src o))
    (fun o => some (X.tgt o)) (l.filterMap (glueLeftItem s)) (List.finRange X.numOpen) C h₁
  have hn : ((idStripList X b).map (·.1)).Nodup := by
    rw [idStripList, List.map_map]
    exact (List.nodup_finRange _).map (Fin.castAdd_injective _ _)
  have hroute : l.filterMap (routeItem (fun _ => none) s) =
      l.filterMap (glueLeftItem (γ := X.union (capInterval b)) s) :=
    List.filterMap_congr fun x _ => by cases x <;> rfl
  have key := chainClass_absorb_strips (K := K) (d := d) hl s C (idStripList X b) (fun _ => none) hn
    (fun _ _ => rfl) (fun _ => inSlot_of_mem_idStripList)
    (by rw [filterMap_idStripList, hroute]; exact h₂)
  have hfin : l.filterMap (routeItem (routeTable (fun _ => none) (idStripList X b)) s) =
      (l.filter fun x => x.annulusIndex.isNone).map
        fun x => besideInterval X b (x.mapSlots (2 * ·)) := by
    rw [← List.filterMap_eq_filter, List.map_filterMap]
    refine List.filterMap_congr fun x _ => ?_
    cases x with
    | openOut o a =>
      have := routeTable_of_mem hn
        (z := (Fin.castAdd 0 o, Fin.castAdd 1 o, 8 * o.val + 4, 8 * o.val))
        (List.mem_map.2 ⟨o, List.mem_finRange o, rfl⟩)
      simp only [routeItem]
      erw [this]
      rfl
    | _ => rfl
  rw [filterMap_idStripList, hroute, hfin] at key
  exact ⟨e₁.trans (e₂.trans key.1), key.2⟩

end FurtherNotions.CircleCap

end
