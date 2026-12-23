/-
The complex of a cut cable, where a box absorbs into the one before it.
-/
import Canon.Lemmas.FurtherNotions.CutCable.Arcs
import Canon.Lemmas.FurtherNotions.CutCable.GridCells
import Canon.Lemmas.FurtherNotions.CutCable.Passing

/-!
# Boxes of a cut cable

A cut cable has a box at each marked point.  A projector in a box absorbs into the one before it on
the same component, when no crossing or just one lies between them.  The strand that is on top at a
crossing may be chosen freely.

## Main definitions

* `FurtherNotions.CutCable.markedComplex`: the complex of a cut cable with any complexes in its boxes.

## Main results

* `FurtherNotions.CutCable.isCross_cellCrossing`: the grid of a crossing is a crossing of bands.
* `FurtherNotions.CutCable.nonempty_homotopyEquiv_markedComplex_cross`: absorption across a crossing.
* `FurtherNotions.CutCable.nonempty_homotopyEquiv_markedComplex_next`: absorption into the next box.
-/

namespace FurtherNotions.CutCable

open BarNatan BarNatan.ArcDiagram CategoryTheory Diagram Diagram.PD

variable {P : PD} {o : P.Orientation} {k r : ℕ} {l : Fin r → ℕ} {e : P.Component ≃ Fin k}
  {n : Fin k → ℕ} (Ω : MarkedPoints o (colourMult e n) l)

/-- Arcs that no strand leaves at either end are those of the cable. -/
theorem pair_cutOld {u : ArcEnd (Fin (P.cable (colourMult e n)).numCrossings) (fun _ => 4) 0}
    (hu : ∀ d p hp, u ≠ start (o := o) (m := colourMult e n) d p hp)
    (hu' : ∀ d p hp, (ofPD (P.cable (colourMult e n))).pair u ≠
      start (o := o) (m := colourMult e n) d p hp) :
    ((cutCable e n).1 Ω).pair (cutOld l u) =
      cutOld l ((ofPD (P.cable (colourMult e n))).pair u) := by
  refine (Equiv.symm_apply_eq _).2 ?_
  rw [onward_eq_self Ω (fun d p hp h => hu d p hp (cutOld_injective h))
      fun _ _ => cutOld_ne_cutBox _ _ _, boxesApart_pair_old,
    onward_eq_self Ω (fun d p hp h => hu' d p hp (cutOld_injective h))
      fun _ _ => cutOld_ne_cutBox _ _ _]

/-- The crossings of the grid of a crossing, counted from the side `d`. -/
def cellCrossing (m : P.Component → ℕ) (d : P.Dart) :
    Fin (P.strandMult m (P.rot d)) × Fin (P.strandMult m d) ↪ Fin (P.cable m).numCrossings where
  toFun x := (P.cableDart m (gridCell m d x.1 x.2, 0) (gridCell_valid x.1.isLt x.2.isLt)).1
  inj' x y h := by
    have h' := (cableTriple_cableDart (m := m) (gridCell m d x.1 x.2, 0)
      (gridCell_valid x.1.isLt x.2.isLt)).symm.trans ((congrArg (P.cableTriple m) h).trans
        (cableTriple_cableDart (m := m) (gridCell m d y.1 y.2, 0)
          (gridCell_valid y.1.isLt y.2.isLt)))
    obtain ⟨h₁, h₂⟩ := gridCell_inj x.1.isLt x.2.isLt y.1.isLt y.2.isLt h'
    exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)

/-- Their crossing in the diagram. -/
theorem cableTriple_cellCrossing {m : P.Component → ℕ} {d : P.Dart} (x) :
    (P.cableTriple m (cellCrossing m d x)).1 = d.1 :=
  (congrArg Prod.fst (cableTriple_cableDart (m := m) (gridCell m d x.1 x.2, 0)
    (gridCell_valid x.1.isLt x.2.isLt))).trans gridCell_fst

/-- A point of a grid. -/
abbrev cellDart {m : P.Component → ℕ} {d : P.Dart} (a : Fin (P.strandMult m (P.rot d)))
    (b : Fin (P.strandMult m d)) (q : ZMod 4) : (P.cable m).Dart :=
  P.cableDart m (gridCell m d a b, d.2 + q) (gridCell_valid a.isLt b.isLt)

/-- The points of the grid, in the diagram with boxes. -/
theorem gridEnd_cellCrossing {m : P.Component → ℕ} {d : P.Dart}
    (a : Fin (P.strandMult m (P.rot d))) (b : Fin (P.strandMult m d)) (q : ZMod 4) :
    gridEnd l 0 (cellCrossing m d) d.2 a b q = cutOld l (dartEnd (cellDart a b q)) :=
  congrArg (fun q : Fin 4 => cutOld l (Sum.inr ⟨cellCrossing m d (a, b), q⟩ :
    ArcEnd (Fin (P.cable m).numCrossings) (fun _ => 4) 0)) (add_comm (G := ZMod 4) q d.2)

/-- Inside a grid the arcs are those of the cable. -/
theorem isCross_cellCrossing (d : P.Dart) :
    IsCross (cellCrossing (colourMult e n) d) d.2 ((cutCable e n).1 Ω) := by
  have key : ∀ (a a' : Fin (P.strandMult (colourMult e n) (P.rot d)))
      (b b' : Fin (P.strandMult (colourMult e n) d)) (q q' : ZMod 4),
      P.cableEdge (colourMult e n) (gridCell (colourMult e n) d a b, d.2 + q) =
        (gridCell (colourMult e n) d a' b', d.2 + q') →
      (∀ d' p, p < P.strandMult (colourMult e n) d' → P.cableEntry (colourMult e n) d' p ≠
        (gridCell (colourMult e n) d a b, d.2 + q)) →
      (∀ d' p, p < P.strandMult (colourMult e n) d' → P.cableEntry (colourMult e n) d' p ≠
        (gridCell (colourMult e n) d a' b', d.2 + q')) →
      ((cutCable e n).1 Ω).pair (gridEnd l 0 (cellCrossing (colourMult e n) d) d.2 a b q) =
        gridEnd l 0 (cellCrossing (colourMult e n) d) d.2 a' b' q' := by
    intro a a' b b' q q' h h₁ h₂
    have hedge : (ofPD (P.cable (colourMult e n))).pair (dartEnd (cellDart a b q)) =
        dartEnd (cellDart a' b' q') := by
      rw [ofPD_pair_dartEnd, cable_edge_cableDart]
      exact congrArg dartEnd (cableDart_inj.2 h)
    rw [gridEnd_cellCrossing, gridEnd_cellCrossing, pair_cutOld Ω, hedge]
    · intro d' p hp hs
      exact h₁ d'.1 p hp (cableDart_inj.1 (dartEnd_injective hs)).symm
    · intro d' p hp hs
      rw [hedge] at hs
      exact h₂ d'.1 p hp (cableDart_inj.1 (dartEnd_injective hs)).symm
  refine ⟨fun a b b' hb => ?_, fun b a a' ha => ?_⟩
  · refine key a a b b' 1 3 ?_ (fun d' p hp h => ?_) fun d' p hp h => ?_
    · rw [hb]
      exact cableEdge_gridCell_right a.isLt (hb ▸ b'.isLt)
    · have := (of_gridCell_eq_cableEntry a.isLt b.isLt hp h).2.1 rfl
      omega
    · have := (of_gridCell_eq_cableEntry a.isLt b'.isLt hp h).2.2.2 rfl
      omega
  · refine key a a' b b 2 0 ?_ (fun d' p hp h => ?_) fun d' p hp h => ?_
    · rw [ha]
      exact (cableEdge_gridCell_left (ha ▸ a'.isLt) b.isLt).trans
        (congrArg (Prod.mk _) (add_zero d.2).symm)
    · have := (of_gridCell_eq_cableEntry a.isLt b.isLt hp h).2.2.1 rfl
      omega
    · have := (of_gridCell_eq_cableEntry a'.isLt b.isLt hp h).1 rfl
      omega

/-- A box has as many strands as its band. -/
theorem size_eq_strandMult {j : Fin r} {d} (h : Ω.1 j = Sum.inl d) :
    l j = P.strandMult (colourMult e n) d.1 :=
  (Ω.2.1 j).symm.trans (congrArg (fun t => colourMult e n (bandComponent t)) h)

/-- The band of a marked point that comes last before a crossing. -/
theorem band_of_next_inr {j : Fin r} {d} (h : next Ω.1 (Sum.inr j) = Sum.inl d) :
    Ω.1 j = Sum.inl d := by
  have := stopBand_next Ω.1 (Sum.inr j)
  rw [h] at this
  exact this.symm

/-- The strands that arrive at a crossing come from the last box on their band. -/
theorem pair_arrival (hn : ∀ i, 0 < n i) {i : Fin r} {d} (h : next Ω.1 (Sum.inr i) = Sum.inl d)
    {p : ℕ} (hp : p < P.strandMult (colourMult e n) (P.edge d.1))
    (hv : P.CableValid (colourMult e n) (P.cableEntry (colourMult e n) (P.edge d.1) p).1)
    (q : Fin (l i + l i)) (hq : (q : ℕ) = l i + (l i - 1 - p)) :
    ((cutCable e n).1 Ω).pair (cutOld l (dartEnd (P.cableDart _ _ hv))) =
      cutBox l (fun _ => 4) 0 i q := by
  have hs := size_eq_strandMult Ω (band_of_next_inr Ω h)
  rw [strandMult_edge] at hp
  have hl : l i - 1 - p < colourMult e n (bandComponent (stopBand Ω.1 (Sum.inr i))) := by
    have := Ω.2.1 i
    change _ < colourMult e n (bandComponent (Ω.1 i))
    omega
  have h₁ := pair_leaving_of_inl Ω h ⟨l i - 1 - p, hl⟩ (by dsimp only; omega)
  have h₂ : leaving Ω ⟨Sum.inr i, ⟨l i - 1 - p, hl⟩⟩ = cutBox l (fun _ => 4) 0 i q :=
    cutBox_congr rfl hq.symm
  have h₃ : (ofPD (P.cable (colourMult e n))).pair (start d (l i - 1 - p) (by omega)) =
      dartEnd (P.cableDart _ _ hv) := by
    rw [start, ofPD_pair_dartEnd, cable_edge_cableDart]
    refine congrArg dartEnd (cableDart_inj.2 ?_)
    rw [cableEdge_cableEntry _ _ _ _ d.2.2 (by omega), cableExit,
      nextInCable_eq_edge _ _ _ (inCable_colourMult e n hn _), ← hs]
    congr 1
    omega
  rw [← h₃, ← h₂, ← h₁, ArcDiagram.pair_pair]

/-- The strands that leave a crossing run to the first box on their band. -/
theorem pair_departure {j : Fin r} {d} (h : next Ω.1 (Sum.inl d) = Sum.inr j) {p : ℕ}
    (hp : p < P.strandMult (colourMult e n) d.1) (q : Fin (l j + l j))
    (hq : (q : ℕ) = l j - 1 - p) :
    ((cutCable e n).1 Ω).pair (cutOld l (start d p hp)) = cutBox l (fun _ => 4) 0 j q := by
  have hs := size_eq_strandMult Ω (band_of_next Ω h)
  refine (pair_leaving_of_inr Ω h ⟨p, hp⟩ (by dsimp only; omega)).trans (cutBox_congr rfl ?_)
  rw [hq]
  simp [boxBottom, Fin.val_rev]
  omega

noncomputable section

attribute [local instance] additive_mapMat

variable {R : Type} [CommRing R]

variable (R) in
/-- The crossings of a cable, `ov` telling for a crossing of the diagram whether the strand through
its points `1` and `3` is above. -/
def crossingsOf (m : P.Component → ℕ) (ov : P.Crossing → Bool)
    (x : Fin (P.cable m).numCrossings) : CochainComplex (Mat_ (ShiftedDotted R 4)) ℤ :=
  crossingBracket R (ov (P.cableTriple m x).1)

/-- They are bounded above. -/
theorem boundedAbove_crossingsOf {m : P.Component → ℕ} (ov : P.Crossing → Bool)
    (x : Fin (P.cable m).numCrossings) : boundedAbove (crossingsOf R m ov x) :=
  boundedAbove_crossingBracket R _

/-- The complex of a cut cable with the complexes `C` in its boxes. -/
def markedComplex (ov : P.Crossing → Bool) (C : ∀ j, BddTangleComplex R (l j)) :
    CochainComplex (Mat_ (ShiftedDotted R 0)) ℤ :=
  ((cutCable e n).1 Ω).aboveComplexOp (isDrawable Ω) (Or.inl rfl)
    (boxedFill (crossingsOf R (colourMult e n) ov) C)
    (boundedAbove_boxedFill (boundedAbove_crossingsOf ov) C)

/-- **A box behind a crossing** absorbs into the one before it on its band. -/
theorem nonempty_homotopyEquiv_markedComplex_cross (hn : ∀ i, 0 < n i)
    {C : ∀ w, BddTangleComplex R w} (hC : ∀ w, (C w).IsProjectorLike) (ov : P.Crossing → Bool)
    {S : Finset (Fin r)} {i j : Fin r} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) {d d'}
    (h : next Ω.1 (Sum.inr i) = Sum.inl d) (h' : next Ω.1 (Sum.inl d') = Sum.inr j)
    (hd : d'.1 = P.opp (P.edge d.1)) :
    Nonempty (HomotopyEquiv (markedComplex Ω ov (keptBoxes C l S))
      (markedComplex Ω ov (keptBoxes C l (S.erase j)))) := by
  have hli := size_eq_strandMult Ω (band_of_next_inr Ω h)
  have hlj := size_eq_strandMult Ω (band_of_next Ω h')
  rw [hd, strandMult_opp] at hlj
  rw [← strandMult_edge] at hli
  have hpos : ∀ x, 0 < P.strandMult (colourMult e n) x := fun x => hn _
  by_cases hov : ov (P.edge d.1).1 =
    (true != decide ((show Fin 4 from (P.edge d.1).2) = 1 ∨ (show Fin 4 from (P.edge d.1).2) = 3))
  · refine (isCross_cellCrossing Ω (P.edge d.1)).nonempty_homotopyEquiv_left (isDrawable Ω) hC
      (boundedAbove_crossingsOf ov) (hpos _) (hpos _) (fun x => ?_) hi hj hij hli hlj
      (fun b a q ha hq => ?_) fun b a q ha hq => ?_
    · rw [crossingsOf, cableTriple_cellCrossing, hov]
    · have hv := P.cableEntry_valid _ (P.edge d.1) b (inCable_colourMult e n hn _) b.isLt
      have e₁ : cellDart a b 0 = P.cableDart _ _ hv :=
        cableDart_inj.2 (by rw [cableEntry_eq, ha, add_zero])
      exact (congrArg _ ((gridEnd_cellCrossing a b 0).trans
        (congrArg (fun x => cutOld l (dartEnd x)) e₁))).trans
          (pair_arrival Ω hn h b.isLt hv q (by omega))
    · have hp : P.strandMult (colourMult e n) (P.edge d.1) - 1 - b <
          P.strandMult (colourMult e n) (P.edge d.1) := by omega
      have e₁ : dartEnd (cellDart a b 2) = start d' (P.strandMult _ (P.edge d.1) - 1 - b)
          (by rwa [hd, strandMult_opp]) :=
        congrArg dartEnd (cableDart_inj.2 (by
          rw [hd, cableEntry_opp_eq hp]
          congr 2 <;> omega))
      exact (congrArg _ ((gridEnd_cellCrossing a b 2).trans (congrArg (cutOld l) e₁))).trans
        (pair_departure Ω h' _ q (by omega))
  · obtain ⟨D, hD⟩ : ∃ D, P.edge d.1 = P.rot D :=
      ⟨((P.edge d.1).1, (P.edge d.1).2 - 1), Prod.ext rfl (sub_add_cancel _ _).symm⟩
    have hov' : ov D.1 =
        (true != decide ((show Fin 4 from D.2) = 1 ∨ (show Fin 4 from D.2) = 3)) := by
      rw [hD] at hov
      exact (show ∀ (b : Bool) (x : Fin 4), ¬b = (true != decide (x + 1 = 1 ∨ x + 1 = 3)) →
        b = (true != decide (x = 1 ∨ x = 3)) by decide) _ _ hov
    rw [hD] at hli hlj hd
    refine (isCross_cellCrossing Ω D).nonempty_homotopyEquiv_right (isDrawable Ω) hC
      (boundedAbove_crossingsOf ov) (hpos _) (hpos _) (fun x => ?_) hi hj hij hli hlj
      (fun a b q hb hq => ?_) fun a b q hb hq => ?_
    · rw [crossingsOf, cableTriple_cellCrossing, hov']
    · have hv := P.cableEntry_valid _ (P.rot D) a (inCable_colourMult e n hn _) a.isLt
      have hb' : P.strandMult (colourMult e n) D - 1 = b := by omega
      have e₁ : cellDart a b 1 = P.cableDart _ _ hv :=
        cableDart_inj.2 (by rw [cableEntry_rot_eq, hb'])
      refine (congrArg _ ((gridEnd_cellCrossing a b 1).trans
        (congrArg (fun x => cutOld l (dartEnd x)) e₁))).trans ?_
      have harr := @pair_arrival _ _ _ _ _ _ _ Ω hn i d h a
      rw [hD] at harr
      exact harr a.isLt hv q (by omega)
    · have hp : P.strandMult (colourMult e n) (P.rot D) - 1 - a <
          P.strandMult (colourMult e n) (P.rot D) := by omega
      have e₁ : dartEnd (cellDart a b 3) = start d' (P.strandMult _ (P.rot D) - 1 - a)
          (by rwa [hd, strandMult_opp]) :=
        congrArg dartEnd (cableDart_inj.2 (by
          rw [hd, cableEntry_opp_rot_eq hp]
          congr 2
          omega))
      exact (congrArg _ ((gridEnd_cellCrossing a b 3).trans (congrArg (cutOld l) e₁))).trans
        (pair_departure Ω h' _ q (by omega))

/-- **A box absorbs** into the one before it on its band. -/
theorem nonempty_homotopyEquiv_markedComplex_next (hn : ∀ i, 0 < n i)
    {C : ∀ w, BddTangleComplex R w} (hC : ∀ w, (C w).IsProjectorLike) (ov : P.Crossing → Bool)
    {S : Finset (Fin r)} {i j : Fin r} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (h : next Ω.1 (Sum.inr i) = Sum.inr j) :
    Nonempty (HomotopyEquiv (markedComplex Ω ov (keptBoxes C l S))
      (markedComplex Ω ov (keptBoxes C l (S.erase j)))) := by
  have hband : Ω.1 j = Ω.1 i := by
    have := stopBand_next Ω.1 (Sum.inr i)
    rwa [h] at this
  have hl : l i = l j := by rw [← Ω.2.1, ← Ω.2.1, hband]
  refine nonempty_homotopyEquiv_keptBoxes_next (isDrawable Ω) hC (boundedAbove_crossingsOf ov) hi hj
    hij hl rfl (by rw [← Ω.2.1]; exact hn _) fun s q q' hq hq' => ?_
  have hs : l j - 1 - s < colourMult e n (bandComponent (stopBand Ω.1 (Sum.inr i))) := by
    have := Ω.2.1 i
    change _ < colourMult e n (bandComponent (Ω.1 i))
    omega
  have h₁ := (pair_leaving_of_inr Ω h ⟨l j - 1 - s, hs⟩ (by dsimp only; omega)).trans
    (cutBox_congr (q' := q) rfl (by simp [boxBottom, Fin.val_rev]; omega))
  have h₂ : leaving Ω ⟨Sum.inr i, ⟨l j - 1 - s, hs⟩⟩ = cutBox l (fun _ => 4) 0 i q' :=
    cutBox_congr rfl (show l i + (l j - 1 - s) = q' by omega)
  rw [← h₂, ← h₁, ArcDiagram.pair_pair]

end

end FurtherNotions.CutCable
