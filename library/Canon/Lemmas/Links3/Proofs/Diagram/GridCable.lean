import Canon.Bridge.Proofs.Diagram.SlotCode
import Canon.Lemmas.Links3.Proofs.Diagram.Cables
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.BlockCorner

/-!
# Grids of parallels in the two codes of link diagrams

`Canon.UnorientedDiagram.GridEdges` and `Canon.UnorientedDiagram.PortEdges` describe the edges of a
code whose crossings are arranged in `m × m` grids, one for each crossing of a diagram.  For a
planar diagram they say that the edges inside the grids, and the edges that leave the grids, are
those of the official cable with `m` copies of every component.

## Main results

* `Published3.Links.GridCable.gridEdges_iff`: the edges inside the grids.
* `Published3.Links.GridCable.portEdges_iff`: the edges that leave the grids.
* `Published3.Links.GridCable.iso_cable_iff_exists_gridEdges`: the codes with both kinds of edges
  are those of the official cable, up to the names of the crossings and slots.
-/

namespace Published3.Links.GridCable

open Diagram.PD Canon.UnorientedDiagram

/-! ### The official cable with equal numbers of copies -/

section Official

variable (P : Diagram.PD) (m : ℕ)

/-- The crossings of the official cable with `m` copies of every component: `(c, a, b)` names the
crossing of the copy `a` of the strand through the darts `0` and `2` of `c` with the copy `b` of the
strand through the darts `1` and `3`. -/
def cableCrossing : P.Crossing × Fin m × Fin m ≃ (P.cable fun _ => m).Crossing where
  toFun u := (P.cableCode fun _ => m).symm ⟨u.1, u.2.2, u.2.1⟩
  invFun x := ((P.cableCode (fun _ => m) x).1, (P.cableCode (fun _ => m) x).2.2,
    (P.cableCode (fun _ => m) x).2.1)
  left_inv u := congrArg (fun z : (_ : P.Crossing) × Fin m × Fin m => (z.1, z.2.2, z.2.1))
    ((P.cableCode fun _ => m).apply_symm_apply ⟨u.1, u.2.2, u.2.1⟩)
  right_inv x := (P.cableCode fun _ => m).symm_apply_apply x

variable {P m}

/-- The official triple of a crossing of the cable. -/
theorem cableTriple_cableCrossing (u : P.Crossing × Fin m × Fin m) :
    P.cableTriple (fun _ => m) (cableCrossing P m u) = (u.1, (u.2.2 : ℕ), (u.2.1 : ℕ)) :=
  congrArg (fun z : (_ : P.Crossing) × Fin m × Fin m => (z.1, (z.2.1 : ℕ), (z.2.2 : ℕ)))
    ((P.cableCode fun _ => m).apply_symm_apply ⟨u.1, u.2.2, u.2.1⟩)

/-- The arcs of the cable, read from the arcs on the official triples. -/
theorem edge_cableCrossing_eq {u v : P.Crossing × Fin m × Fin m} {s t : ZMod 4}
    (h : P.cableEdge (fun _ => m) ((u.1, (u.2.2 : ℕ), (u.2.1 : ℕ)), s) =
      ((v.1, (v.2.2 : ℕ), (v.2.1 : ℕ)), t)) :
    (P.cable fun _ => m).edge (cableCrossing P m u, s) = (cableCrossing P m v, t) := by
  have key := P.cableTriple_edge_eq (fun _ => m) (cableCrossing P m u, s)
  rw [cableTriple_cableCrossing, h, ← cableTriple_cableCrossing] at key
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj key
  exact Prod.ext (P.cableTriple_injective _ h₁) h₂

/-- The arcs of the cable inside a grid, along the copies of the strand through the darts `1` and
`3`. -/
theorem edge_cableCrossing_one {c : P.Crossing} {a b a' : Fin m} (ha : (a : ℕ) + 1 = a') :
    (P.cable fun _ => m).edge (cableCrossing P m (c, a, b), 1) =
      (cableCrossing P m (c, a', b), 3) := by
  refine edge_cableCrossing_eq ?_
  have h : (a' : ℕ) < P.strandMult (fun _ => m) (c, 0) := a'.isLt
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  simp only [cableEdge, h10, if_false, if_true, h, ha]

/-- The arcs of the cable inside a grid, along the copies of the strand through the darts `0` and
`2`. -/
theorem edge_cableCrossing_two {c : P.Crossing} {a b b' : Fin m} (hb : (b : ℕ) + 1 = b') :
    (P.cable fun _ => m).edge (cableCrossing P m (c, a, b), 2) =
      (cableCrossing P m (c, a, b'), 0) := by
  refine edge_cableCrossing_eq ?_
  have h : (b' : ℕ) < P.strandMult (fun _ => m) (c, 1) := b'.isLt
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h21 : (2 : ZMod 4) ≠ 1 := by decide
  simp only [cableEdge, h20, h21, if_false, if_true, h, hb]

/-- The arcs of `edge_cableCrossing_one` from their other ends. -/
theorem edge_cableCrossing_three {c : P.Crossing} {a b a' : Fin m} (ha : (a : ℕ) + 1 = a') :
    (P.cable fun _ => m).edge (cableCrossing P m (c, a', b), 3) =
      (cableCrossing P m (c, a, b), 1) := by
  rw [← edge_cableCrossing_one ha, Diagram.PD.edge_edge]

/-- The arcs of `edge_cableCrossing_two` from their other ends. -/
theorem edge_cableCrossing_zero {c : P.Crossing} {a b b' : Fin m} (hb : (b : ℕ) + 1 = b') :
    (P.cable fun _ => m).edge (cableCrossing P m (c, a, b'), 0) =
      (cableCrossing P m (c, a, b), 2) := by
  rw [← edge_cableCrossing_two hb, Diagram.PD.edge_edge]

variable [NeZero m]

/-- The places at which the copies leave a grid, as official triples. -/
theorem gridPort_eq_cableEntry (x : P.Dart) (p : Fin m) :
    (((gridPort x p).1.1, ((gridPort x p).1.2.2 : ℕ), ((gridPort x p).1.2.1 : ℕ)),
      (gridPort x p).2) = P.cableEntry (fun _ => m) x p := by
  obtain ⟨c, s⟩ := x
  have h0 : ((0 : Fin m) : ℕ) = 0 := Fin.val_zero m
  have hr : ((Fin.rev 0 : Fin m) : ℕ) = m - 1 := by simp [Fin.val_rev]
  have hp : (p.rev : ℕ) = m - 1 - p := by rw [Fin.val_rev]; omega
  have key : ∀ (i : ZMod 4) {k k' l l' : ℕ}, k = k' → l = l' →
      (((c, k, l), i) : (P.Crossing × ℕ × ℕ) × ZMod 4) = ((c, k', l'), i) := by
    rintro i k _ l _ rfl rfl
    rfl
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hi s with rfl | rfl | rfl | rfl
  exacts [key 0 h0 rfl, key 1 rfl hr, key 2 hr hp, key 3 hp h0]

/-- The arcs of the cable that leave a grid follow the arcs of the diagram. -/
theorem edge_cableCrossing_gridPort (x : P.Dart) (p : Fin m) :
    (P.cable fun _ => m).edge (cableCrossing P m (gridPort x p).1, (gridPort x p).2) =
      (cableCrossing P m (gridPort (P.edge x) p.rev).1, (gridPort (P.edge x) p.rev).2) := by
  have hm : 0 < m := NeZero.pos m
  refine edge_cableCrossing_eq ((congrArg _ (gridPort_eq_cableEntry x p)).trans ?_)
  refine (P.cableEdge_cableEntry (fun _ => m) x p ⟨hm, hm⟩ p.isLt).trans ?_
  refine Eq.trans ?_ (gridPort_eq_cableEntry (P.edge x) p.rev).symm
  rw [cableExit, P.nextInCable_eq_edge (fun _ => m) x ⟨hm, hm⟩]
  refine congrArg _ ?_
  rw [Fin.val_rev]
  show m - 1 - (p : ℕ) = _
  omega

end Official

/-! ### The two conditions -/

variable {D E : Canon.UnorientedDiagram} {m : ℕ} (h : D.IsPlanar)
  (φ : Fin E.numCrossings ≃ Fin D.numCrossings × Fin m × Fin m)

/-- The dart of the official cable in the place of a slot of a code `E` whose crossings are arranged
in grids. -/
def cableDart : Fin E.numCrossings × Fin 4 ≃ ((ofUnoriented D h).cable fun _ => m).Dart :=
  (φ.trans (cableCrossing (ofUnoriented D h) m)).prodCongr (Equiv.refl (Fin 4))

variable {φ}

/-- The dart of a slot named by its place in the grids. -/
theorem cableDart_symm (u : Fin D.numCrossings × Fin m × Fin m) (s : Fin 4) :
    cableDart h φ (φ.symm u, s) = (cableCrossing (ofUnoriented D h) m u, s) :=
  Prod.ext (congrArg (cableCrossing (ofUnoriented D h) m) (φ.apply_symm_apply u)) rfl

/-- A slot is determined by its place in the grids. -/
theorem eq_symm_of_map_eq {y : Fin E.numCrossings × Fin 4}
    {u : (Fin D.numCrossings × Fin m × Fin m) × Fin 4} (hy : Prod.map φ id y = u) :
    y = (φ.symm u.1, u.2) := by
  subst hy
  exact Prod.ext (φ.symm_apply_apply _).symm rfl

/-- The place of a slot that is named by its place in the grids. -/
theorem map_symm (u : Fin D.numCrossings × Fin m × Fin m) (s : Fin 4) :
    Prod.map φ id (φ.symm u, s) = (u, s) :=
  Prod.ext (φ.apply_symm_apply u) rfl

/-- The arcs of the cable of a planar code that leave a grid follow the edges of the code. -/
theorem edge_gridPort [NeZero m] (x : Fin D.numCrossings × Fin 4) (p : Fin m) :
    ((ofUnoriented D h).cable fun _ => m).edge
        (cableCrossing (ofUnoriented D h) m (gridPort x p).1, (gridPort x p).2) =
      (cableCrossing (ofUnoriented D h) m (gridPort (D.edge x) p.rev).1,
        (gridPort (D.edge x) p.rev).2) :=
  edge_cableCrossing_gridPort (P := ofUnoriented D h) x p

/-- The dart of a slot, read from its place in the grids. -/
theorem cableDart_eq_of_map_eq {y : Fin E.numCrossings × Fin 4}
    {u : (Fin D.numCrossings × Fin m × Fin m) × Fin 4} (hy : Prod.map φ id y = u) :
    cableDart h φ y = (cableCrossing (ofUnoriented D h) m u.1, u.2) := by
  subst hy
  rfl

/-- The place of a slot in the grids, read from its dart. -/
theorem map_eq_of_cableDart_eq {y : Fin E.numCrossings × Fin 4}
    {u : (Fin D.numCrossings × Fin m × Fin m) × Fin 4}
    (hy : cableDart h φ y = (cableCrossing (ofUnoriented D h) m u.1, u.2)) :
    Prod.map φ id y = u := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hy
  exact Prod.ext ((cableCrossing (ofUnoriented D h) m).injective h₁) h₂

/-- The number of crossings of its grid that a strand passes before it leaves the grid. -/
theorem cableCoord_cableDart (c : Fin D.numCrossings) (a b : Fin m) (s : Fin 4) :
    ((ofUnoriented D h).cableCoord (fun _ => m) (cableDart h φ (φ.symm (c, a, b), s))).2.2 =
      ![(b : ℕ), m - 1 - a, m - 1 - b, a] s := by
  have key := cableTriple_cableCrossing (P := ofUnoriented D h) (c, a, b)
  rw [cableDart_symm]
  show cableDepth _ _ (cableTriple _ _ (cableCrossing (ofUnoriented D h) m (c, a, b)), s) = _
  rw [key]
  match s with
  | 0 | 1 | 2 | 3 => rfl

/-- **The edges inside the grids** are those of the official cable: `GridEdges` says this of the
slots from which the strand passes further crossings of the grid. -/
theorem gridEdges_iff : GridEdges φ ↔ ∀ y,
    ((ofUnoriented D h).cableCoord (fun _ => m) (cableDart h φ y)).2.2 ≠ 0 →
      cableDart h φ (E.edge y) = ((ofUnoriented D h).cable fun _ => m).edge (cableDart h φ y) := by
  constructor
  · rintro hE ⟨x, s⟩ hy
    obtain ⟨⟨c, a, b⟩, rfl⟩ := φ.symm.surjective x
    rw [cableCoord_cableDart] at hy
    have ha := a.isLt
    have hb := b.isLt
    rw [cableDart_symm]
    match s with
    | 0 =>
      have hb' : b.1 - 1 + 1 = b := Nat.sub_add_cancel (Nat.pos_of_ne_zero hy)
      rw [hE.edge_zero (b := ⟨b - 1, by omega⟩) hb', cableDart_symm]
      exact (edge_cableCrossing_zero hb').symm
    | 1 =>
      have ha' : (a : ℕ) + 1 < m := by
        have : m - 1 - (a : ℕ) ≠ 0 := hy
        omega
      rw [hE.edge_one (a' := ⟨a + 1, ha'⟩) rfl, cableDart_symm]
      exact (edge_cableCrossing_one rfl).symm
    | 2 =>
      have hb' : (b : ℕ) + 1 < m := by
        have : m - 1 - (b : ℕ) ≠ 0 := hy
        omega
      rw [hE.edge_two (b' := ⟨b + 1, hb'⟩) rfl, cableDart_symm]
      exact (edge_cableCrossing_two rfl).symm
    | 3 =>
      have ha' : a.1 - 1 + 1 = a := Nat.sub_add_cancel (Nat.pos_of_ne_zero hy)
      rw [hE.edge_three (a := ⟨a - 1, by omega⟩) ha', cableDart_symm]
      exact (edge_cableCrossing_three ha').symm
  · intro hE
    refine ⟨fun c a b a' ha y hy => ?_, fun c a b b' hb y hy => ?_⟩
    · obtain rfl : y = (φ.symm (c, a, b), 1) := eq_symm_of_map_eq hy
      have hne : m - 1 - (a : ℕ) ≠ 0 := by omega
      refine map_eq_of_cableDart_eq h ((hE _ ?_).trans ?_)
      · rwa [cableCoord_cableDart]
      · rw [cableDart_symm]
        exact edge_cableCrossing_one ha
    · obtain rfl : y = (φ.symm (c, a, b), 2) := eq_symm_of_map_eq hy
      have hne : m - 1 - (b : ℕ) ≠ 0 := by omega
      refine map_eq_of_cableDart_eq h ((hE _ ?_).trans ?_)
      · rwa [cableCoord_cableDart]
      · rw [cableDart_symm]
        exact edge_cableCrossing_two hb

/-- **The edges that leave the grids** are those of the official cable: `PortEdges` says this of the
slots from which the strand passes no further crossing of the grid. -/
theorem portEdges_iff [NeZero m] : PortEdges D φ ↔ ∀ y,
    ((ofUnoriented D h).cableCoord (fun _ => m) (cableDart h φ y)).2.2 = 0 →
      cableDart h φ (E.edge y) = ((ofUnoriented D h).cable fun _ => m).edge (cableDart h φ y) := by
  have h0 : ((0 : Fin m) : ℕ) = 0 := Fin.val_zero m
  have hr : ∀ a : Fin m, m - 1 - (a : ℕ) = 0 ↔ a = Fin.rev 0 := fun a => by
    rw [Fin.ext_iff, Fin.val_rev, h0]
    omega
  constructor
  · rintro hE ⟨x, s⟩ hy
    obtain ⟨⟨c, a, b⟩, rfl⟩ := φ.symm.surjective x
    rw [cableCoord_cableDart] at hy
    obtain ⟨p, hp⟩ : ∃ p, gridPort (c, s) p = ((c, a, b), s) := by
      match s with
      | 0 => exact ⟨a, by simp [gridPort, Fin.ext_iff]; exact hy.symm⟩
      | 1 => exact ⟨b, by simp [gridPort]; exact ((hr a).1 hy).symm⟩
      | 2 => exact ⟨a.rev, by simp [gridPort]; exact ((hr b).1 hy).symm⟩
      | 3 => exact ⟨b.rev, by simp [gridPort, Fin.ext_iff]; exact hy.symm⟩
    have hu := hE (c, s) p (φ.symm (c, a, b), s) ((map_symm _ s).trans hp.symm)
    have key := edge_gridPort h (c, s) p
    rw [hp] at key
    rw [cableDart_eq_of_map_eq h hu, cableDart_symm]
    exact key.symm
  · rintro hE ⟨c, s⟩ p y hy
    have hy' : ((ofUnoriented D h).cableCoord (fun _ => m) (cableDart h φ y)).2.2 = 0 := by
      rw [eq_symm_of_map_eq hy, cableCoord_cableDart]
      match s with
      | 0 | 3 => exact h0
      | 1 | 2 => exact (hr _).2 rfl
    have key := hE y hy'
    rw [cableDart_eq_of_map_eq h hy] at key
    exact map_eq_of_cableDart_eq h (key.trans (edge_gridPort h (c, s) p))

/-- Codes with both kinds of edges have the picture of the official cable. -/
def slotMatch [NeZero m] (hφ : PortEdges D φ ∧ GridEdges φ)
    (hl : E.numFreeCircles = m * D.numFreeCircles) :
    SlotMatch E ((ofUnoriented D h).cable fun _ => m) where
  dart := cableDart h φ
  dart_edge y := (eq_or_ne _ 0).elim ((portEdges_iff h).1 hφ.1 y) ((gridEdges_iff h).1 hφ.2 y)
  dart_turn _ := rfl
  isOver_one _ := rfl
  loops_eq := hl.trans ((ofUnoriented D h).loops_cable_const m).symm

/-- **Both kinds of edges describe the official cable**: a planar code `E` is the official cable of
a planar code `D` with `m` copies of every component, up to the names of the crossings and slots,
exactly when the names can be chosen so that its edges satisfy `PortEdges` and `GridEdges` and it
has `m` circles without crossings for each one of `D`. -/
theorem iso_cable_iff_exists_gridEdges [NeZero m] (hE : E.IsPlanar) :
    (ofUnoriented E hE).Iso ((ofUnoriented D h).cable fun _ => m) ↔
      ∃ F : Canon.UnorientedDiagram, F.IsIso E ∧ F.numFreeCircles = m * D.numFreeCircles ∧
        ∃ φ : Fin F.numCrossings ≃ Fin D.numCrossings × Fin m × Fin m,
          PortEdges D φ ∧ GridEdges φ := by
  constructor
  · intro hi
    set C := (ofUnoriented D h).cable fun _ => m
    have hF := C.isIso_slotCode (ρ := fun _ => 0) fun c => rfl
    have hE' := (ofUnoriented E hE).isIso_slotCode (ρ := fun _ => 0) fun c => rfl
    rw [slotCode_zero_ofUnoriented] at hE'
    refine ⟨C.slotCode fun _ => 0, hF.symm.trans (hi.isIso_toUnoriented.symm.trans hE'),
      (ofUnoriented D h).loops_cable_const m, (cableCrossing (ofUnoriented D h) m).symm, ?_⟩
    have hd : ∀ y, cableDart h (E := C.slotCode fun _ => 0)
        (cableCrossing (ofUnoriented D h) m).symm y = C.slotAt (fun _ => 0) y := fun y =>
      Prod.ext ((cableCrossing (ofUnoriented D h) m).apply_symm_apply y.1) (zero_add _).symm
    have he : ∀ y, cableDart h (E := C.slotCode fun _ => 0)
        (cableCrossing (ofUnoriented D h) m).symm ((C.slotCode fun _ => 0).edge y) =
          C.edge (cableDart h (E := C.slotCode fun _ => 0)
            (cableCrossing (ofUnoriented D h) m).symm y) := fun y => by
      rw [hd, hd, slotAt_edge]
    exact ⟨(portEdges_iff h).2 fun y _ => he y, (gridEdges_iff h).2 fun y _ => he y⟩
  · rintro ⟨F, hF, hl, φ, hφ⟩
    have M := slotMatch h hφ hl
    exact (hF.symm.iso_ofUnoriented hE (LinkDiagram.isPlanar_of_slotMatch M)).trans
      (LinkDiagram.iso_of_slotMatch M _)

end Published3.Links.GridCable
