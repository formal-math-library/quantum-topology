import Canon.Lemmas.Diagram.Cable
import Canon.Lemmas.Diagram.CableSide
import Canon.Lemmas.Links2.Proofs.Diagram.Erasure
import Canon.Other.Proofs.Lemmas.Knot.GridCable.Erasure

/-!
# Blackboard cables as grids of crossings

When every component of a diagram is replaced by `m` parallel copies, every crossing becomes an
`m × m` grid. `Canon.UnorientedDiagram.IsGridCable` describes the codes of this shape, and
`Diagram.PD.cable` is the blackboard cable with prescribed numbers of copies of the components.
The codes of the first kind are those of the blackboard cable with `m` copies of each component.

## Main results

* `Published2.Links.Diagram.isGridCable_cableCode`: the blackboard cable has the shape of grids.
* `Published2.Links.Diagram.iso_cable_iff`: a code is a relabelling of the blackboard cable exactly
  when it is isomorphic to a code of this shape.
-/

namespace Published2.Links.Diagram

open _root_.Diagram PD
open Canon (UnorientedDiagram)
open Canon.UnorientedDiagram (gridPort)

variable (D : UnorientedDiagram) (hD : D.IsPlanar) (m : ℕ)

/-- The code of the blackboard cable with `m` copies of each component, with the slots in place of
the darts. -/
def cableCode : UnorientedDiagram where
  numCrossings := ((ofUnoriented D hD).cable fun _ => m).numCrossings
  numFreeCircles := ((ofUnoriented D hD).cable fun _ => m).loops
  edge := ((ofUnoriented D hD).cable fun _ => m).edgePerm
  edge_edge := ((ofUnoriented D hD).cable fun _ => m).edge_edge
  edge_ne := ((ofUnoriented D hD).cable fun _ => m).edge_ne

/-- The blackboard cable is planar. -/
theorem isPlanar_cableCode : (cableCode D hD m).IsPlanar :=
  (UnorientedDiagram.isPlanar_iff_isPlanarPairing _).2
    ((ofUnoriented D hD).cable fun _ => m).planar.out

/-- The labelled code read from the code of the cable is the cable. -/
theorem iso_cableCode : (ofUnoriented (cableCode D hD m) (isPlanar_cableCode D hD m)).Iso
    ((ofUnoriented D hD).cable fun _ => m) := by
  refine ⟨rfl, Equiv.refl _, fun _ => 0, fun c i => ?_, fun c i => ?_⟩
  · exact (congrArg (fun j : ZMod 4 => ((ofUnoriented D hD).cable fun _ => m).edge (c, j))
      (add_zero i)).trans (Prod.ext rfl (add_zero (M := ZMod 4) _).symm)
  · rw [add_zero]
    exact (isOver_ofUnoriented D hD _).trans (isOver_ofUnoriented _ _ _).symm

/-- A slot at a place of a grid, in the numbering of the cable: the cable counts the two
directions of a grid in the other order. -/
def gridTriple {n m : ℕ} (u : (Fin n × Fin m × Fin m) × Fin 4) : (Fin n × ℕ × ℕ) × ZMod 4 :=
  ((u.1.1, u.1.2.2, u.1.2.1), u.2)

/-- The slot of the cable at a place of a grid. -/
def gridSlot (u : (Fin D.numCrossings × Fin m × Fin m) × Fin 4) :
    ((ofUnoriented D hD).cable fun _ => m).Dart :=
  (ofUnoriented D hD).cableDart (fun _ => m) (gridTriple u) ⟨u.1.2.2.isLt, u.1.2.1.isLt⟩

/-- The crossings of the cable form a grid for each crossing of the diagram. -/
def gridEquiv : Fin (cableCode D hD m).numCrossings ≃ Fin D.numCrossings × Fin m × Fin m :=
  let e : Fin (cableCode D hD m).numCrossings ≃ (_ : Fin D.numCrossings) × (Fin m × Fin m) :=
    (ofUnoriented D hD).cableCode fun _ => m
  e.trans ((Equiv.sigmaEquivProd _ _).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)))

theorem gridEquiv_gridSlot (u : (Fin D.numCrossings × Fin m × Fin m) × Fin 4) :
    Prod.map (gridEquiv D hD m) id (gridSlot D hD m u) = u :=
  Prod.ext ((gridEquiv D hD m).eq_symm_apply.1 rfl) rfl

/-- The edges of the cable are those described on the places of the grids. -/
theorem gridEquiv_edge {u v : (Fin D.numCrossings × Fin m × Fin m) × Fin 4}
    (h : (ofUnoriented D hD).cableEdge (fun _ => m) (gridTriple u) = gridTriple v)
    {y : Fin (cableCode D hD m).numCrossings × Fin 4}
    (hy : Prod.map (gridEquiv D hD m) id y = u) :
    Prod.map (gridEquiv D hD m) id ((cableCode D hD m).edge y) = v := by
  obtain rfl : y = gridSlot D hD m u :=
    (Equiv.prodCongr (gridEquiv D hD m) (Equiv.refl _)).injective
      (hy.trans (gridEquiv_gridSlot D hD m u).symm)
  refine Eq.trans (congrArg (Prod.map (gridEquiv D hD m) id) ?_) (gridEquiv_gridSlot D hD m v)
  exact (cable_edge_cableDart (D := ofUnoriented D hD) _ _).trans (cableDart_inj.2 h)

variable [NeZero m]

/-- The ports of a grid are the darts on its sides. -/
theorem gridTriple_gridPort (x : Fin D.numCrossings × Fin 4) (p : Fin m) :
    gridTriple (gridPort x p) = (ofUnoriented D hD).cableEntry (fun _ => m) x p := by
  obtain ⟨c, i⟩ := x
  have h0 : ((Fin.rev 0 : Fin m) : ℕ) = m - 1 := by simp [Fin.val_rev]
  have hp : (p.rev : ℕ) = m - 1 - p := by rw [Fin.val_rev]; omega
  fin_cases i
  · rfl
  · exact congrArg (fun b => ((c, (p : ℕ), b), (1 : ZMod 4))) h0
  · exact congrArg₂ (fun a b => ((c, a, b), (2 : ZMod 4))) h0 hp
  · exact congrArg₂ (fun a b => ((c, a, b), (3 : ZMod 4))) hp (Fin.val_zero m)

/-- **Blackboard cables as grids.** The code of the blackboard cable with `m` copies of each
component has the shape of `m` blackboard parallels. -/
theorem isGridCable_cableCode : D.IsGridCable (cableCode D hD m) m := by
  refine ⟨(ofUnoriented D hD).loops_cable_const m, gridEquiv D hD m,
    fun x p _ => gridEquiv_edge D hD m ?_, fun c a b a' ha _ => gridEquiv_edge D hD m ?_,
    fun c a b b' hb _ => gridEquiv_edge D hD m ?_⟩
  · have hc : ∀ c, (ofUnoriented D hD).InCable (fun _ => m) c :=
      fun _ => ⟨Nat.pos_of_neZero m, Nat.pos_of_neZero m⟩
    have hp : m - 1 - (p : ℕ) = p.rev := by rw [Fin.val_rev]; omega
    exact (congrArg ((ofUnoriented D hD).cableEdge fun _ => m)
      (gridTriple_gridPort D hD m x p)).trans <|
        (cableEdge_cableEntry _ _ x p (hc _) p.isLt).trans <|
          (congrArg₂ ((ofUnoriented D hD).cableEntry fun _ => m)
            (nextInCable_eq_edge _ _ x (hc _)) hp).trans
              (gridTriple_gridPort D hD m (D.edge x) p.rev).symm
  · have h : (a : ℕ) + 1 < m := ha ▸ a'.isLt
    exact (if_neg (by decide : (1 : ZMod 4) ≠ 0)).trans ((if_pos rfl).trans ((if_pos h).trans
      (congrArg (fun k => ((c, (b : ℕ), k), (3 : ZMod 4))) ha)))
  · have h : (b : ℕ) + 1 < m := hb ▸ b'.isLt
    exact (if_neg (by decide : (2 : ZMod 4) ≠ 0)).trans
      ((if_neg (by decide : (2 : ZMod 4) ≠ 1)).trans ((if_pos rfl).trans ((if_pos h).trans
        (congrArg (fun k => ((c, k, (a : ℕ)), (0 : ZMod 4))) hb))))

/-- **Blackboard cables.** A labelled code is a relabelling of the blackboard cable with `m` copies
of each component exactly when it is read, up to a relabelling, from a code with the shape of `m`
blackboard parallels. -/
theorem iso_cable_iff {E : UnorientedDiagram} (hE : E.IsPlanar) :
    (ofUnoriented E hE).Iso ((ofUnoriented D hD).cable fun _ => m) ↔
      ∃ E₁ : UnorientedDiagram, E₁.IsIso E ∧ D.IsGridCable E₁ m := by
  have hC := isPlanar_cableCode D hD m
  constructor
  · intro h
    exact ⟨_, (isIso_iff_iso_ofUnoriented hC hE).2 ((iso_cableCode D hD m).trans h.symm),
      isGridCable_cableCode D hD m⟩
  · rintro ⟨E₁, hE₁, h⟩
    exact (((isIso_iff_iso_ofUnoriented hC hE).1
      (((isGridCable_cableCode D hD m).isIso h).trans hE₁)).symm).trans (iso_cableCode D hD m)

/-- A code with the shape of blackboard parallels of a planar code is planar, and the labelled code
read from it is the blackboard cable. -/
theorem IsGridCable.iso_cable {E : UnorientedDiagram} (h : D.IsGridCable E m) :
    ∃ hE : E.IsPlanar, (ofUnoriented E hE).Iso ((ofUnoriented D hD).cable fun _ => m) :=
  have hE : E.IsPlanar :=
    ((isGridCable_cableCode D hD m).isIso h).isPlanar_iff.1 (isPlanar_cableCode D hD m)
  ⟨hE, (iso_cable_iff D hD m hE).2 ⟨E, h.isIso h, h⟩⟩

end Published2.Links.Diagram
