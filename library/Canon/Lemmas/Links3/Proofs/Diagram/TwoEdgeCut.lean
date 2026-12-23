import Canon.Bridge.Proofs.Diagram.Code
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.TwoEdgeCut
import Canon.Published3.Diagram.CutFactor

/-!
# Two-edge cuts of planar codes and their two sides

A cut of a planar code through two edges is a two-edge cut of the official link diagram of the code,
apart from the components without crossings, which only the official cut puts on one of the two
sides.  The edges closed up and the diagram on the side of the cut agree as well.

## Main results

* `Published3.Links.TwoEdgeCut.cutEquiv`: the cuts of the code and the official cuts.
* `Published3.Links.TwoEdgeCut.closed_eq_closedArc`: the edges closed up.
* `Published3.Links.TwoEdgeCut.isIsoVia_factor`: the diagram on the side is the official factor.
-/

noncomputable section

namespace Published3.Links.TwoEdgeCut

open Diagram.PD

variable {D : Canon.LinkDiagram} (h : D.IsPlanar)

/-- A cut of a planar code as a cut of the official link diagram, with a choice of the components
without crossings that lie inside. -/
def ofCut (C : D.TwoEdgeCut) (l : Fin D.numFreeCircles → Bool) :
    Published3.TwoEdgeCut (ofUnoriented D.toUnorientedDiagram h) where
  side := C.side
  loopSide := l
  fst := D.edge C.a
  snd := D.edge C.b
  crosses := by
    refine ⟨fun e => C.ne (D.edge.injective e).symm, fun d => ⟨fun hd => ?_, ?_⟩⟩
    · have h1 : C.side (D.edge d).1 ≠ C.side d.1 := by
        rw [hd.1]
        exact fun e => Bool.false_ne_true (e.symm.trans hd.2)
      rcases (C.side_edge d).1 h1 with e | e | e | e
      · exact absurd (hd.1.symm.trans (e ▸ C.side_a)) Bool.false_ne_true
      · exact .inl e
      · exact absurd (hd.1.symm.trans (e ▸ C.side_b)) Bool.false_ne_true
      · exact .inr e
    · rintro (rfl | rfl)
      · exact ⟨C.side_edge_a, (congrArg (fun x => C.side x.1) (D.edge_edge C.a)).trans C.side_a⟩
      · exact ⟨C.side_edge_b, (congrArg (fun x => C.side x.1) (D.edge_edge C.b)).trans C.side_b⟩

/-- Two slots at which every function of the faces takes the same value lie on one face. -/
theorem faceSetoid_of_forall {x y : Fin D.numCrossings × Fin 4}
    (H : ∀ g : Fin D.numCrossings × Fin 4 → ℚ, (∀ d, g (D.turn (D.edge d)) = g d) → g x = g y) :
    D.faceSetoid x y := by
  classical
  have h1 := H (fun z => if D.faceSetoid x z then 1 else 0) fun d => by
    refine if_congr ⟨fun hd => D.faceSetoid.trans' hd (.symm _ _ (.rel _ _ (.inl rfl))),
      fun hd => D.faceSetoid.trans' hd (.rel _ _ (.inl rfl))⟩ rfl rfl
  by_contra hxy
  simp only [if_neg hxy, if_pos (D.faceSetoid.refl' x)] at h1
  exact one_ne_zero h1

/-- When the edges from the outside to the inside are those at `p` and `q`, the edges between the
two sides are those at `p`, `q` and their far ends. -/
theorem side_edge_iff {S : Fin D.numCrossings → Bool} {p q : Fin D.numCrossings × Fin 4}
    (H : ∀ d, S d.1 = false ∧ S (D.edge d).1 = true ↔ d = p ∨ d = q)
    (z : Fin D.numCrossings × Fin 4) :
    S (D.edge z).1 ≠ S z.1 ↔
      z = D.edge p ∨ z = D.edge (D.edge p) ∨ z = D.edge q ∨ z = D.edge (D.edge q) := by
  simp only [D.edge_edge]
  constructor
  · intro hz
    cases h1 : S z.1 <;> cases h2 : S (D.edge z).1
    · exact absurd (h2.trans h1.symm) hz
    · rcases (H z).1 ⟨h1, h2⟩ with e | e
      · exact .inr (.inl e)
      · exact .inr (.inr (.inr e))
    · have h3 : S (D.edge (D.edge z)).1 = true := by rw [D.edge_edge, h1]
      rcases (H (D.edge z)).1 ⟨h2, h3⟩ with e | e
      · exact .inl (by rw [← e, D.edge_edge])
      · exact .inr (.inr (.inl (by rw [← e, D.edge_edge])))
    · exact absurd (h2.trans h1.symm) hz
  · have key : ∀ d, S d.1 = false ∧ S (D.edge d).1 = true →
        S (D.edge d).1 ≠ S d.1 ∧ S (D.edge (D.edge d)).1 ≠ S (D.edge d).1 := fun d hd => by
      rw [D.edge_edge, hd.1, hd.2]
      exact ⟨Bool.false_ne_true.symm, Bool.false_ne_true⟩
    rintro (rfl | rfl | rfl | rfl)
    · exact (key _ ((H _).2 (.inl rfl))).2
    · exact (key _ ((H _).2 (.inl rfl))).1
    · exact (key _ ((H _).2 (.inr rfl))).2
    · exact (key _ ((H _).2 (.inr rfl))).1

/-- An official cut of a planar code as a cut of the code. -/
def toCut (C : Published3.TwoEdgeCut (ofUnoriented D.toUnorientedDiagram h)) : D.TwoEdgeCut where
  side := C.side
  a := D.edge C.fst
  b := D.edge C.snd
  side_a := C.isTwoCut.inside_left
  side_b := C.isTwoCut.inside_right
  ne e := C.crosses.1 (D.edge.injective e).symm
  side_edge := side_edge_iff C.crosses.2
  face_a := D.faceSetoid.trans'
    (faceSetoid_of_forall fun _ hg => (C.isTwoCut.potential_right hg).symm)
    (.rel _ _ (.inl rfl))
  face_b := D.faceSetoid.trans'
    (faceSetoid_of_forall fun _ hg => (C.isTwoCut.potential_left hg).symm)
    (.rel _ _ (.inl rfl))

/-- Two official cuts with the same sides and the same ends of the two arcs are equal. -/
theorem cut_eq {P : Diagram.PD} {S : P.Crossing → Bool} {l : Fin P.loops → Bool}
    {p q p' q' : P.Dart} (hp : p = p') (hq : q = q') {H H'} :
    Published3.TwoEdgeCut.mk S l p q H = ⟨S, l, p', q', H'⟩ := by
  subst hp hq
  rfl

/-- **Cuts.**  The two-edge cuts of the official link diagram of a planar code are the cuts of the
code together with a choice of the components without crossings that lie inside. -/
def cutEquiv : D.TwoEdgeCut × (Fin D.numFreeCircles → Bool) ≃
    Published3.TwoEdgeCut (ofUnoriented D.toUnorientedDiagram h) where
  toFun C := ofCut h C.1 C.2
  invFun C := (toCut h C, C.loopSide)
  left_inv := by
    rintro ⟨⟨side, a, b, h1, h2, h3, h4, h5, h6⟩, l⟩
    simp only [ofCut, toCut, D.edge_edge]
  right_inv C := cut_eq (D.edge_edge C.fst) (D.edge_edge C.snd)

/-- **Edges closed up.**  On the side of the cut the edges with their cut ends joined are the arcs
of the official diagram closed up along the cut. -/
theorem closed_eq_closedArc (C : D.TwoEdgeCut) (l : Fin D.numFreeCircles → Bool)
    {z : Fin D.numCrossings × Fin 4} (hz : C.side z.1 = true) :
    C.closed z = (ofCut h C l).closedArc z := by
  have hne : ∀ d, D.edge d ≠ d := D.edge_ne
  have hab : D.edge C.a ≠ D.edge C.b := fun e => C.ne (D.edge.injective e).symm
  show C.closed z = Diagram.detach D.edge (D.edge C.a) (D.edge C.b) z
  by_cases ha : z = C.a
  · have := TwoEdgeCutLemmas.detach_edge_fst D.edge_edge hne hab
    rw [D.edge_edge, D.edge_edge] at this
    rw [ha, this, C.closed_a]
  by_cases hb : z = C.b
  · have := TwoEdgeCutLemmas.detach_edge_snd D.edge_edge hne hab
    rw [D.edge_edge, D.edge_edge] at this
    rw [hb, this, C.closed_b]
  rw [C.closed_of_ne ha hb, TwoEdgeCutLemmas.detach_of_ne D.edge_edge]
  · rintro rfl
    exact absurd (hz.symm.trans C.side_edge_a) Bool.false_ne_true.symm
  · rintro rfl
    exact absurd (hz.symm.trans C.side_edge_b) Bool.false_ne_true.symm
  · rwa [D.edge_edge]
  · rwa [D.edge_edge]

/-- The crossing of the official factor with the number of a crossing on the side. -/
def factorCrossing (C : D.TwoEdgeCut) (l : Fin D.numFreeCircles → Bool) :
    Fin (Fintype.card C.Inner) ≃ Fin ((ofCut h C l).crossings true).length :=
  C.numbering.trans ((Equiv.subtypeEquivRight fun c =>
    ((ofCut h C l).mem_crossings (b := true) (c := c)).symm).trans
      ((ofCut h C l).nodup_crossings true).getEquiv.symm)

/-- A crossing on the side and the crossing of the official factor are one crossing of the
diagram. -/
theorem get_factorCrossing (C : D.TwoEdgeCut) (l : Fin D.numFreeCircles → Bool)
    (c : Fin (Fintype.card C.Inner)) :
    ((ofCut h C l).crossings true).get (factorCrossing h C l c) = (C.numbering c).1 :=
  congrArg Subtype.val (((ofCut h C l).nodup_crossings true).getEquiv.apply_symm_apply _)

/-- A slot on the side and the dart of the official factor are one slot of the diagram. -/
theorem dart_factorCrossing (C : D.TwoEdgeCut) (l : Fin D.numFreeCircles → Bool)
    (y : Fin (Fintype.card C.Inner) × Fin 4) :
    (ofCut h C l).dart true (factorCrossing h C l y.1, y.2) = C.slot y :=
  Prod.ext (get_factorCrossing h C l y.1) rfl

/-- **The side of a cut.**  The diagram on the side of a cut is the official factor inside the
curve, when no component without crossings lies there. -/
theorem isIsoVia_factor (C : D.TwoEdgeCut) :
    (ofUnoriented C.part.toUnorientedDiagram (C.isPlanar_part h)).IsIsoVia
      ((ofCut h C fun _ => false).factor true) (factorCrossing h C fun _ => false) fun _ => 0 := by
  refine ⟨?_, fun c i => ?_, fun c i => ?_⟩
  · show 0 = (Finset.univ.filter fun l : Fin D.numFreeCircles => false = true).card
    simp
  · refine (ofCut h C fun _ => false).dart_injective true ?_
    refine ((ofCut h C fun _ => false).dart_factorEdge true _).trans ?_
    have h1 : ∀ y : Fin (Fintype.card C.Inner) × ZMod 4, (ofCut h C fun _ => false).dart true
        (factorCrossing h C (fun _ => false) y.1, y.2 + 0) = C.slot y := fun y => by
      rw [add_zero]
      exact dart_factorCrossing h C _ y
    refine (congrArg _ (h1 (c, i))).trans
      ((closed_eq_closedArc h C _ (C.side_slot (c, i))).symm.trans ?_)
    exact (C.slot_edge (c, i)).symm.trans (h1 (C.part.edge (c, i))).symm
  · exact congrArg (fun j : ZMod 4 => decide (j = 1 ∨ j = 3) == true) (add_zero i)

end Published3.Links.TwoEdgeCut
