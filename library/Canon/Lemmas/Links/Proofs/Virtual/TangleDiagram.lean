import Canon.Other.Proofs.Knot.Tangle.Diagram
import Canon.Published.Virtual.TangleDiagram

/-!
# Virtual tangle diagrams as codes and as wired crossings

In a code `Canon.VirtualTangleDiagram b` an involution joins the four slots of the crossings and the
`b` ends of the tangle in pairs, and the ends are numbered in one list. A diagram
`Published.Virtual.TangleDiagram p q` is an element of a free directed circuit algebra: its arcs run
from the `p` incoming ends and the outgoing ends of the crossings to the `q` outgoing ends and the
incoming ends of the crossings. This file translates codes into diagrams, once the incoming and the
outgoing ends of a code are numbered separately, which is always possible. The translation reaches
every diagram and identifies two codes exactly when they are isomorphic.

## Main definitions

* `Published.Links.VirtualTangle.toDiagram`: the diagram of a code.
* `Published.Links.VirtualTangle.ofWiring`: the code of a wiring of crossings.

## Main results

* `Published.Links.VirtualTangle.toDiagram_eq_iff`: two codes have the same diagram exactly when
  they are isomorphic.
* `Published.Links.VirtualTangle.exists_toDiagram`: every diagram comes from a code.
* `Published.Links.VirtualTangle.numPositive_toDiagram`: the numbers of positive crossings agree.
-/

open Canon DirectedCircuitAlgebra Published.Virtual

namespace Published.Links.VirtualTangle

variable {b p q n m : ℕ}

/-- The ends of a crossing as its slots. The outgoing ends `0`, `1` and the incoming ends `0`, `1`
follow each other anticlockwise. The slots do so as well, and they begin with the incoming end of
the lower strand: the incoming end `1` of a positive crossing, the incoming end `0` of a negative
one. -/
def slot (positive : Bool) : Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
  finSumFinEquiv.trans (Equiv.addRight (bif positive then 1 else 2))

/-- The points where arcs start, and those where arcs end, as places of a code whose ends are
numbered by `η` and whose crossings have the signs `s`. -/
def place (η : Fin p ⊕ Fin q ≃ Fin b) (s : Fin n → Bool) :
    (Fin p ⊕ Σ _ : Fin n, Fin 2) ⊕ (Fin q ⊕ Σ _ : Fin n, Fin 2) ≃ (Fin n × Fin 4) ⊕ Fin b :=
  (Equiv.sumSumSumComm _ _ _ _).trans <| (Equiv.sumComm _ _).trans <| Equiv.sumCongr
    ((Equiv.sigmaSumDistrib _ _).symm.trans <|
      (Equiv.sigmaCongrRight fun c => slot (s c)).trans (Equiv.sigmaEquivProd _ _)) η

/-- A renumbering of the crossings, on the points where arcs start or on those where they end. -/
def renumber (k : ℕ) (e : Fin n ≃ Fin m) :
    Fin k ⊕ (Σ _ : Fin n, Fin 2) ≃ Fin k ⊕ (Σ _ : Fin m, Fin 2) :=
  (Equiv.refl _).sumCongr (Equiv.sigmaCongrLeft' e)

/-- The places of renumbered crossings. -/
theorem place_renumber (η : Fin p ⊕ Fin q ≃ Fin b) (e : Fin n ≃ Fin m) {s : Fin n → Bool}
    {s' : Fin m → Bool} (h : ∀ c, s' (e c) = s c)
    (x : (Fin p ⊕ Σ _ : Fin n, Fin 2) ⊕ (Fin q ⊕ Σ _ : Fin n, Fin 2)) :
    place η s' (Sum.map (renumber p e) (renumber q e) x) =
      Sum.map (Prod.map e id) id (place η s x) := by
  have he (c : Fin n) (j : Fin 2) :
      Equiv.sigmaCongrLeft' (β := fun _ => Fin 2) e ⟨c, j⟩ = ⟨e c, j⟩ :=
    (Equiv.eq_symm_apply _).1 (Sigma.ext (e.symm_apply_apply c).symm HEq.rfl)
  rcases x with (i | ⟨c, j⟩) | (i | ⟨c, j⟩)
  · rfl
  · refine (congrArg (fun y => place η s' (Sum.inl (Sum.inr y))) (he c j)).trans ?_
    exact congrArg (fun t => Sum.inl (e c, slot t (Sum.inl j))) (h c)
  · rfl
  · refine (congrArg (fun y => place η s' (Sum.inr (Sum.inr y))) (he c j)).trans ?_
    exact congrArg (fun t => Sum.inl (e c, slot t (Sum.inr j))) (h c)

variable (η : Fin p ⊕ Fin q ≃ Fin b)

/-- A strand leaves along the edge at the places where arcs start, and arrives at the others. -/
theorem direction_place (s : Fin n → Bool) {d : Fin b → Bool} (h : ∀ x, d (η x) = x.isLeft)
    (x : (Fin p ⊕ Σ _ : Fin n, Fin 2) ⊕ (Fin q ⊕ Σ _ : Fin n, Fin 2)) :
    Sum.elim (fun y : Fin n × Fin 4 => ![false, s y.1, true, !s y.1] y.2) d (place η s x) =
      x.isLeft := by
  rcases x with (i | ⟨c, j⟩) | (i | ⟨c, j⟩)
  · exact h _
  · change (![false, s c, true, !s c] : Fin 4 → Bool) (slot (s c) (Sum.inl j)) = true
    generalize s c = t
    revert t j
    decide
  · exact h _
  · change (![false, s c, true, !s c] : Fin 4 → Bool) (slot (s c) (Sum.inr j)) = false
    generalize s c = t
    revert t j
    decide

/-! ### The diagram of a code -/

/-- The ends of every code can be numbered with the incoming and the outgoing ones apart. -/
theorem exists_numbering (D : VirtualTangleDiagram b) :
    ∃ (p q : ℕ) (η : Fin p ⊕ Fin q ≃ Fin b), ∀ x, D.isInward (η x) = x.isLeft := by
  refine ⟨_, _, ((Fintype.equivFin _).symm.sumCongr (Fintype.equivFin _).symm).trans
    (Equiv.sumCompl fun i => D.isInward i = true), ?_⟩
  rintro (i | i)
  · exact ((Fintype.equivFin {i // D.isInward i = true}).symm i).2
  · exact eq_false_of_ne_true ((Fintype.equivFin {i // ¬D.isInward i = true}).symm i).2

section Code

variable (D : VirtualTangleDiagram b) (h : ∀ x, D.isInward (η x) = x.isLeft)

/-- The arcs of a code, from the points where they start to the points where they end. -/
def arc : Fin p ⊕ (Σ _ : Fin D.numCrossings, Fin 2) ≃ Fin q ⊕ (Σ _ : Fin D.numCrossings, Fin 2) :=
  let P := place η D.isPositive
  Equiv.sumIsLeft.symm.trans <| ((P.trans (D.edge.trans P.symm)).subtypeEquiv fun x => by
    rw [← Sum.not_isLeft, ← direction_place η D.isPositive h, ← direction_place η D.isPositive h]
    simp [P, D.edge_outgoing]).trans Equiv.sumIsRight

/-- The edge of a code at the start of an arc leads to the end of the arc. -/
theorem place_arc (t : Fin p ⊕ Σ _ : Fin D.numCrossings, Fin 2) :
    place η D.isPositive (Sum.inr (arc η D h t)) = D.edge (place η D.isPositive (Sum.inl t)) := by
  rw [← Equiv.eq_symm_apply]
  exact Sum.inr_getRight _ _

/-- **The diagram of a code**, an element of `Published.Virtual.TangleDiagram` for every element of
`Canon.VirtualTangleDiagram` and every numbering `η` of its incoming and its outgoing ends. -/
def toDiagram : TangleDiagram p q :=
  Quot.mk _ ⟨D.numCrossings, fun _ => (2, 2), ⟨arc η D h, D.numFreeCircles⟩,
    fun c => ⟨D.isPositive c, rfl, rfl⟩⟩

/-- **The numbers of positive crossings agree**: `Canon.VirtualTangleDiagram.numPositive` of a code
is `Published.Virtual.TangleDiagram.numPositive` of its diagram. -/
theorem numPositive_toDiagram : (toDiagram η D h).numPositive = D.numPositive :=
  Fintype.card_subtype _

end Code

/-! ### Diagrams are isomorphism classes of codes -/

variable {D D' : VirtualTangleDiagram b} (h : ∀ x, D.isInward (η x) = x.isLeft)
  (h' : ∀ x, D'.isInward (η x) = x.isLeft)

/-- A renumbering of the crossings that keeps their signs respects edges exactly when it respects
arcs. -/
theorem forall_edge_iff {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
    (he : ∀ c, D'.isPositive (e c) = D.isPositive c) :
    (∀ x, Sum.map (Prod.map e id) id (D.edge x) = D'.edge (Sum.map (Prod.map e id) id x)) ↔
      ∀ t, renumber q e (arc η D h t) = arc η D' h' (renumber p e t) := by
  have key (t) : Sum.map (Prod.map e id) id (D.edge (place η D.isPositive (Sum.inl t))) =
        D'.edge (Sum.map (Prod.map e id) id (place η D.isPositive (Sum.inl t))) ↔
      renumber q e (arc η D h t) = arc η D' h' (renumber p e t) := by
    rw [← place_arc η D h, ← place_renumber η e he, ← place_renumber η e he, Sum.map_inr,
      Sum.map_inl, ← place_arc η D' h', Equiv.apply_eq_iff_eq, Sum.inr.injEq]
  refine ⟨fun H t => (key t).1 (H _), fun H x => ?_⟩
  obtain ⟨t | u, rfl⟩ := (place η D.isPositive).surjective x
  · exact (key t).2 (H t)
  · obtain ⟨t, rfl⟩ := (arc η D h).surjective u
    rw [place_arc, D.edge_edge, (key t).2 (H t), D'.edge_edge]

/-- **Two codes have the same diagram exactly when they are isomorphic**, in the sense of
`Canon.VirtualTangleDiagram.IsIso`. -/
theorem toDiagram_eq_iff : toDiagram η D h = toDiagram η D' h' ↔ D.IsIso D' := by
  constructor
  · intro H
    obtain ⟨e, _, he⟩ := (freeRel_equivalence _ _).eqvGen_iff.1 (Quot.eqvGen_exact H)
    obtain ⟨hW, hs⟩ := Prod.mk.inj he
    have hs' (c) : D'.isPositive (e c) = D.isPositive c :=
      (congrArg Subtype.val (congrFun hs (e c))).symm.trans
        (congrArg D.isPositive (e.symm_apply_apply c))
    refine ⟨congrArg WiringDiagram.circles hW, funext fun i => by
      rw [← η.apply_symm_apply i, h, h'], e, hs', (forall_edge_iff η h h' hs').2 fun t => ?_⟩
    refine Eq.trans ?_ (Equiv.congr_fun (congrArg WiringDiagram.arc hW) (renumber p e t))
    exact congrArg (fun t => renumber q e (arc η D h t)) ((renumber p e).symm_apply_apply t).symm
  · rintro ⟨hc, -, e, hs, he⟩
    refine Quot.sound ⟨e, rfl, Prod.ext (WiringDiagram.eq_of_arc_circles (fun t => ?_) hc)
      (funext fun c => Subtype.ext ?_)⟩
    · exact ((forall_edge_iff η h h' hs).1 he _).trans
        (congrArg (arc η D' h') ((renumber p e).apply_symm_apply t))
    · exact (hs _).symm.trans (congrArg D'.isPositive (e.apply_symm_apply c))

/-- The code of a wiring of crossings with the signs `s`. -/
def ofWiring (W : WiringDiagram (fun _ : Fin n => (2, 2)) (p, q)) (s : Fin n → Bool) :
    VirtualTangleDiagram b where
  numCrossings := n
  numFreeCircles := W.circles
  edge := (place η s).permCongr ((W.arc.sumCongr W.arc.symm).trans (Equiv.sumComm _ _))
  edge_edge x := by obtain ⟨t | u, rfl⟩ := (place η s).surjective x <;> simp
  edge_ne x := by obtain ⟨t | u, rfl⟩ := (place η s).surjective x <;> simp
  isPositive := s
  isInward i := (η.symm i).isLeft
  edge_outgoing x := by
    have hη (x) : (η.symm (η x)).isLeft = x.isLeft := by rw [Equiv.symm_apply_apply]
    obtain ⟨x, rfl⟩ := (place η s).surjective x
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, direction_place η s hη,
      direction_place η s hη]
    rcases x with t | u <;> rfl

/-- The arcs of the code of a wiring are those of the wiring. -/
theorem arc_ofWiring (W : WiringDiagram (fun _ : Fin n => (2, 2)) (p, q)) (s : Fin n → Bool)
    (h : ∀ x, (ofWiring η W s).isInward (η x) = x.isLeft) : arc η (ofWiring η W s) h = W.arc := by
  refine Equiv.ext fun t => Sum.inr_injective ((place η s).injective ((place_arc η _ h t).trans ?_))
  change (place η s).permCongr _ (place η s (Sum.inl t)) = _
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

/-- **Every diagram is the diagram of a code.** -/
theorem exists_toDiagram (x : TangleDiagram p q) :
    ∃ (D : VirtualTangleDiagram b) (h : ∀ x, D.isInward (η x) = x.isLeft), toDiagram η D h = x := by
  obtain ⟨⟨n, ins, W, g⟩, rfl⟩ := Quot.exists_rep x
  obtain rfl : ins = fun _ => (2, 2) := funext fun c => Prod.ext (g c).2.1 (g c).2.2
  have h (x) : (ofWiring η W fun c => (g c).1).isInward (η x) = x.isLeft :=
    congrArg Sum.isLeft (η.symm_apply_apply x)
  exact ⟨_, h, congrArg (fun a => Quot.mk _ (⟨n, fun _ => (2, 2), ⟨a, W.circles⟩, g⟩ :
    FreeTerm Crossing (p, q))) (arc_ofWiring η W _ h)⟩

end Published.Links.VirtualTangle
