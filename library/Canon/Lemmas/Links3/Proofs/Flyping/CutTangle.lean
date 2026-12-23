import Canon.Bridge.Proofs.Diagram.TangleCode
import Canon.Lemmas.Links3.Proofs.Flyping.FlypingCircle
import Canon.Other.Proofs.Lemmas.Knot.Flyping.GluedTangles

/-!
# The tangle that a flyping circle cuts off

A cut of the code of a link diagram has the tangle code of its side
(`Canon.UnorientedDiagram.FlypeCut.tangle`).  This is the official tangle on the chosen side of the
flyping circle of the cut.  The official tangle has the crossing of the circle on its left; the code
has it on its right, so that the ends are numbered from the opposite corner.

## Main results

* `Published3.Links.FlypingCircle.isTangle_ofCut_iff`: the two tangles agree.
-/

namespace Published3.Links.FlypingCircle

open Diagram Diagram.PD Canon.UnorientedVirtualTangleDiagram

variable {U : Canon.UnorientedDiagram} (hp : U.IsPlanar) (C : U.FlypeCut)

/-- A place of the tangle on the side of a cut, as an end of an arc in the disc on the chosen side
of its circle. -/
noncomputable def discPlace : (C.tangle hp).Place → (ofUnoriented U hp).Dart ⊕ (Fin 2 ⊕ Fin 2) :=
  Sum.elim (fun p => .inl ((C.innerEquiv p.1).1, p.2))
    ![.inr (.inr 1), .inr (.inr 0), .inr (.inl 0), .inr (.inl 1)]

/-- The ends of arcs in the disc: the strands that leave the crossing of the circle start at the end
points on the left, and any other dart is kept. -/
theorem arcStart_eq (z : Fin U.numCrossings × Fin 4) : (ofCut hp C).arcStart z =
    if z = (C.c, C.k) then .inr (.inl 0) else if z = (C.c, C.k + 1) then .inr (.inr 0)
      else .inl z := by
  have key : ∀ a b : Fin 4, a = C.k → b = C.k + 1 →
      (if z = (C.c, a) then .inr (.inl 0) else if z = (C.c, b) then .inr (.inr 0) else .inl z :
        (ofUnoriented U hp).Dart ⊕ (Fin 2 ⊕ Fin 2)) =
      if z = (C.c, C.k) then .inr (.inl 0) else if z = (C.c, C.k + 1) then .inr (.inr 0)
        else .inl z := by
    rintro _ _ rfl rfl
    rfl
  exact key _ _ ((by decide : ∀ k : Fin 4, k + 3 + 1 = k) C.k)
    ((by decide : ∀ k : Fin 4, k + 3 + 2 = k + 1) C.k)

/-- The arc of a dart ends at an end point on the right if the circle crosses it. -/
theorem arcEnd_eq (z : Fin U.numCrossings × Fin 4) : (ofCut hp C).arcEnd z =
    if z = C.x then .inr (.inl 1) else if z = C.y then .inr (.inr 1)
      else (ofCut hp C).arcStart (U.edge z) :=
  rfl

/-- The arc of a slot on the side, followed back. -/
theorem arcEnd_edge {z : Fin U.numCrossings × Fin 4} (hz : U.inSide C.c C.k C.side z = true) :
    (ofCut hp C).arcEnd (U.edge z) = (ofCut hp C).arcStart z := by
  have hne : ∀ w, U.inSide C.c C.k C.side (U.edge w) = false → U.edge z ≠ w := fun w hw e => by
    rw [← e, U.edge_edge, hz] at hw
    exact Bool.false_ne_true hw.symm
  rw [arcEnd_eq, if_neg (hne _ C.inSide_edge_x), if_neg (hne _ C.inSide_edge_y), U.edge_edge]

/-- The end of an arc in the disc at a place of the tangle. -/
theorem discPlace_eq (p : (C.tangle hp).Place) :
    discPlace hp C p = (ofCut hp C).arcEnd (U.edge (C.label p)) := by
  have hxy : C.y ≠ C.x := (C.x_ne_y hp).symm
  have hk : ((C.c, C.k + 1) : Fin U.numCrossings × Fin 4) ≠ (C.c, C.k) := by simp
  refine Eq.symm ?_
  rcases p with ⟨a, s⟩ | i
  · have hne : (C.innerEquiv a).1 ≠ C.c := (C.innerEquiv a).2.1
    refine ((arcEnd_edge hp C (C.inSide_label (.inl (a, s)))).trans (arcStart_eq hp C _)).trans ?_
    exact (if_neg fun e => hne (congrArg Prod.fst e)).trans
      (if_neg fun e => hne (congrArg Prod.fst e))
  · fin_cases i
    · exact (congrArg _ (U.edge_edge C.y)).trans ((if_neg hxy).trans (if_pos rfl))
    · exact ((arcEnd_edge hp C (C.inSide_label (.inr 1))).trans (arcStart_eq hp C _)).trans
        ((if_neg hk).trans (if_pos rfl))
    · exact ((arcEnd_edge hp C (C.inSide_label (.inr 2))).trans (arcStart_eq hp C _)).trans
        (if_pos rfl)
    · exact (congrArg _ (U.edge_edge C.x)).trans (if_pos rfl)

/-- The arc at a place of the tangle. -/
theorem arc_discPlace (p : (C.tangle hp).Place) :
    (ofCut hp C).arc (discPlace hp C p) = (ofCut hp C).arcEnd (C.label p) := by
  rcases p with ⟨a, s⟩ | i
  · rfl
  · fin_cases i
    · exact (if_pos ((flypeSide_eq hp C _).trans C.inSide_y)).trans
        (arcEnd_edge hp C C.inSide_y).symm
    · exact congrArg (fun s => (ofCut hp C).arcEnd (C.c, s))
        ((by decide : ∀ k : Fin 4, k + 3 + 2 = k + 1) C.k)
    · exact congrArg (fun s => (ofCut hp C).arcEnd (C.c, s))
        ((by decide : ∀ k : Fin 4, k + 3 + 1 = k) C.k)
    · exact (if_pos ((flypeSide_eq hp C _).trans C.inSide_x)).trans
        (arcEnd_edge hp C C.inSide_x).symm

/-- The edges of the tangle are the arcs in the disc. -/
theorem discPlace_edge (p : (C.tangle hp).Place) :
    discPlace hp C ((C.tangle hp).edge p) = (ofCut hp C).arc (discPlace hp C p) := by
  have h : C.label ((C.tangle hp).edge p) = U.edge (C.label p) := C.label_partner p
  rw [discPlace_eq, arc_discPlace, h, U.edge_edge]

/-- The ends of strands of a tangle diagram with the end points numbered round the boundary,
starting from the top right. -/
def turnedPlace (T : TangleB.PD 2 2) :
    (T.toUnoriented.renumberEnds (Equiv.addRight (2 : Fin 4))).Place ≃ T.Dart :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.addRight (2 : Fin 4)).symm).trans T.placeMap

/-- The arcs of a tangle diagram, with the end points numbered in this way. -/
theorem turnedPlace_edge (T : TangleB.PD 2 2)
    (x : (T.toUnoriented.renumberEnds (Equiv.addRight (2 : Fin 4))).Place) :
    turnedPlace T ((T.toUnoriented.renumberEnds (Equiv.addRight 2)).edge x) =
      T.edge (turnedPlace T x) :=
  (congrArg T.placeMap (map_edge_renumberEnds T.toUnoriented _ x)).trans
    (T.placeMap_edge_toUnoriented _)

variable (T : TangleB.PD 2 2) (e : T.Crossing ≃ {c // c ∈ crossingsInside C})
  (r : T.Crossing → ZMod 4) (e' : Fin (C.tangle hp).numCrossings ≃ T.Crossing)
  (r' : Fin (C.tangle hp).numCrossings → Bool)

/-- The names of the ends of strands of `T` in the disc. -/
def discMap : T.Dart → (ofUnoriented U hp).Dart ⊕ (Fin 2 ⊕ Fin 2) :=
  Sum.map (fun x => ((e x.1 : Fin U.numCrossings), x.2 + r x.1)) id

theorem discMap_turnedPlace (he : ∀ a, (e (e' a) : Fin U.numCrossings) = C.innerEquiv a)
    (hr : ∀ a, r (e' a) = -T.slotShift (e' a) + if r' a then 2 else 0) (p : (C.tangle hp).Place) :
    discMap hp C T e r (turnedPlace T (placeEquiv
      (D' := T.toUnoriented.renumberEnds (Equiv.addRight 2)) e' r' p)) = discPlace hp C p := by
  rcases p with ⟨a, s⟩ | i
  · refine congrArg Sum.inl (Prod.ext (he a) ?_)
    change (show ZMod 4 from s) + (if r' a then 2 else 0) + T.slotShift (e' a) + r (e' a) = s
    rw [hr]
    have key : ∀ (s t : ZMod 4) (b : Bool), s + (if b then 2 else 0) + t +
        (-t + if b then 2 else 0) = s := by decide
    exact key _ _ _
  · fin_cases i <;> rfl

/-- The names of the ends of strands are different. -/
theorem injective_discMap : Function.Injective (discMap hp C T e r) := by
  refine Function.Injective.sumMap ?_ Function.injective_id
  rintro ⟨x, s⟩ ⟨y, t⟩ h
  obtain rfl : x = y := e.injective (Subtype.ext (congrArg Prod.fst h))
  exact Prod.ext rfl (add_right_cancel (congrArg Prod.snd h))

/-- The renumbering carries edges to edges exactly when the names carry arcs to arcs. -/
theorem forall_edge_iff (he : ∀ a, (e (e' a) : Fin U.numCrossings) = C.innerEquiv a)
    (hr : ∀ a, r (e' a) = -T.slotShift (e' a) + if r' a then 2 else 0) :
    (∀ d, discMap hp C T e r (T.edge d) = (ofCut hp C).arc (discMap hp C T e r d)) ↔
      ∀ x, placeEquiv (D' := T.toUnoriented.renumberEnds (Equiv.addRight 2)) e' r'
          ((C.tangle hp).edge x) =
        (T.toUnoriented.renumberEnds (Equiv.addRight 2)).edge (placeEquiv e' r' x) := by
  have key := discMap_turnedPlace hp C T e r e' r' he hr
  constructor
  · intro h x
    refine (turnedPlace T).injective (injective_discMap hp C T e r ?_)
    rw [key, turnedPlace_edge, h, key, discPlace_edge]
  · intro h d
    obtain ⟨y, rfl⟩ := (turnedPlace T).surjective d
    obtain ⟨x, rfl⟩ := (placeEquiv (D := C.tangle hp)
      (D' := T.toUnoriented.renumberEnds (Equiv.addRight 2)) e' r').surjective y
    rw [← turnedPlace_edge, ← h, key, key, discPlace_edge]

/-- The crossings on the side of a cut, as a set of crossings. -/
def innerEquivInside : C.Inner ≃ {c // c ∈ crossingsInside C} :=
  Equiv.subtypeEquivRight fun d => by simp [crossingsInside]

/-- **The tangle on the side of a cut** is the official tangle on the chosen side of its flyping
circle, turned by half a turn.  The code of the cut leaves out circles without crossings. -/
theorem isTangle_ofCut_iff : (ofCut hp C).IsTangle T ∧ T.loops = 0 ↔
    (C.tangle hp).IsIso (T.toUnoriented.renumberEnds (Equiv.addRight 2)) := by
  rw [isIso_iff]
  constructor
  · rintro ⟨⟨e, r, hedge, hover, -⟩, h0⟩
    change T.Crossing ≃ {c // c ∈ crossingsInside C} at e
    let e' : Fin (C.tangle hp).numCrossings ≃ T.Crossing :=
      (C.innerEquiv.trans (innerEquivInside C)).trans e.symm
    let r' : Fin (C.tangle hp).numCrossings → Bool :=
      fun a => decide (r (e' a) + T.slotShift (e' a) = 2)
    refine ⟨h0.symm, e', r', (forall_edge_iff hp C T e r e' r' (fun a => ?_) fun a => ?_).1 hedge⟩
    · exact congrArg Subtype.val (e.apply_symm_apply _)
    · have key : ∀ (b : Bool) (r : ZMod 4),
          (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == b) =
            (decide (1 + r = 1 ∨ 1 + r = 3) == true) →
          r = -(if b then 0 else 1) + if decide (r + (if b then 0 else 1) = 2) then 2 else 0 := by
        decide
      exact key _ _ (hover (e' a, 1))
  · rintro ⟨h0, e', r', h⟩
    change Fin (C.tangle hp).numCrossings ≃ T.Crossing at e'
    let e : T.Crossing ≃ {c // c ∈ crossingsInside C} :=
      e'.symm.trans (C.innerEquiv.trans (innerEquivInside C))
    let r : T.Crossing → ZMod 4 :=
      fun x => -T.slotShift x + if r' (e'.symm x) then 2 else 0
    refine ⟨⟨e, r, (forall_edge_iff hp C T e r e' r' (fun a => ?_) fun a => ?_).2 h, fun x => ?_,
      h0.symm.le.trans (Nat.zero_le _)⟩, h0.symm⟩
    · exact congrArg (fun a => (C.innerEquiv a : Fin U.numCrossings)) (e'.symm_apply_apply a)
    · exact congrArg (fun b => -T.slotShift (e' a) + if r' b then (2 : ZMod 4) else 0)
        (e'.symm_apply_apply a)
    · have key : ∀ (b c : Bool) (t : ZMod 4), (decide (t = 1 ∨ t = 3) == b) =
          (decide (t + (-(if b then 0 else 1) + if c then 2 else 0) = 1 ∨
            t + (-(if b then 0 else 1) + if c then 2 else 0) = 3) == true) := by decide
      exact key _ _ _

end Published3.Links.FlypingCircle
