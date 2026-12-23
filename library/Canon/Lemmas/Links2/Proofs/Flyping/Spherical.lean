import Canon.CombinatorialMap.Basic
import Canon.Lemmas.Links2.SameCycle
import Canon.Other.Proofs.Lemmas.Knot.Flyping.FrameCode

/-!
# Spherical frames are combinatorial maps of genus zero

A frame records an alternating link diagram by the under ends of its edges.  The diagram is a graph
with four ends of edges at every crossing, in their cyclic order, so it has a combinatorial map,
whose faces are the black and the white faces of the frame.  The frame is spherical exactly when
this map has genus zero.

## Main definitions and results

* `Published2.Links.Flyping.combinatorialMap F`: the combinatorial map of a frame `F`.
* `Published2.Links.Flyping.isSpherical_iff`: `F` is spherical exactly when its map has genus zero.
-/

open Equiv Canon.Flyping

namespace Published2.Links.Flyping

variable {C : Type*} (F : Frame C)

/-- The rotation of the four ends of edges at each crossing: the under end, the over end, the other
under end and the other over end. -/
def turn : Perm ((C × Bool) × Bool) where
  toFun z := if z.2 then (Frame.flip z.1, false) else (z.1, true)
  invFun z := if z.2 then (z.1, false) else (Frame.flip z.1, true)
  left_inv := by rintro ⟨k, _ | _⟩ <;> simp
  right_inv := by rintro ⟨k, _ | _⟩ <;> simp

/-- The rotation is one step anticlockwise round the crossing. -/
theorem slot_turn (z : (C × Bool) × Bool) :
    Frame.slot (turn z) = ((Frame.slot z).1, (Frame.slot z).2 + 1) := by
  obtain ⟨⟨c, _ | _⟩, _ | _⟩ := z
  exacts [rfl, rfl, rfl, Prod.ext rfl (show (0 : Fin 4) = 3 + 1 from by decide)]

/-- The walk round the faces at an under end. -/
theorem faceStep_false (k : C × Bool) :
    ((turn : Perm ((C × Bool) × Bool))⁻¹ * F.otherEnd) (k, false) = (F.under.symm k, false) := rfl

/-- The walk round the faces at an over end. -/
theorem faceStep_true (k : C × Bool) :
    ((turn : Perm ((C × Bool) × Bool))⁻¹ * F.otherEnd) (k, true) =
      (Frame.flip (F.under k), true) := rfl

/-- The black faces of a frame. -/
abbrev BlackFace : Type _ := Quotient (Relation.EqvGen.setoid fun k l => F.under k = l)

/-- The white faces of a frame. -/
abbrev WhiteFace : Type _ := Quotient (Relation.EqvGen.setoid fun k l => F.whiteNext k = l)

/-- The face on the left of an end of an edge, looking away from the crossing. -/
def face (z : (C × Bool) × Bool) : BlackFace F ⊕ WhiteFace F :=
  if z.2 then .inr ⟦Frame.flip z.1⟧ else .inl ⟦z.1⟧

/-- The walk round the faces stays on one face. -/
theorem face_step (z : (C × Bool) × Bool) :
    face F (((turn : Perm ((C × Bool) × Bool))⁻¹ * F.otherEnd) z) = face F z := by
  obtain ⟨k, _ | _⟩ := z
  · rw [faceStep_false]
    exact congrArg Sum.inl (Quotient.sound (.rel _ _ (F.under.apply_symm_apply k)))
  · rw [faceStep_true]
    refine congrArg Sum.inr (Quotient.sound (.rel _ _ ?_))
    simp [Frame.whiteNext]

/-- The ends of edges on one face are those of one walk round it. -/
theorem face_eq_iff (z z' : (C × Bool) × Bool) :
    face F z = face F z' ↔ (turn⁻¹ * F.otherEnd).SameCycle z z' := by
  refine ⟨fun h => ?_, apply_eq_of_sameCycle (face_step F)⟩
  have hstep : ∀ z, (turn⁻¹ * F.otherEnd).SameCycle z
      (((turn : Perm ((C × Bool) × Bool))⁻¹ * F.otherEnd) z) :=
    fun z => Perm.sameCycle_apply_right.2 (.refl _ _)
  have black : ∀ k l, Relation.EqvGen (fun k l => F.under k = l) k l →
      (turn⁻¹ * F.otherEnd).SameCycle (k, false) (l, false) := by
    intro k l hkl
    induction hkl with
    | rel k l hkl =>
      have := hstep (l, false)
      rw [faceStep_false, ← hkl, symm_apply_apply] at this
      exact hkl ▸ this.symm
    | refl k => exact .refl _ _
    | symm k l _ ih => exact ih.symm
    | trans k l m _ _ h1 h2 => exact h1.trans h2
  have white : ∀ k l, Relation.EqvGen (fun k l => F.whiteNext k = l) k l →
      (turn⁻¹ * F.otherEnd).SameCycle (Frame.flip k, true) (Frame.flip l, true) := by
    intro k l hkl
    induction hkl with
    | rel k l hkl =>
      have hl : Frame.flip l = F.under.symm k := by rw [← hkl]; exact Frame.flip_flip _
      have := hstep (F.under.symm k, true)
      rw [faceStep_true, apply_symm_apply] at this
      exact hl ▸ this.symm
    | refl k => exact .refl _ _
    | symm k l _ ih => exact ih.symm
    | trans k l m _ _ h1 h2 => exact h1.trans h2
  obtain ⟨k, _ | _⟩ := z <;> obtain ⟨l, _ | _⟩ := z'
  · exact black k l (Quotient.exact (Sum.inl_injective h))
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · have := white _ _ (Quotient.exact (Sum.inr_injective h))
    rwa [Frame.flip_flip, Frame.flip_flip] at this

/-- The ends of edges at one crossing are those of one cycle of the rotation. -/
theorem crossing_eq_iff (z z' : (C × Bool) × Bool) : z.1.1 = z'.1.1 ↔ turn.SameCycle z z' := by
  refine ⟨fun h => ?_, apply_eq_of_sameCycle (g := fun z : (C × Bool) × Bool => z.1.1) ?_⟩
  · have hstep : ∀ z : (C × Bool) × Bool, turn.SameCycle z (turn z) :=
      fun z => Perm.sameCycle_apply_right.2 (.refl _ _)
    have first : ∀ (c : C) (b o : Bool), turn.SameCycle ((c, false), false) ((c, b), o) := by
      intro c b o
      have h1 := hstep ((c, false), false)
      have h2 := h1.trans (hstep _)
      have h3 := h2.trans (hstep _)
      cases b <;> cases o
      exacts [.refl _ _, h1, h2, h3]
    obtain ⟨⟨c, b⟩, o⟩ := z
    obtain ⟨⟨c', b'⟩, o'⟩ := z'
    obtain rfl : c = c' := h
    exact (first c b o).symm.trans (first c b' o')
  · rintro ⟨k, _ | _⟩ <;> rfl

/-- The combinatorial map of a frame: its vertices are the crossings, its edges are the edges of the
diagram, numbered by their over ends, and its faces are the black and the white faces. -/
def combinatorialMap [Finite C] :
    CombinatorialMapB ((C × Bool) × Bool) C (C × Bool) (BlackFace F ⊕ WhiteFace F) where
  rot := turn
  flip := F.otherEnd
  vert z := z.1.1
  edge z := if z.2 then z.1 else F.under.symm z.1
  face := face F
  flip_flip := F.otherEnd_otherEnd
  flip_ne := by rintro ⟨k, _ | _⟩ h <;> simp at h
  vert_surjective c := ⟨((c, false), false), rfl⟩
  edge_surjective k := ⟨(k, true), rfl⟩
  face_surjective := by
    rintro (q | q) <;> obtain ⟨k, rfl⟩ := Quotient.exists_rep q
    · exact ⟨(k, false), rfl⟩
    · exact ⟨(Frame.flip k, true), congrArg Sum.inr (congrArg _ (Frame.flip_flip k))⟩
  vert_eq_iff := crossing_eq_iff
  edge_eq_iff := by
    rintro ⟨k, _ | _⟩ ⟨l, _ | _⟩ <;>
      simp [Prod.ext_iff, eq_comm, Equiv.eq_symm_apply]
  face_eq_iff := face_eq_iff F

/-- For the frame of an alternating diagram the map joins the ends of edges as the diagram does. -/
theorem slot_flip_ofDiagram {D : Canon.UnorientedDiagram} (h : D.IsAlternating)
    (z : (Fin D.numCrossings × Bool) × Bool) :
    Frame.slot ((combinatorialMap (Frame.ofDiagram h)).flip z) = D.edge (Frame.slot z) := by
  obtain ⟨k, _ | _⟩ := z
  · obtain ⟨l, rfl⟩ := (Frame.ofDiagram h).under.surjective k
    change Frame.slot ((Frame.ofDiagram h).under.symm ((Frame.ofDiagram h).under l), true) =
      D.edge (Frame.underSlot ((Frame.ofDiagram h).under l))
    rw [symm_apply_apply, ← Frame.edge_ofDiagram h l, D.edge_edge]
    rfl
  · exact (Frame.edge_ofDiagram h k).symm

/-- The number of classes is one exactly when there are elements and all are related. -/
theorem classCount_eq_one_iff {β : Type*} (r : β → β → Prop) :
    classCount r = 1 ↔ Nonempty β ∧ ∀ x y, Relation.EqvGen r x y := by
  rw [classCount, Nat.card_eq_one_iff_unique, and_comm]
  refine and_congr ⟨fun ⟨q⟩ => ⟨q.out⟩, fun ⟨x⟩ => ⟨Quotient.mk _ x⟩⟩
    ⟨fun h x y => ?_, fun h => ⟨?_⟩⟩
  · exact Quotient.exact (h.elim (Quotient.mk (Relation.EqvGen.setoid r) x) (Quotient.mk _ y))
  · rintro ⟨x⟩ ⟨y⟩
    exact Quotient.sound (h x y)

/-- A frame on finitely many crossings is spherical exactly when its combinatorial map has genus
zero. -/
theorem isSpherical_iff [Fintype C] : F.IsSpherical ↔ (combinatorialMap F).HasGenus 0 := by
  have hcount : (Nat.card C : ℤ) - Nat.card (C × Bool) + Nat.card (BlackFace F ⊕ WhiteFace F) =
      2 - 2 * (0 : ℕ) ↔ F.numBlack + F.numWhite = Fintype.card C + 2 := by
    have hf : Nat.card (BlackFace F ⊕ WhiteFace F) = F.numBlack + F.numWhite := Nat.card_sum
    rw [hf, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_bool]
    omega
  rw [Frame.IsSpherical, CombinatorialMapB.HasGenus, hcount, ← and_assoc, classCount_eq_one_iff]
  refine and_congr_left' (and_congr ⟨fun ⟨k⟩ => ⟨(k, true)⟩, fun ⟨z⟩ => ⟨z.1⟩⟩ ⟨fun h => ?_, ?_⟩)
  · -- the ends that the rotation and the edges join to a given one
    let R : (C × Bool) × Bool → (C × Bool) × Bool → Prop := fun z z' =>
      ∃ s ∈ Subgroup.closure {(combinatorialMap F).rot, (combinatorialMap F).flip}, s z = z'
    have symm : ∀ {z z'}, R z z' → R z' z := fun ⟨s, hs, h⟩ =>
      ⟨s⁻¹, inv_mem hs, by rw [← h]; exact s.symm_apply_apply _⟩
    have trans : ∀ {z z' z''}, R z z' → R z' z'' → R z z'' := fun ⟨s, hs, h⟩ ⟨t, ht, h'⟩ =>
      ⟨t * s, mul_mem ht hs, by rw [Perm.mul_apply, h, h']⟩
    have hrot : ∀ z, R z (turn z) := fun z => ⟨_, Subgroup.subset_closure (.inl rfl), rfl⟩
    have hflip : ∀ z, R z (F.otherEnd z) := fun z => ⟨_, Subgroup.subset_closure (.inr rfl), rfl⟩
    have hover : ∀ k l, R (k, true) (l, true) := by
      intro k l
      induction h k l with
      | rel k l hkl =>
        rcases hkl with rfl | rfl
        · exact trans (hflip (k, true)) (hrot (F.under k, false))
        · exact trans (hrot (k, true)) (hrot (Frame.flip k, false))
      | refl k => exact ⟨1, one_mem _, rfl⟩
      | symm k l _ ih => exact symm ih
      | trans k l m _ _ h1 h2 => exact trans h1 h2
    have hall : ∀ z, R z (z.1, true) := by
      rintro ⟨k, _ | _⟩
      exacts [hrot (k, false), ⟨1, one_mem _, rfl⟩]
    exact fun z z' => trans (hall z) (trans (hover z.1 z'.1) (symm (hall z')))
  · intro h k l
    obtain ⟨s, hs, hkl⟩ := h (k, true) (l, true)
    have key : ∀ s ∈ Subgroup.closure {(combinatorialMap F).rot, (combinatorialMap F).flip}, ∀ z,
        Relation.EqvGen (fun k l => F.under k = l ∨ Frame.flip k = l) z.1 (s z).1 := by
      intro s hs
      induction hs using Subgroup.closure_induction with
      | mem s hs =>
        rintro ⟨k, _ | _⟩ <;> rcases hs with rfl | rfl
        · exact .refl _
        · exact .symm _ _ (.rel _ _ (.inl (F.under.apply_symm_apply k)))
        · exact .rel _ _ (.inr rfl)
        · exact .rel _ _ (.inl rfl)
      | one => exact fun z => .refl _
      | mul s t _ _ hs ht => exact fun z => (ht z).trans _ _ _ (hs (t z))
      | inv s _ hs => exact fun z => .symm _ _ (by simpa using hs (s⁻¹ z))
    simpa [hkl] using key s hs (k, true)

end Published2.Links.Flyping
