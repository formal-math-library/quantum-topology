import Canon.Lemmas.Links3.Proofs.Diagram.CodeTables
import Canon.Lemmas.Links3.Proofs.Khovanov.FlowInterval
import Canon.Lemmas.Links3.Proofs.Khovanov.LadybugModel

/-!
# The cube of smoothings of an encoded diagram

A proof of the library checks the squares of the cube of smoothings by a computation with numbers:
one number holds the edges of a link diagram, another one the crossings with the `1`-smoothing, and
a third one the slots on the circles with the label `x`.  From them it computes the circles of a
state, the labellings to which the differential leads along an edge of the cube, and the partners in
a square.  On planar diagrams these are the official circles, the enhanced states that the official
differential joins, and the ends of the intervals in the Khovanov flow category.

## Main results

* `Published3.Links.CircleTables.testBit_circles_iff`: the circles of a state.
* `Published3.Links.CircleTables.mem_next_iff`: the differential along an edge.
* `Published3.Links.CircleTables.mem_partners_iff`: the partners in a square.
-/

open Canon.LinkHomology Canon.LinkHomology.SquareModel Canon.LinkHomology.KhovanovGenerator
open Diagram Diagram.PD KhovanovB

namespace Published3.Links.CircleTables

variable {E : Canon.UnorientedDiagram}

/-- The walks along the circles of a state give the table of its circles. -/
theorem isClassTable_circles (hE : E.numCrossings ≤ 4) (B : Finset (Fin E.numCrossings)) :
    IsClassTable E.edge (E.smoothPartner B)
      (entry (circles (edgeCode E) E.numCrossings (stateIndex B))) := by
  have hedge := fun z : Fin E.numCrossings × Fin 4 => (entry_edgeCode (by omega) z).symm
  exact CodeTables.isClassTable_pack (isClassTable hedge (smoothed_slotIndex B)
    (fun x => relatedBits_walk hedge (smoothed_slotIndex B) x _ x 0 (.refl _) fun j hj => by
      simp at hj) (CodeDegree.isClosed_walk hedge (smoothed_slotIndex B) E.edge_edge
        (E.smoothPartner_involutive B) E.edge_ne (E.smoothPartner_ne B))) hE

/-- Two slots lie on one circle of a state exactly when they have one official circle. -/
theorem stateSetoid_iff (hE : E.IsPlanar) (s : (ofUnoriented E hE).State)
    (x y : Fin E.numCrossings × Fin 4) :
    E.stateSetoid (trueSet s) x y ↔
      (ofUnoriented E hE).dartCircle s x = (ofUnoriented E hE).dartCircle s y := by
  rw [← EnhancedState.circleSlots_eq_iff E hE, ← E.circleThrough_eq_iff]
  simp [Canon.UnorientedDiagram.circleThrough]

/-- **The circles of a state.**  For a planar diagram with at most four crossings, the set of the
slot `x` in the table of the circles of a state contains the slot `y` exactly when `x` and `y` lie
on one circle of this state in the official sense. -/
theorem testBit_circles_iff (hE : E.IsPlanar) (hn : E.numCrossings ≤ 4)
    (s : (ofUnoriented E hE).State) (x y : Fin E.numCrossings × Fin 4) :
    (entry (circles (edgeCode E) E.numCrossings (stateIndex (trueSet s)))
        (slotIndex x)).testBit (slotIndex y) = true ↔
      (ofUnoriented E hE).dartCircle s x = (ofUnoriented E hE).dartCircle s y :=
  ((isClassTable_circles hn (trueSet s)).testBit_iff x _).trans <|
    Iff.trans ⟨fun ⟨_, hz, hxz⟩ => slotIndex_injective hz ▸ hxz, fun hxy => ⟨y, rfl, hxy⟩⟩
      (stateSetoid_iff hE s x y)

/-- A merge keeps the union of the two classes that it joins. -/
theorem rel_or_rel_iff {α : Type*} {r r' : Setoid α} {p q : α} (h : IsMerge r r' p q) (y : α) :
    r' p y ∨ r' q y ↔ r p y ∨ r q y := by
  rw [r'.comm' (x := p), r'.comm' (x := q), r.comm' (x := p), r.comm' (x := q), h.rel_left_iff,
    h.symm.rel_left_iff, or_comm (a := r y q), or_self]

/-- In a planar diagram a change of one smoothing merges two circles or splits one, and the tables
of the circles show it. -/
theorem isCircleTable_of_isPlanar (hE : E.IsPlanar) {B : Finset (Fin E.numCrossings)}
    {a : Fin E.numCrossings} (ha : a ∉ B) {M M' : ℕ → ℕ}
    (hM : IsClassTable E.edge (E.smoothPartner B) M)
    (hM' : IsClassTable E.edge (E.smoothPartner (insert a B)) M') : IsCircleTable E B a M M' := by
  obtain ⟨s0, s2⟩ := slot_numbers a
  obtain ⟨h1, h2, h3⟩ : (∀ y, E.stateSetoid (insert a B) (a, 0) y ∨
      E.stateSetoid (insert a B) (a, 2) y ↔ E.stateSetoid B (a, 0) y ∨ E.stateSetoid B (a, 2) y) ∧
      (E.stateSetoid B (a, 0) (a, 2) ∨ E.stateSetoid (insert a B) (a, 0) (a, 2)) ∧
      ∀ x, ¬ E.stateSetoid B x (a, 0) → ¬ E.stateSetoid B x (a, 2) → ∀ y,
        (E.stateSetoid (insert a B) x y ↔ E.stateSetoid B x y) := by
    rcases hE.isMerge_or_isMerge ha with ⟨-, h⟩ | ⟨-, h⟩
    · exact ⟨rel_or_rel_iff h, .inr h.rel, fun _ h0 h2 _ => h.rel_iff_of_not h0 h2⟩
    · exact ⟨fun y => (rel_or_rel_iff h y).symm, .inl h.rel,
        fun _ h0 _ _ => (h.rel_iff_of_not' h0).symm⟩
  have union {C : Finset (Fin E.numCrossings)} {N : ℕ → ℕ}
      (h : IsClassTable E.edge (E.smoothPartner C) N) (j : ℕ) :
      (N (4 * a) ||| N (4 * a + 2)).testBit j = true ↔
        ∃ y, slotIndex y = j ∧ (E.stateSetoid C (a, 0) y ∨ E.stateSetoid C (a, 2) y) := by
    rw [Nat.testBit_or, Bool.or_eq_true, ← s2, ← s0, h.testBit_iff, h.testBit_iff, ← exists_or]
    exact exists_congr fun y => and_or_left.symm
  refine ⟨hM, hM', ?_, Nat.eq_of_testBit_eq fun j => ?_, fun i hi hj => ?_⟩
  · rw [← s2, ← s0, hM.eq_iff, hM'.eq_iff]
    exact h2
  · rw [Bool.eq_iff_iff, union hM, union hM']
    exact exists_congr fun y => and_congr_right fun _ => h1 y
  · obtain ⟨x, rfl⟩ := exists_slot hi
    have hx : ¬ (E.stateSetoid B (a, 0) x ∨ E.stateSetoid B (a, 2) x) := fun h => by
      rw [(union hM _).2 ⟨x, rfl, h⟩] at hj
      exact Bool.noConfusion hj
    rw [not_or] at hx
    refine Nat.eq_of_testBit_eq fun j => Bool.eq_iff_iff.2 ?_
    rw [hM'.testBit_iff, hM.testBit_iff]
    exact exists_congr fun y => and_congr_right fun _ =>
      h3 x (fun h => hx.1 (Setoid.symm' _ h)) (fun h => hx.2 (Setoid.symm' _ h)) y

/-- The number of an enhanced state in the computation: its binary digits mark the slots on the
circles with the label `x`. -/
noncomputable def labelNumber (hE : E.IsPlanar) (x : EnhancedState (ofUnoriented E hE)) : ℕ :=
  labelIndex (slotLabels (generatorEquiv E hE x))

/-- The digits of the number of an enhanced state are its labels. -/
theorem testBit_labelNumber (hE : E.IsPlanar) (x : EnhancedState (ofUnoriented E hE))
    (d : Fin E.numCrossings × Fin 4) :
    (labelNumber hE x).testBit (slotIndex d) =
      x.label ((ofUnoriented E hE).dartCircle x.state d) := by
  rw [labelNumber, testBit_labelIndex, slotLabels, label_generatorEquiv]
  cases x.label ((ofUnoriented E hE).dartCircle x.state d) <;> simp [labelEquiv]

/-- A labelling of the slots that is constant on circles and labels of the free circles are those of
an enhanced state. -/
theorem exists_enhancedState (hE : E.IsPlanar) (s : (ofUnoriented E hE).State)
    {L : Fin E.numCrossings × Fin 4 → KhovanovLabel}
    (hL : ∀ x y, E.stateSetoid (trueSet s) x y → L x = L y)
    (f : Fin E.numFreeCircles → KhovanovLabel) :
    ∃ x : (ofUnoriented E hE).Circle s → Bool, slotLabels (generatorEquiv E hE ⟨s, x⟩) = L ∧
      ∀ i, (generatorEquiv E hE ⟨s, x⟩).label (.inr i) = f i := by
  obtain ⟨g, hg, hgl⟩ := exists_generator (trueSet s) (Sum.elim L f) fun p q hpq => by
    rcases p with x | i <;> rcases q with y | j
    · exact hL x y ((markedCircle_inl_eq_iff _).1 hpq)
    · exact absurd hpq.symm (markedCircle_inr_ne_inl _ j x)
    · exact absurd hpq (markedCircle_inr_ne_inl _ i y)
    · exact congrArg f (Sum.inr_injective hpq)
  obtain ⟨⟨t, x⟩, rfl⟩ := (generatorEquiv E hE).surjective g
  obtain rfl : t = s := trueSet_injective hg
  exact ⟨x, funext fun d => hgl (.inl d), fun i => hgl (.inr i)⟩

/-- **The differential along an edge of the cube.**  Let `x` be an enhanced state of a planar
diagram whose smoothing at the crossing `a` is the `0`-smoothing.  The computation with the tables
of the circles before and after the change of this smoothing lists the numbers of the enhanced
states that lie over the new state and occur in the official differential of `x`. -/
theorem mem_next_iff (hE : E.IsPlanar) {x : EnhancedState (ofUnoriented E hE)}
    {a : Fin E.numCrossings} (ha : x.state a = false) {M M' : ℕ → ℕ}
    (hM : IsClassTable E.edge (E.smoothPartner (trueSet x.state)) M)
    (hM' : IsClassTable E.edge (E.smoothPartner (trueSet (Function.update x.state a true))) M')
    {k : ℕ} :
    k ∈ next M M' a (labelNumber hE x) ↔
      ∃ y : (ofUnoriented E hE).Circle (Function.update x.state a true) → Bool,
        differentialCoeff (ofUnoriented E hE) ⟨_, y⟩ x ≠ 0 ∧ labelNumber hE ⟨_, y⟩ = k := by
  have ha' : a ∉ trueSet x.state := fun h =>
    Bool.false_ne_true (ha.symm.trans ((EnhancedState.mem_trueSet (n := E.numCrossings) _ a).1 h))
  have hs : trueSet (Function.update x.state a true) = insert a (trueSet x.state) :=
    trueSet_update _ _
  have T := isCircleTable_of_isPlanar hE ha' hM (hs ▸ hM')
  constructor
  · intro hk
    obtain ⟨L, hL, rfl⟩ := T.exists_isSlotStep ha'
      (fun _ _ => slotLabels_congr (generatorEquiv E hE x)) hk
    obtain ⟨y, rfl, hy⟩ := exists_enhancedState hE (Function.update x.state a true)
      (fun u v h => hL.const' u v (hs ▸ h)) fun i => (generatorEquiv E hE x).label (.inr i)
    exact ⟨y, (SlotStep.differentialCoeff_ne_zero_iff hE ha rfl).2 ⟨hL, fun i => (hy i).symm⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact T.mem_next ((SlotStep.differentialCoeff_ne_zero_iff hE ha rfl).1 hy).1

/-- **The partners in a square of the cube.**  Let `w`, `x`, `z` be a chain of Khovanov generators
of a planar diagram with at most three crossings, over the side of a square of the cube along which
the smoothing changes first at `a` and then at `b`.  The computation lists the numbers of the
generators `y` over the other side for which the chain `w`, `y`, `z` is the other end of the
interval of the Khovanov flow category with the end `w`, `x`, `z`. -/
theorem mem_partners_iff (hE : E.IsPlanar) (hn : E.numCrossings ≤ 3)
    {s : (ofUnoriented E hE).State} {a b : (ofUnoriented E hE).Crossing} (hab : a ≠ b)
    (ha : s a = false) (hb : s b = false) {w : (ofUnoriented E hE).Circle s → Bool}
    {x : (ofUnoriented E hE).Circle (Function.update s a true) → Bool}
    {z : (ofUnoriented E hE).Circle (Function.update (Function.update s a true) b true) → Bool}
    (hx : differentialCoeff (ofUnoriented E hE) ⟨_, x⟩ ⟨s, w⟩ ≠ 0)
    (hz : differentialCoeff (ofUnoriented E hE) ⟨_, z⟩ ⟨_, x⟩ ≠ 0) {k : ℕ} :
    k ∈ partners (circleTables E) (stateIndex (trueSet s)) (Fin.val a) (Fin.val b)
        (labelNumber hE ⟨s, w⟩) (labelNumber hE ⟨_, x⟩) (labelNumber hE ⟨_, z⟩) ↔
      ∃ y, IsFlowInterval (ofUnoriented E hE) s a b w x y ⟨_, z⟩ ∧ labelNumber hE ⟨_, y⟩ = k := by
  have hv := Ladybug.isValid_circleTables hE (by
    have h1 : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
    have h2 : (a : ℕ) < E.numCrossings := a.isLt
    have h3 : (b : ℕ) < E.numCrossings := b.isLt
    omega)
  have hb' : Function.update s a true b = false := by rw [Function.update_of_ne hab.symm, hb]
  have sa : trueSet (Function.update s a true) = insert a (trueSet s) := trueSet_update _ _
  have sb : trueSet (Function.update s b true) = insert b (trueSet s) := trueSet_update _ _
  have sab : trueSet (Function.update (Function.update s a true) b true) =
      insert b (insert a (trueSet s)) := (trueSet_update _ _).trans (congrArg _ sa)
  obtain ⟨h1, h1'⟩ := (SlotStep.differentialCoeff_ne_zero_iff hE ha rfl).1 hx
  obtain ⟨h2, h2'⟩ := (SlotStep.differentialCoeff_ne_zero_iff hE hb' rfl).1 hz
  have key (y : (ofUnoriented E hE).Circle (Function.update s b true) → Bool)
      (hy : differentialCoeff (ofUnoriented E hE) ⟨_, y⟩ ⟨s, w⟩ ≠ 0) :=
    (FlowInterval.partner_khovanovSteps_iff hE w x y ⟨_, z⟩).symm.trans
      (FlowInterval.partner_iff_isSlotPartner rfl sa sab sb h1' h2'
        ((SlotStep.differentialCoeff_ne_zero_iff hE hb rfl).1 hy).2)
  refine (SquareModel.mem_partners_iff hn hv h1 (sa ▸ h2)).trans ⟨?_, ?_⟩
  · rintro ⟨K, hK, rfl⟩
    obtain ⟨y, rfl, hy⟩ := exists_enhancedState hE (Function.update s b true)
      (fun u v h => hK.2.2.1.const' u v (sb ▸ h))
      fun i => (generatorEquiv E hE ⟨s, w⟩).label (.inr i)
    exact ⟨y, (key y ((SlotStep.differentialCoeff_ne_zero_iff hE hb rfl).2
      ⟨hK.2.2.1, fun i => (hy i).symm⟩)).2 hK, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, (key y hy.2.2.1.1).1 hy, rfl⟩

end Published3.Links.CircleTables
