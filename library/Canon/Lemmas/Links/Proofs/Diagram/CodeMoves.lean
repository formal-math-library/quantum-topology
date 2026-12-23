import Canon.Bridge.Proofs.Diagram.SlotCode
import Canon.Other.Proofs.Lemmas.Knot.SmoothingPlanar
import Canon.Other.Proofs.Lemmas.Knot.SmoothingCircles
import Canon.Lemmas.Diagram.StraightenedPath
import Canon.Lemmas.Diagram.MoveComponents
import Canon.Lemmas.Diagram.Resolve
import Canon.Lemmas.Diagram.FlipTriangle
import Canon.Lemmas.Diagram.TriangleOriented

/-!
# Moves of diagram codes, in two forms

An unoriented link diagram is written in the library as a code `Diagram.PD`, with darts at the
crossings and over strands that may be on any darts, and as a code `Canon.UnorientedDiagram`, with
numbered slots and over strands on the odd ones. `Diagram.PD.toUnoriented` and
`Diagram.PD.ofUnoriented` translate between the two. This file shows that the translation respects
the changes of a diagram: codes that are the same up to relabelling, crossings that are erased, the
three Reidemeister moves, the change of a crossing and its two smoothings.

## Main results

* `Published.Links.Diagram.isIso_toUnoriented_iff`: codes that are the same up to relabelling.
* `Published.Links.Diagram.erases_iff`: erasing crossings.
* `Published.Links.Diagram.addsCurl_iff`: curls of both signs.
* `Published.Links.Diagram.addsBigon_iff`: the second Reidemeister move.
* `Published.Links.Diagram.flipsTriangle_iff_isReidemeisterThree`: the third Reidemeister move.
* `Published.Links.Diagram.isIso_crossingChange`: the change of a crossing.
* `Published.Links.Diagram.isIso_resolve`: the smoothings of a crossing.
-/

namespace Published.Links.Diagram

open _root_.Diagram _root_.Diagram.PD
open Canon (UnorientedDiagram generatedSetoid)

variable {D E : UnorientedDiagram} {P Q : PD}

/-- Reading a planar code as a code with labelled darts and back gives the code. -/
theorem toUnoriented_ofUnoriented (D : UnorientedDiagram) (h : D.IsPlanar) :
    (ofUnoriented D h).toUnoriented = D :=
  (slotCode_slotShift _).symm.trans (slotCode_zero_ofUnoriented D h)

/-- The number of components of a code read with the over strands on the odd slots. -/
theorem numComponents_toUnoriented (P : PD) :
    P.toUnoriented.numComponents = P.numComponentsB := by
  rw [← slotCode_slotShift, numComponents_slotCode]

/-- The number of components of a planar code read as a code with labelled darts. -/
theorem numComponents_ofUnoriented (D : UnorientedDiagram) (h : D.IsPlanar) :
    (ofUnoriented D h).numComponentsB = D.numComponents := by
  rw [← numComponents_toUnoriented, toUnoriented_ofUnoriented]

/-- Two planar codes are the same up to renumbering exactly when they are as codes with labelled
darts. -/
theorem iso_ofUnoriented_iff (hD : D.IsPlanar) (hE : E.IsPlanar) :
    (ofUnoriented D hD).Iso (ofUnoriented E hE) ↔ D.IsIso E := by
  refine ⟨fun h => ?_, fun h => h.iso_ofUnoriented hD hE⟩
  simpa only [toUnoriented_ofUnoriented] using h.isIso_toUnoriented

/-- Two codes with labelled darts are the same up to relabelling exactly when the codes read from
them are. -/
theorem isIso_toUnoriented_iff : P.toUnoriented.IsIso Q.toUnoriented ↔ P.Iso Q := by
  refine ⟨fun h => ?_, fun h => h.isIso_toUnoriented⟩
  exact P.iso_ofUnoriented_toUnoriented.symm.trans ((h.iso_ofUnoriented P.isPlanar_toUnoriented
    Q.isPlanar_toUnoriented).trans Q.iso_ofUnoriented_toUnoriented)

/-- Pulled straight through some crossings, the arcs join no darts that are not joined by the arcs
and the straight passages through these crossings. -/
theorem generatedSetoid_of_straightened (cs : List P.Crossing) {a : P.Dart → P.Dart}
    (ha : ∀ c ∈ cs, ∀ i, a (c, i) = (c, i + 2)) (u : P.Dart) :
    generatedSetoid P.edge a u (P.straightened cs u) := by
  suffices h : Linked P.edge a u (P.straightened cs u) by
    refine Linked.rec_on (r := generatedSetoid P.edge a) ?_ ?_ ?_ h
    · exact (generatedSetoid P.edge a).iseqv
    · exact fun x => .rel _ _ (Or.inl rfl)
    · exact fun x => .rel _ _ (Or.inr rfl)
  suffices key : ∀ v w, Linked (P.straightened cs) a v w → Linked P.edge a v w from
    key _ _ (linked_left _ _ u)
  induction cs with
  | nil => exact fun _ _ h => h
  | cons c cs ih =>
    intro v w h
    have h0 : a (c, 0) = (c, 2) := ha c List.mem_cons_self 0
    have h1 : a (c, 1) = (c, 3) := ha c List.mem_cons_self 1
    refine ih (fun c' hc' => ha c' (List.mem_cons_of_mem _ hc')) _ _ (Linked.of_detach (c, 0) ?_)
    rw [h0]
    refine Linked.of_detach (c, 1) ?_
    rw [h1]
    exact h

/-- The slots of a code are joined by edges and straight passages through some crossings as the
darts are. -/
theorem throughSetoid_toUnoriented_iff (cs : List P.Crossing) (x y : Fin P.numCrossings × Fin 4) :
    P.toUnoriented.throughSetoid cs.toFinset x y ↔
      generatedSetoid P.edge (P.passThrough cs id) (P.slotMap x) (P.slotMap y) := by
  refine (Canon.generatedSetoid_map_iff P.slotMap P.slotMap_edge_toUnoriented fun x => ?_).symm
  have hmem : x.1 ∈ cs.toFinset ↔ (P.slotMap x).1 ∈ cs := List.mem_toFinset
  by_cases h : x.1 ∈ cs.toFinset
  · rw [passThrough_of_mem _ _ (hmem.1 h)]
    refine (congrArg P.slotMap (if_pos h)).trans ?_
    exact Prod.ext rfl (add_right_comm (G := ZMod 4) _ _ _)
  · rw [passThrough_of_notMem _ _ (mt hmem.2 h)]
    exact congrArg P.slotMap (if_neg h)

/-- Straightened arcs, on slots. -/
theorem throughSetoid_straightened (cs : List P.Crossing) {x y : Fin P.numCrossings × Fin 4}
    (h : P.straightened cs (P.slotMap x) = P.slotMap y) :
    P.toUnoriented.throughSetoid cs.toFinset x y := by
  rw [throughSetoid_toUnoriented_iff, ← h]
  exact generatedSetoid_of_straightened cs
    (fun c hc i => P.passThrough_of_mem (cs := cs) id (d := (c, i)) hc) _

/-- **Erasing crossings.** A code with labelled darts that arises from another by pulling the
strands straight through some crossings is, read with the over strands on the odd slots, the same
with these crossings erased. -/
theorem isErasure_of_erasesVia {cs : List P.Crossing} (hcs : cs.Nodup)
    {f : Q.Crossing → P.Crossing} {r : Q.Crossing → ZMod 4} (h : P.ErasesVia cs Q f r) :
    P.toUnoriented.IsErasure cs.toFinset (Q.slotCode fun x => P.slotShift (f x) - r x) f := by
  have hr : ∀ c : P.Crossing, (∃ x, f x = c) ↔ c ∉ cs.toFinset := fun c => by
    rw [List.mem_toFinset, h.2.2.1 c]
    push Not
    rfl
  set ρ : Q.Crossing → ZMod 4 := fun x => P.slotShift (f x) - r x
  have hm : ∀ y : Fin Q.numCrossings × Fin 4, P.slotMap (Prod.map f id y) =
      (f (Q.slotAt ρ y).1, (Q.slotAt ρ y).2 + r (Q.slotAt ρ y).1) := by
    rintro ⟨c, s⟩
    have key : ∀ s a b : ZMod 4, s + a = a - b + (ZMod.finEquiv 4) s + b := by decide
    exact Prod.ext rfl (key s _ _)
  refine ⟨h.2.1, hr, fun x => ?_, ?_⟩
  · refine (Canon.UnorientedDiagram.mem_closureUnder_passThrough_iff _ _).2
      (throughSetoid_straightened cs ?_)
    refine (congrArg (P.straightened cs) (hm x)).trans ((h.2.2.2.1 _ _).trans ?_)
    exact (congrArg (fun d : Q.Dart => (f d.1, d.2 + r d.1)) (Q.slotAt_edge ρ x)).symm.trans
      (hm _).symm
  · exact (numComponents_slotCode _ _).trans
      ((h.numComponents_eq hcs).trans (numComponents_toUnoriented P).symm)

/-- **Erasing crossings, back.** A planar code that arises by erasing crossings from a code with
the over strands on the odd slots is, with labelled darts, the code with the strands pulled straight
through these crossings. -/
theorem erasesVia_of_isErasure {cs : List P.Crossing} (hcs : cs.Nodup) (hE : E.IsPlanar)
    {e : Fin E.numCrossings → P.Crossing} (h : P.toUnoriented.IsErasure cs.toFinset E e) :
    P.ErasesVia cs (ofUnoriented E hE) e fun x => P.slotShift (e x) := by
  have hr : ∀ c : P.Crossing, c ∈ cs ↔ ∀ x, e x ≠ c := fun c => by
    have h1 : (∃ x, e x = c) ↔ c ∉ cs.toFinset := h.mem_range c
    rw [List.mem_toFinset] at h1
    rw [← not_iff_not, ← h1]
    push Not
    rfl
  have hedge : ∀ (x : (ofUnoriented E hE).Crossing) (i : ZMod 4),
      P.straightened cs (e x, i + P.slotShift (e x)) =
        (e ((ofUnoriented E hE).edge (x, i)).1, ((ofUnoriented E hE).edge (x, i)).2 +
          P.slotShift (e ((ofUnoriented E hE).edge (x, i)).1)) := by
    intro x i
    have hx : e x ∉ cs := fun hc => (hr (e x)).1 hc x rfl
    have hd := P.straightened_fst_not_mem (d := (e x, i + P.slotShift (e x))) hx
    obtain ⟨y, hy⟩ : ∃ y, e y = (P.straightened cs (e x, i + P.slotShift (e x))).1 := by
      by_contra hne
      exact hd ((hr _).2 fun y hy => hne ⟨y, hy⟩)
    obtain ⟨j, hj⟩ : ∃ j : ZMod 4, P.straightened cs (e x, i + P.slotShift (e x)) =
        (e y, j + P.slotShift (e y)) :=
      ⟨_ - P.slotShift (e y), Prod.ext hy.symm (sub_add_cancel _ _).symm⟩
    have hxy : E.edge (x, i) = (y, j) := by
      refine h.edge_eq (fun he => ?_) (throughSetoid_straightened cs hj)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact P.straightened_ne cs _ hj
    refine hj.trans ?_
    exact congrArg (fun z : (ofUnoriented E hE).Dart => (e z.1, z.2 + P.slotShift (e z.1))) hxy.symm
  have hover : ∀ (x : Fin E.numCrossings) (i : ZMod 4),
      P.isOver (e x, i + P.slotShift (e x)) = (ofUnoriented E hE).isOver (x, i) := fun x i =>
    (P.isOver_slotMap (e x, i)).trans (by simp [ofUnoriented, overOfOdd])
  have hQ : P.ErasesVia cs { ofUnoriented E hE with loops := P.loops + P.closedStrands cs } e
      fun x => P.slotShift (e x) := ⟨rfl, h.1, hr, hedge, hover⟩
  refine ⟨?_, h.1, hr, hedge, hover⟩
  have h1 := hQ.numComponents_eq hcs
  have h2 := h.numComponents_eq
  rw [numComponents_toUnoriented, ← h1, ← numComponents_ofUnoriented E hE] at h2
  exact Nat.add_left_cancel h2

/-- A relabelling of a code with crossings erased is such a code. -/
theorem erases_of_iso {Q' : PD} {cs : List P.Crossing} (h : P.Erases cs Q) (hi : Q.Iso Q') :
    P.Erases cs Q' := by
  obtain ⟨f, r, hl, hf, hmem, hedge, hover⟩ := h
  obtain ⟨hl', e, ρ, hedge', hover'⟩ := hi
  refine ⟨fun y => f (e.symm y), fun y => r (e.symm y) - ρ (e.symm y), hl'.symm.trans hl,
    hf.comp e.symm.injective, fun b => (hmem b).trans e.symm.surjective.forall, ?_, ?_⟩
  all_goals
    intro y i
    obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨j, rfl⟩ : ∃ j, i = j + ρ x := ⟨i - ρ x, (sub_add_cancel _ _).symm⟩
  · simp only [hedge', e.symm_apply_apply, add_assoc, add_sub_cancel, hedge]
  · simp only [hover', e.symm_apply_apply, add_assoc, add_sub_cancel, hover]

/-- **Erasing crossings in the two kinds of codes.** The code `Q` is the code `P` with the strands
pulled straight through some crossings exactly when, read with the over strands on the odd slots
and up to renumbering, it is `P` with these crossings erased. -/
theorem erases_iff {cs : List P.Crossing} (hcs : cs.Nodup) :
    P.Erases cs Q ↔
      ∃ E e, Q.toUnoriented.IsIso E ∧ P.toUnoriented.IsErasure cs.toFinset E e := by
  constructor
  · rintro ⟨f, r, h⟩
    exact ⟨Q.slotCode fun x => P.slotShift (f x) - r x, f,
      Q.isIso_slotCode (isOver_slot_pullback (ρ := P.slotShift) h.2.2.2.2 isOver_one_add_slotShift),
      isErasure_of_erasesVia hcs h⟩
  · rintro ⟨E, e, hi, h⟩
    have hE : E.IsPlanar := hi.isPlanar_iff.1 Q.isPlanar_toUnoriented
    exact erases_of_iso ⟨e, _, erasesVia_of_isErasure hcs hE h⟩
      ((hi.symm.iso_ofUnoriented hE Q.isPlanar_toUnoriented).trans Q.iso_ofUnoriented_toUnoriented)

/-- An arc of a code joins two slots exactly when it joins their darts. -/
theorem edge_toUnoriented_eq_iff (x y : Fin P.numCrossings × Fin 4) :
    P.toUnoriented.edge x = y ↔ P.edge (P.slotMap x) = P.slotMap y :=
  P.slotMap.apply_eq_iff_eq.symm.trans
    (iff_of_eq (congrArg (· = P.slotMap y) (P.slotMap_edge_toUnoriented x)))

/-- The next slots are the next darts. -/
theorem slotMap_add_one (c : P.Crossing) (s : Fin 4) :
    P.slotMap (c, (s + 1 : Fin 4)) = P.rot (P.slotMap (c, s)) :=
  Prod.ext rfl ((by decide : ∀ s a : ZMod 4, s + 1 + a = s + a + 1) s _)

/-- The code `P` is `Q` with a curl added exactly when, read with the over strands on the odd
slots, it has a kink, at an even slot for a positive curl and at an odd slot for a negative one,
and `Q` arises by erasing its crossing, up to renumbering. -/
theorem addsCurl_iff {b : Bool} : AddsCurl b Q P ↔
    ∃ (c : Fin P.toUnoriented.numCrossings) (s : Fin 4) (E : UnorientedDiagram) (e : _),
      P.toUnoriented.IsKink c s ∧ (b = true ↔ Even (s : ℕ)) ∧
        Q.toUnoriented.IsIso E ∧ P.toUnoriented.IsErasure {c} E e := by
  have hk : ∀ (c : P.Crossing) (s : Fin 4), P.toUnoriented.IsKink c s ↔
      P.edge (P.slotMap (c, s)) = P.rot (P.slotMap (c, s)) := fun c s => by
    rw [← slotMap_add_one]
    exact edge_toUnoriented_eq_iff (c, s) (c, s + 1)
  have ho : ∀ (c : P.Crossing) (s : Fin 4),
      P.isOver (P.slotMap (c, s)) = !b ↔ (b = true ↔ Even (s : ℕ)) := fun c s => by
    have key : ∀ (b : Bool) (s : Fin 4), decide (s = 1 ∨ s = 3) = !b ↔
        (b = true ↔ Even (s : ℕ)) := by decide
    exact (iff_of_eq (congrArg (· = !b) (P.isOver_slotMap (c, s)))).trans (key b s)
  have he : ∀ c : P.Crossing, P.Erases [c] Q ↔
      ∃ E e, Q.toUnoriented.IsIso E ∧ P.toUnoriented.IsErasure {c} E e := fun c =>
    erases_iff (List.nodup_singleton c)
  constructor
  · rintro ⟨d, h1, h2, h3⟩
    obtain ⟨⟨c, s⟩, rfl⟩ := P.slotMap.surjective d
    obtain ⟨E, e, h4, h5⟩ := (he c).1 h3
    exact ⟨c, s, E, e, (hk c s).2 h1, (ho c s).1 h2, h4, h5⟩
  · rintro ⟨c, s, E, e, h1, h2, h3, h4⟩
    exact ⟨P.slotMap (c, s), (hk c s).1 h1, (ho c s).2 h2, (he c).2 ⟨E, e, h3, h4⟩⟩

/-- The code `P` is `Q` with one strand pushed over another exactly when, read with the over strands
on the odd slots and up to renumbering, `Q` arises from `P` by a second Reidemeister move that takes
a bigon out. -/
theorem addsBigon_iff : AddsBigon Q P ↔
    ∃ E, Q.toUnoriented.IsIso E ∧ P.toUnoriented.IsReidemeisterTwo E := by
  have hb : ∀ (c d : P.Crossing) (s t : Fin 4), P.toUnoriented.IsBigon c d (s + 1) t ↔
      c ≠ d ∧ P.edge (P.rot (P.slotMap (c, s))) = P.slotMap (d, t) ∧
        P.edge (P.rot (P.slotMap (d, t))) = P.slotMap (c, s) ∧
        P.isOver (P.slotMap (c, s)) ≠ P.isOver (P.slotMap (d, t)) := fun c d s t => by
    refine and_congr_right fun _ => and_congr ?_ (and_congr ?_ ?_)
    · rw [← slotMap_add_one]
      exact edge_toUnoriented_eq_iff (c, s + 1) (d, t)
    · rw [← slotMap_add_one, show s + 1 + 3 = s by revert s; decide]
      exact (edge_toUnoriented_eq_iff (c, s) (d, t + 1)).trans
        ⟨fun h => (congrArg P.edge h).symm.trans (P.edge_edge _),
          fun h => (congrArg P.edge h).symm.trans (P.edge_edge _)⟩
    · have key : ∀ s t : Fin 4, ((s + 1 : Fin 4) : ℕ) % 2 = (t : ℕ) % 2 ↔
          decide (s = 1 ∨ s = 3) ≠ decide (t = 1 ∨ t = 3) := by decide
      exact (key s t).trans (iff_of_eq (congrArg₂ (· ≠ ·) (P.isOver_slotMap (c, s)).symm
        (P.isOver_slotMap (d, t)).symm))
  have he : ∀ c d : P.Crossing, c ≠ d → (P.Erases [c, d] Q ↔
      ∃ E e, Q.toUnoriented.IsIso E ∧ P.toUnoriented.IsErasure {c, d} E e) := fun c d h => by
    have hs : [c, d].toFinset = {c, d} := by simp
    exact hs ▸ erases_iff (by simpa using h)
  constructor
  · rintro ⟨x, y, h0, h1, h2, h3, h4⟩
    obtain ⟨⟨c, s⟩, rfl⟩ := P.slotMap.surjective x
    obtain ⟨⟨d, t⟩, rfl⟩ := P.slotMap.surjective y
    obtain ⟨E, e, h5, h6⟩ := (he c d h0).1 h4
    exact ⟨E, h5, c, d, _, t, e, (hb c d s t).2 ⟨h0, h1, h2, h3⟩, h6⟩
  · rintro ⟨E, h5, c, d, s, t, e, h, h6⟩
    obtain ⟨s, rfl⟩ : ∃ s' : Fin 4, s = s' + 1 := ⟨s - 1, (sub_add_cancel s 1).symm⟩
    obtain ⟨h0, h1, h2, h3⟩ := (hb c d s t).1 h
    exact ⟨P.slotMap (c, s), P.slotMap (d, t), h0, h1, h2, h3, (he c d h0).2 ⟨E, e, h5, h6⟩⟩

/-- A strand is moved across a triangle when this is so for a triangle named so that the strand
through the arc from the first to the second corner passes over both. -/
theorem flipsTriangle_iff_exists_over : P.FlipsTriangle Q ↔
    ∃ a b c : P.Dart, a.1 ≠ b.1 ∧ b.1 ≠ c.1 ∧ a.1 ≠ c.1 ∧
      P.edge (P.rot a) = b ∧ P.edge (P.rot b) = c ∧ P.edge (P.rot c) = a ∧
      P.isOver a = false ∧ P.isOver b = true ∧ (P.flipTriangle a b c).Iso Q := by
  rw [flipsTriangle_iff]
  constructor
  · rintro ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, ho, h⟩
    have e₁ := P.trianglePerm_rotate hab hbc hac
    have e₂ := P.trianglePerm_rotate hbc hac.symm hab.symm
    cases ha : P.isOver a <;> cases hb : P.isOver b <;> cases hc : P.isOver c <;>
      simp only [ha, hb, hc, and_self, not_true_eq_false, reduceCtorEq, and_false, false_and,
        not_false_eq_true] at ho
    · exact ⟨b, c, a, hbc, hac.symm, hab.symm, h₂, h₃, h₁, hb, hc, by rwa [flipTriangle, e₁]⟩
    · exact ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, ha, hb, h⟩
    · exact ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, ha, hb, h⟩
    · exact ⟨c, a, b, hac.symm, hab, hbc.symm, h₃, h₁, h₂, hc, ha, by
        rwa [flipTriangle, e₂, e₁]⟩
    · exact ⟨b, c, a, hbc, hac.symm, hab.symm, h₂, h₃, h₁, hb, hc, by rwa [flipTriangle, e₁]⟩
    · exact ⟨c, a, b, hac.symm, hab, hbc.symm, h₃, h₁, h₂, hc, ha, by
        rwa [flipTriangle, e₂, e₁]⟩
  · rintro ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, ha, hb, h⟩
    exact ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, by simp [ha, hb], h⟩

/-- The exchange of the ends at the corners of a triangle, on slots and on darts. -/
theorem slotMap_triangleSlide {a b c : P.Crossing} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (s t u : Fin 4) (x : Fin P.numCrossings × Fin 4) :
    P.slotMap (P.toUnoriented.triangleSlide a b c (s + 1) t u x) =
      P.trianglePerm (P.slotMap (a, s)) (P.slotMap (b, t)) (P.slotMap (c, u)) (P.slotMap x) := by
  have hsw : ∀ x y z : Fin P.numCrossings × Fin 4, P.slotMap (Equiv.swap x y z) =
      Equiv.swap (P.slotMap x) (P.slotMap y) (P.slotMap z) := fun x y z =>
    P.slotMap.injective.map_swap x y z
  have hrot : ∀ (c : P.Crossing) (s : Fin 4), P.rot (P.slotMap (c, s)) =
    P.slotMap (c, (s + 1 : Fin 4)) := fun c s => (slotMap_add_one c s).symm
  have hopp : ∀ (c : P.Crossing) (s : Fin 4), P.opp (P.slotMap (c, s)) =
    P.slotMap (c, (s + 2 : Fin 4)) := fun c s =>
      Prod.ext rfl ((by decide : ∀ s a : ZMod 4, s + a + 2 = s + 2 + a) s _)
  have hcomm : ∀ (a b : P.Crossing), a ≠ b → ∀ s t : Fin 4,
      Equiv.swap ((a, s + 2) : Fin P.numCrossings × Fin 4) (b, t) * Equiv.swap (a, s) (b, t + 2) =
        Equiv.swap (a, s) (b, t + 2) * Equiv.swap (a, s + 2) (b, t) := fun a b h s t =>
    (Equiv.Perm.disjoint_swap_swap (by
      have h1 : s + 2 ≠ s := by revert s; decide
      have h2 : t ≠ t + 2 := by revert t; decide
      simp [h, h.symm, h1, h2])).commute
  have key : P.toUnoriented.triangleSlide a b c (s + 1) t u =
      Equiv.swap ((a, s + 1) : Fin P.numCrossings × Fin 4) (b, t + 2) *
        Equiv.swap (a, s + 1 + 2) (b, t) * Equiv.swap (b, t + 1) (c, u + 2) *
        Equiv.swap (b, t + 1 + 2) (c, u) * Equiv.swap (c, u + 1) (a, s + 2) *
        Equiv.swap (c, u + 1 + 2) (a, s) := by
    have h1 := hcomm a b hab (s + 1) t
    have h2 := hcomm b c hbc (t + 1) u
    have h3 := hcomm c a hca (u + 1) s
    rw [mul_assoc _ (Equiv.swap (c, u + 1) _), ← h3, mul_assoc _ (Equiv.swap (b, t + 1) _), ← h2,
      ← h1]
    have e1 : ∀ s : Fin 4, s + 1 + 2 = s + 3 := by decide
    have e2 : ∀ s : Fin 4, s + 1 + 3 = s := by decide
    have e3 : ∀ s : Fin 4, s + 1 + 1 = s + 2 := by decide
    rw [e1 t, e1 u]
    show Equiv.swap (a, s + 1 + 2) (b, t) * Equiv.swap (a, s + 1) (b, t + 2) *
      (Equiv.swap (b, t + 3) (c, u) * Equiv.swap (b, t + 1) (c, u + 2)) *
      (Equiv.swap (c, u + 3) (a, s + 1 + 3) * Equiv.swap (c, u + 1) (a, s + 1 + 1)) = _
    rw [e2, e3]
  refine (congrArg (fun τ : Equiv.Perm (Fin P.numCrossings × Fin 4) => P.slotMap (τ x))
    key).trans ?_
  simp only [Equiv.Perm.mul_apply, hsw, trianglePerm, hrot, hopp]
  rfl

/-- The code `Q` is `P` with a strand moved across a triangle exactly when, read with the over
strands on the odd slots and up to renumbering, it arises from `P` by a third Reidemeister move. -/
theorem flipsTriangle_iff_isReidemeisterThree : P.FlipsTriangle Q ↔
    ∃ E, Q.toUnoriented.IsIso E ∧ P.toUnoriented.IsReidemeisterThree E := by
  have hT : ∀ (a b c : P.Crossing) (s t u : Fin 4),
      P.toUnoriented.IsTriangle a b c (s + 1) t u ↔
        (a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ P.edge (P.rot (P.slotMap (a, s))) = P.slotMap (b, t) ∧
          P.edge (P.rot (P.slotMap (b, t))) = P.slotMap (c, u) ∧
          P.edge (P.rot (P.slotMap (c, u))) = P.slotMap (a, s) ∧
          P.isOver (P.slotMap (a, s)) = false ∧ P.isOver (P.slotMap (b, t)) = true) := by
    intro a b c s t u
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr ne_comm (and_congr ?_
      (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))
    · rw [← slotMap_add_one]
      exact edge_toUnoriented_eq_iff (a, s + 1) (b, t)
    · rw [← slotMap_add_one]
      exact edge_toUnoriented_eq_iff (b, t + 1) (c, u)
    · rw [← slotMap_add_one, show s + 1 + 3 = s by revert s; decide]
      exact edge_toUnoriented_eq_iff (c, u + 1) (a, s)
    · have key : ∀ s : Fin 4, ((s + 1 : Fin 4) : ℕ) % 2 = 1 ↔
          decide (s = 1 ∨ s = 3) = false := by decide
      exact (key s).trans (iff_of_eq (congrArg (· = false) (P.isOver_slotMap (a, s)).symm))
    · have key : ∀ s : Fin 4, (s : ℕ) % 2 = 1 ↔ decide (s = 1 ∨ s = 3) = true := by decide
      exact (key t).trans (iff_of_eq (congrArg (· = true) (P.isOver_slotMap (b, t)).symm))
  have hF : ∀ (a b c : P.Crossing) (s t u : Fin 4),
      P.toUnoriented.IsTriangle a b c (s + 1) t u → ∀ x : Fin P.numCrossings × Fin 4,
        (P.flipTriangle (P.slotMap (a, s)) (P.slotMap (b, t)) (P.slotMap (c, u))).toUnoriented.edge
            (P.toUnoriented.triangleSlide a b c (s + 1) t u x) =
          P.toUnoriented.triangleSlide a b c (s + 1) t u (P.toUnoriented.edge x) := by
    intro a b c s t u h x
    obtain ⟨hab, hbc, hac, h₁, h₂, h₃, -, -⟩ := (hT a b c s t u).1 h
    set F := P.flipTriangle (P.slotMap (a, s)) (P.slotMap (b, t)) (P.slotMap (c, u))
    have hm := slotMap_triangleSlide hab hbc (Ne.symm hac) s t u
    apply P.slotMap.injective
    refine (F.slotMap_edge_toUnoriented _).trans ?_
    refine (flipTriangle_edge hab hbc hac h₁ h₂ h₃ _).trans (Eq.trans ?_ (hm _).symm)
    refine congrArg _ (Eq.trans (congrArg P.edge ?_) (P.slotMap_edge_toUnoriented x).symm)
    exact (Equiv.symm_apply_eq _).2 (hm x)
  rw [flipsTriangle_iff_exists_over]
  constructor
  · rintro ⟨x, y, z, hab, hbc, hac, h₁, h₂, h₃, ha, hb, h⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := P.slotMap.surjective x
    obtain ⟨⟨b, t⟩, rfl⟩ := P.slotMap.surjective y
    obtain ⟨⟨c, u⟩, rfl⟩ := P.slotMap.surjective z
    have ht := (hT a b c s t u).2 ⟨hab, hbc, hac, h₁, h₂, h₃, ha, hb⟩
    have hid : ∀ x : Fin P.numCrossings × Fin 4,
        Prod.map (Equiv.refl (Fin P.numCrossings)) id x = x := fun _ => rfl
    refine ⟨(P.flipTriangle (P.slotMap (a, s)) (P.slotMap (b, t)) (P.slotMap (c, u))).toUnoriented,
      h.symm.isIso_toUnoriented, rfl, a, b, c, (show Fin 4 from s) + 1, t, u,
      Equiv.refl (Fin P.numCrossings), ht, fun x => ?_⟩
    refine (hid _).trans ((hF a b c s t u ht x).symm.trans ?_)
    exact congrArg _ (hid _).symm
  · rintro ⟨E, hE, hl, a, b, c, s, t, u, e, ht, he⟩
    obtain ⟨s, rfl⟩ : ∃ s' : Fin 4, s = s' + 1 := ⟨s - 1, (sub_add_cancel s 1).symm⟩
    obtain ⟨hab, hbc, hac, h₁, h₂, h₃, ha, hb⟩ := (hT a b c s t u).1 ht
    refine ⟨_, _, _, hab, hbc, hac, h₁, h₂, h₃, ha, hb, isIso_toUnoriented_iff.1
      (Canon.UnorientedDiagram.IsIso.trans ⟨hl.symm, e, fun _ => false, fun y => ?_⟩ hE.symm)⟩
    obtain ⟨x, rfl⟩ := (P.toUnoriented.triangleSlide a b c (s + 1) t u).surjective y
    have hφ : ∀ x : Fin P.numCrossings × Fin 4,
        (e x.1, x.2 + if false = true then 2 else 0) = Prod.map e id x :=
      fun x => by simp [Prod.map]
    refine (hφ _).trans ((congrArg (Prod.map e id) (hF a b c s t u ht x)).trans ((he x).trans ?_))
    exact congrArg E.edge (hφ _).symm

/-- Turning the slots of a code is a change of the dart from which they are counted. -/
theorem rotate_toUnoriented (P : PD) (k : Fin P.numCrossings → Fin 4) :
    P.toUnoriented.rotate k = P.slotCode fun c => P.slotShift c + (ZMod.finEquiv 4) (k c) := by
  have h : (P.toUnoriented.rotateSlots k).trans P.slotMap =
      P.slotAt fun c => P.slotShift c + (ZMod.finEquiv 4) (k c) := by
    refine Equiv.ext fun x => Prod.ext rfl ?_
    have key : ∀ a s k : ZMod 4,
        s + k + a = a + (ZMod.finEquiv 4) k + (ZMod.finEquiv 4) s := by decide
    exact key _ _ _
  simp only [slotCode, ← h]
  rfl

/-- Changing a crossing of a code switches the crossing of the code with the over strands on the odd
slots. -/
theorem isIso_crossingChange (P : PD) (c : P.Crossing) :
    (P.crossingChange c).toUnoriented.IsIso (P.toUnoriented.switchCrossing c) := by
  let k : Fin P.numCrossings → Fin 4 := fun d => if d = c then 1 else 0
  have hρ : ∀ d : P.Crossing, (if d = c then
      !P.isOver (d, 1 + (P.slotShift d + (ZMod.finEquiv 4) (k d))) else
      P.isOver (d, 1 + (P.slotShift d + (ZMod.finEquiv 4) (k d)))) = true := by
    intro d
    have h1 : P.isOver (d, 1 + P.slotShift d) = true := isOver_one_add_slotShift d
    by_cases hd : d = c
    · simp only [k, if_pos hd, map_one, ← add_assoc, P.isOver_rot, h1, Bool.not_true,
        Bool.not_false]
    · simp only [k, if_neg hd, map_zero, add_zero, h1]
  refine ((P.crossingChange c).isIso_slotCode hρ).trans ?_
  exact (rotate_toUnoriented P k) ▸ Canon.UnorientedDiagram.isIso_refl _

/-- The arcs of a smoothing at one crossing, on slots and on darts. -/
theorem slotMap_arcPartner (b : Bool) (x : Fin P.numCrossings × Fin 4) :
    P.slotMap (P.toUnoriented.arcPartner b x) = P.smooth (fun _ => b) (P.slotMap x) := by
  have key : ∀ (b : Bool) (s : Fin 4) (a : ZMod 4),
      (ZMod.finEquiv 4) (if b = true then (![3, 2, 1, 0] : Fin 4 → Fin 4) s
        else (![1, 0, 3, 2] : Fin 4 → Fin 4) s) + a =
        if decide (s = 1 ∨ s = 3) = b then (ZMod.finEquiv 4) s + a + 1
          else (ZMod.finEquiv 4) s + a - 1 := by decide
  have hm : x.1 ∈ (if b then Finset.univ else ∅ : Finset (Fin P.numCrossings)) ↔ b = true := by
    cases b <;> simp
  have h1 : P.slotMap (P.toUnoriented.arcPartner b x) = (x.1,
      (ZMod.finEquiv 4) (if b = true then (![3, 2, 1, 0] : Fin 4 → Fin 4) x.2
        else (![1, 0, 3, 2] : Fin 4 → Fin 4) x.2) + P.slotShift x.1) :=
    Prod.ext rfl (congrArg (fun s : ZMod 4 => s + P.slotShift x.1) (if_congr hm rfl rfl))
  refine h1.trans ((congrArg (Prod.mk x.1) (key b x.2 _)).trans ?_)
  unfold smooth
  rw [P.isOver_slotMap x]
  exact apply_ite (Prod.mk x.1) _ _ _

/-- The edges after one crossing is smoothed, on slots and on darts. -/
theorem slotMap_bypass (c : P.Crossing) (b : Bool) {x : Fin P.numCrossings × Fin 4} (hx : x.1 ≠ c) :
    P.slotMap (P.toUnoriented.bypass c b x) = P.resolveEdge c b (P.slotMap x) := by
  set s : P.State := fun _ => b
  have step : ∀ y : Fin P.numCrossings × Fin 4, P.edge (P.smooth s (P.slotMap y)) =
      P.slotMap (P.toUnoriented.edge (P.toUnoriented.arcPartner b y)) := fun y =>
    (congrArg P.edge (slotMap_arcPartner b y)).symm.trans (P.slotMap_edge_toUnoriented _).symm
  have e₁ : P.edge (P.slotMap x) = P.slotMap (P.toUnoriented.edge x) :=
    (P.slotMap_edge_toUnoriented x).symm
  have e₂ := (congrArg (fun d => P.edge (P.smooth s d)) e₁).trans (step _)
  have e₃ := (congrArg (fun d => P.edge (P.smooth s d)) e₂).trans (step _)
  refine Eq.trans ?_ (if_neg (show ¬(P.slotMap x).1 = c from hx)).symm
  have f₁ := congrArg Prod.fst e₁
  have f₂ := congrArg Prod.fst e₂
  by_cases h₁ : (P.toUnoriented.edge x).1 = c
  · refine Eq.trans ?_ (if_neg (not_not.2 (f₁.trans h₁))).symm
    refine (congrArg P.slotMap (if_neg (not_not.2 h₁))).trans ?_
    by_cases h₂ : (P.toUnoriented.edge (P.toUnoriented.arcPartner b (P.toUnoriented.edge x))).1 = c
    · exact (congrArg P.slotMap (if_neg (not_not.2 h₂))).trans
        (e₃.symm.trans (if_neg (not_not.2 (f₂.trans h₂))).symm)
    · exact (congrArg P.slotMap (if_pos h₂)).trans
        (e₂.symm.trans (if_pos (fun h => h₂ (f₂.symm.trans h))).symm)
  · exact (congrArg P.slotMap (if_pos h₁)).trans
      (e₁.symm.trans (if_pos (fun h => h₁ (f₁.symm.trans h))).symm)

/-- The slot of a code from which a slot of its smoothing comes. -/
theorem coe_slotsAway_symm (D : UnorientedDiagram) (c : Fin D.numCrossings)
    (y : Fin (D.numCrossings - 1) × Fin 4) :
    ((D.slotsAway c).symm y : Fin D.numCrossings × Fin 4) = (skip c y.1, y.2) :=
  Prod.ext (Fin.ext (skip_val c y.1).symm) rfl

/-- The edges of a smoothing come from the edges that bypass the crossing. -/
theorem skip_edge_smooth (D : UnorientedDiagram) (c : Fin D.numCrossings) (b : Bool)
    (y : Fin (D.numCrossings - 1) × Fin 4) :
    (skip c ((D.smooth c b).edge y).1, ((D.smooth c b).edge y).2) =
      D.bypass c b (skip c y.1, y.2) :=
  (coe_slotsAway_symm D c _).symm.trans
    ((congrArg Subtype.val ((D.slotsAway c).symm_apply_apply _)).trans
      (congrArg (D.bypass c b) (coe_slotsAway_symm D c y)))

/-- The number of circles of the state of a planar code that smooths every crossing in the same
way. -/
theorem numCircles_ofUnoriented_const (D : UnorientedDiagram) (h : D.IsPlanar) (b : Bool) :
    (ofUnoriented D h).numCircles (fun _ => b) =
      D.stateCircles (if b then Finset.univ else ∅) :=
  (numCircles_ofUnoriented D h _).trans (congrArg _ (by cases b <;> simp [trueSet]))

/-- The number of circles of the state that smooths every crossing in the same way. -/
theorem stateCircles_toUnoriented (P : PD) (b : Bool) :
    P.toUnoriented.stateCircles (if b then Finset.univ else ∅) = P.numCircles fun _ => b := by
  obtain ⟨e, r, h⟩ := (iso_iff _ _).1 P.iso_ofUnoriented_toUnoriented
  exact (numCircles_ofUnoriented_const _ P.isPlanar_toUnoriented b).symm.trans
    (h.numCircles_eq fun _ => b)

/-- Smoothing one crossing does not change the circles of the state that smooths every crossing in
the same way. -/
theorem stateCircles_smooth_const (D : UnorientedDiagram) (c : Fin D.numCrossings) (b : Bool) :
    (D.smooth c b).stateCircles (if b then Finset.univ else ∅) =
      D.stateCircles (if b then Finset.univ else ∅) := by
  have h : D.extendState c b (if b then Finset.univ else ∅) = if b then Finset.univ else ∅ := by
    ext d
    by_cases hd : d = c
    · subst hd
      rw [D.mem_extendState_self]
      cases b <;> simp
    · rw [D.mem_extendState _ _ _ hd]
      cases b <;> simp
  exact (D.stateCircles_smooth c b _).trans (congrArg _ h)

/-- Smoothing a crossing of a code with labelled darts smooths it in the code with the over strands
on the odd slots. -/
theorem isIso_resolve (P : PD) (c : P.Crossing) (b : Bool) :
    (P.resolve c b).toUnoriented.IsIso (P.toUnoriented.smooth c b) := by
  have hV := P.isPlanar_toUnoriented.smooth c b
  set R := P.resolve c b
  set W := ofUnoriented (P.toUnoriented.smooth c b) hV
  have hedge : ∀ (x : W.Crossing) (i : ZMod 4), R.edge (x, i + P.slotShift (skip c x)) =
      ((W.edge (x, i)).1, (W.edge (x, i)).2 + P.slotShift (skip c (W.edge (x, i)).1)) := by
    intro x i
    apply resolveDart_injective (D := P) (c := c) (b := b)
    refine (P.resolveDart_edge c b _).trans ?_
    refine (slotMap_bypass c b (x := (skip c x, i)) (skip_ne c x)).symm.trans ?_
    exact congrArg P.slotMap (skip_edge_smooth P.toUnoriented c b (x, i)).symm
  have hover : ∀ (x : W.Crossing) (i : ZMod 4), R.isOver (x, i + P.slotShift (skip c x)) =
      W.isOver (x, i) := fun x i =>
    (P.isOver_slotMap (skip c x, i)).trans (by simp [W, ofUnoriented, overOfOdd])
  have hiso : IsIsoVia { W with loops := R.loops } R (Equiv.refl _)
    (fun x => P.slotShift (skip c x)) := ⟨rfl, hedge, hover⟩
  have hloops : W.loops = R.loops := by
    have h1 := numCircles_ofUnoriented_const (P.toUnoriented.smooth c b) hV b
    have h2 := stateCircles_smooth_const P.toUnoriented c b
    have h3 := stateCircles_toUnoriented P b
    have h4 : R.numCircles (fun _ => b) = P.numCircles fun _ => b :=
      P.numCircles_resolve c fun _ => b
    have h5 := hiso.numCircles_eq fun _ => b
    have h6 := h1.trans (h2.trans (h3.trans h4.symm))
    exact Nat.add_left_cancel (h6.trans h5.symm)
  have : W.Iso R := ⟨hloops, Equiv.refl _, fun x => P.slotShift (skip c x), hedge, hover⟩
  have h := this.symm.isIso_toUnoriented
  rwa [toUnoriented_ofUnoriented] at h

end Published.Links.Diagram
