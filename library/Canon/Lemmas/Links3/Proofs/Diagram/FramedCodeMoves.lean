import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.Khovanov.EraseFace
import Canon.Lemmas.Links3.Proofs.Diagram.OrientedMoveCodes
import Canon.Lemmas.Links3.Proofs.Diagram.UnorientedEquivalence

/-!
# Framed Reidemeister moves of codes with and without directions

`Canon.LinkDiagram` is a code of an oriented link diagram, and two such codes are framed equivalent
when the framed first move and the second and third moves, all keeping the directions, lead from one
to the other.  The official relation `Diagram.PD.FramedReidemeisterEquivalent` is between codes
without directions.  Every move of codes without directions lifts to oriented codes, since
directions extend to new crossings; so the two relations are the same, up to the directions of the
second code.

## Main results

* `isFOmega1_iff`: the framed first moves agree.
* `exists_framedReidemeisterEquiv_iff`: the codes of `D` and `D'` without directions are framed
  equivalent exactly when `D` is framed equivalent to `D'` with some directions.
-/

namespace Published3.Links.FramedCodeMoves

open Canon (LinkDiagram)
open Diagram Diagram.PD

section Lift

variable {P Q : PD}

/-- **Directions extend to the erased crossings.**  If a code `Q` arises from `P` by erasing
crossings, then every orientation of `Q` is the restriction of one of `P`. -/
theorem exists_orientation_of_erasesVia {cs : List P.Crossing} {f : Q.Crossing → P.Crossing}
    {r : Q.Crossing → ZMod 4} (hv : P.ErasesVia cs Q f r) (o : Q.Orientation) :
    ∃ o' : P.Orientation, ∀ x i, o'.out (f x, i + r x) = o.out (x, i) := by
  classical
  obtain ⟨o₀⟩ := P.nonempty_orientation
  obtain ⟨o₁, h₁⟩ := hv.exists_orientation o₀
  let g : Q.Dart → P.Dart := fun d => (f d.1, d.2 + r d.1)
  let δ : P.Dart → Prop := fun u => ∃ d, Linked P.edge P.opp (g d) u ∧ o.out d ≠ o₁.out d
  have hδ : ∀ {u v}, Linked P.edge P.opp u v → (δ u ↔ δ v) := fun h =>
    ⟨fun ⟨d, hd, hne⟩ => ⟨d, hd.trans h, hne⟩, fun ⟨d, hd, hne⟩ => ⟨d, hd.trans h.symm, hne⟩⟩
  have hg : Function.Injective g := fun d d' h => by
    have h1 := hv.2.1 (congrArg Prod.fst h)
    refine Prod.ext h1 (add_right_cancel (b := r d.1) ((congrArg Prod.snd h).trans ?_))
    show d'.2 + r d'.1 = d'.2 + r d.1
    rw [h1]
  have hmem : ∀ d, (g d).1 ∉ cs := fun d h => (hv.2.2.1 _).1 h d.1 rfl
  have hsurj : ∀ u : P.Dart, u.1 ∉ cs → ∃ d, g d = u := fun u hu => by
    have h : ∃ x, f x = u.1 := by
      by_contra h
      exact hu ((hv.2.2.1 _).2 fun x hx => h ⟨x, hx⟩)
    obtain ⟨x, hx⟩ := h
    exact ⟨(x, u.2 - r x), Prod.ext hx (sub_add_cancel _ _)⟩
  have key : ∀ d d', Linked P.edge P.opp (g d) (g d') →
      (o.out d = o₁.out d ↔ o.out d' = o₁.out d') := by
    intro d d' h
    have h' := (P.linked_straightened_iff cs P.opp P.opp_opp (fun _ _ _ => rfl) (hmem d)
      (hmem d')).2 h
    refine (Linked.rec_on (r := fun u v => (u.1 ∈ cs ↔ v.1 ∈ cs) ∧ ∀ d d', g d = u →
      g d' = v → (o.out d = o₁.out d ↔ o.out d' = o₁.out d')) ⟨?_, ?_, ?_⟩ ?_ ?_ h').2 d d' rfl rfl
    · exact fun u => ⟨Iff.rfl, fun d d' h h' => by rw [hg (h.trans h'.symm)]⟩
    · exact fun ⟨h1, h2⟩ => ⟨h1.symm, fun d d' h h' => (h2 d' d h' h).symm⟩
    · rintro u v w ⟨h1, h2⟩ ⟨h3, h4⟩
      refine ⟨h1.trans h3, fun d d' h h' => ?_⟩
      obtain ⟨d₁, rfl⟩ := hsurj v fun hv => hmem d (h ▸ h1.2 hv)
      exact (h2 d d₁ h rfl).trans (h4 d₁ d' rfl h')
    · intro u
      refine ⟨⟨fun hu => ?_, fun hu => ?_⟩, ?_⟩
      · rw [← Prod.mk.eta (p := u), P.straightened_of_mem hu]
        exact hu
      · by_contra hne
        exact P.straightened_fst_not_mem hne hu
      · rintro d d' rfl h
        obtain rfl : d' = Q.edge d := hg (h.trans (hv.2.2.2.1 d.1 d.2))
        rw [o.out_edge, o₁.out_edge]
        exact ⟨congrArg _, Bool.not_inj⟩
    · refine fun u => ⟨Iff.rfl, ?_⟩
      rintro d d' rfl h
      obtain rfl : d' = Q.opp d := hg (h.trans (Prod.ext rfl (add_right_comm _ _ _)))
      rw [o.out_opp, o₁.out_opp]
      exact ⟨congrArg _, Bool.not_inj⟩
  refine ⟨⟨fun u => xor (o₀.out u) (decide (δ u)), fun u => ?_, fun u => ?_, fun _ => true⟩,
    fun x i => ?_⟩
  · show xor (o₀.out (P.edge u)) (decide (δ (P.edge u))) = !xor (o₀.out u) (decide (δ u))
    rw [o₀.out_edge, decide_eq_decide.2 (hδ (linked_left P.edge P.opp u)).symm, Bool.not_xor]
  · show xor (o₀.out (P.opp u)) (decide (δ (P.opp u))) = !xor (o₀.out u) (decide (δ u))
    rw [o₀.out_opp, decide_eq_decide.2 (hδ (linked_right P.edge P.opp u)).symm, Bool.not_xor]
  · show xor (o₀.out (g (x, i))) (decide (δ (g (x, i)))) = o.out (x, i)
    have h2 : o₀.out (g (x, i)) = o₁.out (x, i) := h₁ x i
    by_cases h : o.out (x, i) = o₁.out (x, i)
    · rw [decide_eq_false fun ⟨d, hd, hne⟩ => hne ((key _ _ hd).2 h), Bool.xor_false, h2, h]
    · rw [decide_eq_true ⟨_, .refl _ _ _, h⟩, Bool.xor_true, h2, ← Bool.eq_not_of_ne h]

/-- When a move takes crossings out of `Q` and keeps the directions, every orientation of one of the
two codes goes with one of the other. -/
theorem exists_and_exists_of_erasesVia {R : LinkDiagram → LinkDiagram → Prop} {cs : List Q.Crossing}
    {f : P.Crossing → Q.Crossing} {r : P.Crossing → ZMod 4} (hf : Q.ErasesVia cs P f r)
    (h : ∀ (o : P.Orientation) (p : Q.Orientation), (∀ x i, p.out (f x, i + r x) = o.out (x, i)) →
      R (Q.toLinkDiagram p) (P.toLinkDiagram o)) :
    (∀ o : P.Orientation, ∃ p : Q.Orientation, R (Q.toLinkDiagram p) (P.toLinkDiagram o)) ∧
      ∀ p : Q.Orientation, ∃ o : P.Orientation, R (Q.toLinkDiagram p) (P.toLinkDiagram o) :=
  ⟨fun o => (exists_orientation_of_erasesVia hf o).imp fun p => h o p,
    fun p => (hf.exists_orientation p).imp fun o => h o p⟩

/-- **The framed first move lifts to oriented codes**, in both directions. -/
theorem exists_and_exists_of_addsTwoCurls (h : P.AddsTwoCurls Q) :
    (∀ o : P.Orientation, ∃ p : Q.Orientation,
      (Q.toLinkDiagram p).IsFramedReidemeisterOne (P.toLinkDiagram o)) ∧
    ∀ p : Q.Orientation, ∃ o : P.Orientation,
      (Q.toLinkDiagram p).IsFramedReidemeisterOne (P.toLinkDiagram o) := by
  obtain ⟨a, b, hab, h₁, h₂, h₃, hover, f, r, hf⟩ := h
  refine exists_and_exists_of_erasesVia hf fun o p ho => ?_
  obtain ⟨⟨c, s⟩, rfl⟩ := (Q.slotAt (Q.underInPos p)).surjective a
  obtain ⟨⟨d, t⟩, rfl⟩ := (Q.slotAt (Q.underInPos p)).surjective b
  obtain ⟨k₁, k₂, k₃, k₄⟩ := (UnorientedMoves.isKink_and_isKink_slotCode_iff
    OrientedMoveCodes.isOver_one_add_underInPos c d s t).2 ⟨h₁, h₂, h₃, hover⟩
  have hS : ([c, d] : List Q.Crossing).toFinset = {c, d} := by simp
  exact ⟨c, d, s, t, f, hab, k₁, k₂, k₃, k₄, hS ▸ OrientedMoves.isErasure_of_erasesVia
    (cs := [c, d]) (by simpa using hab) hf ho, OrientedMoves.isPositiveAt_relabel hf.2.2.2.2 ho⟩

/-- **The second move lifts to oriented codes**, in both directions. -/
theorem exists_and_exists_of_addsBigon (h : P.AddsBigon Q) :
    (∀ o : P.Orientation, ∃ p : Q.Orientation,
      (Q.toLinkDiagram p).IsReidemeisterTwo (P.toLinkDiagram o)) ∧
    ∀ p : Q.Orientation, ∃ o : P.Orientation,
      (Q.toLinkDiagram p).IsReidemeisterTwo (P.toLinkDiagram o) := by
  obtain ⟨a, b, hab, h₁, h₂, hover, f, r, hf⟩ := h
  refine exists_and_exists_of_erasesVia hf fun o p ho => ?_
  obtain ⟨⟨c, s⟩, rfl⟩ := (Q.slotAt (Q.underInPos p)).surjective a
  obtain ⟨⟨d, t⟩, rfl⟩ := (Q.slotAt (Q.underInPos p)).surjective b
  have hS : ([c, d] : List Q.Crossing).toFinset = {c, d} := by simp
  exact ⟨c, d, s + 1, t, f, (UnorientedMoves.isBigon_slotCode_iff
    OrientedMoveCodes.isOver_one_add_underInPos c d s t).2 ⟨hab, h₁, h₂, hover⟩,
    hS ▸ OrientedMoves.isErasure_of_erasesVia (cs := [c, d]) (by simpa using hab) hf ho,
    OrientedMoves.isPositiveAt_relabel hf.2.2.2.2 ho⟩

/-- **The third move lifts to oriented codes.** -/
theorem exists_isReidemeisterThree (h : P.IsOmega3 Q) (o : P.Orientation) :
    ∃ p : Q.Orientation, (P.toLinkDiagram o).IsReidemeisterThree (Q.toLinkDiagram p) := by
  obtain ⟨o', p', h⟩ := OrientedMoveCodes.isOmega3_iff.1 h
  exact OrientedMoveCodes.exists_isReidemeisterThree_of_flipsTriangle
    (UnorientedMoves.flipsTriangle_of_isReidemeisterThree
      OrientedMoveCodes.isOver_one_add_underInPos OrientedMoveCodes.isOver_one_add_underInPos
      h.toUnoriented) o

/-- **The framed first move agrees**: two official codes differ by it exactly when the oriented
codes do, for some directions. -/
theorem isFOmega1_iff : P.IsFOmega1 Q ↔ ∃ (o : P.Orientation) (p : Q.Orientation),
    (P.toLinkDiagram o).IsFramedReidemeisterOne (Q.toLinkDiagram p) ∨
      (Q.toLinkDiagram p).IsFramedReidemeisterOne (P.toLinkDiagram o) := by
  have key {P Q : PD} {o : P.Orientation} {p : Q.Orientation}
      (h : (Q.toLinkDiagram p).IsFramedReidemeisterOne (P.toLinkDiagram o)) : P.AddsTwoCurls Q :=
    UnorientedMoves.addsTwoCurls_of_isFramedReidemeisterOne
      OrientedMoveCodes.isOver_one_add_underInPos OrientedMoveCodes.isOver_one_add_underInPos
      h.toUnoriented
  refine ⟨?_, fun ⟨_, _, h⟩ => h.symm.imp key key⟩
  obtain ⟨o⟩ := P.nonempty_orientation
  rintro (h | h)
  · exact ⟨o, ((exists_and_exists_of_addsTwoCurls h).1 o).imp fun _ => .inr⟩
  · exact ⟨o, ((exists_and_exists_of_addsTwoCurls h).2 o).imp fun _ => .inl⟩

/-- **The framed moves lift to oriented codes**: when a relabelling or a framed move leads from one
code to another, every orientation of the first code has a framed equivalent one of the second. -/
theorem exists_framedReidemeisterEquiv (o : P.Orientation)
    (h : P.Iso Q ∨ P.IsFOmega1 Q ∨ P.IsOmega2 Q ∨ P.IsOmega3 Q) :
    ∃ p : Q.Orientation, (P.toLinkDiagram o).FramedReidemeisterEquiv (Q.toLinkDiagram p) := by
  have step {p : Q.Orientation} (h : _ ∨ _) :
      (P.toLinkDiagram o).FramedReidemeisterEquiv (Q.toLinkDiagram p) :=
    .rel _ _ (.inr ⟨_, _, LinkDiagram.isIso_refl _, LinkDiagram.isIso_refl _,
      P.toLinkDiagram_isPlanar o, Q.toLinkDiagram_isPlanar p, h⟩)
  rcases h with h | (h | h) | ⟨h | h, -⟩ | h
  · obtain ⟨e, r, hv⟩ := (iso_iff _ _).1 h
    exact ⟨hv.mapOrientation o, .rel _ _ (.inl (hv.isIso_toLinkDiagram (hv.mapOrientation_out o)))⟩
  · exact ((exists_and_exists_of_addsTwoCurls h).1 o).imp fun _ h => step (.inr (.inl h))
  · exact ((exists_and_exists_of_addsTwoCurls h).2 o).imp fun _ h => step (.inl (.inl h))
  · exact ((exists_and_exists_of_addsBigon h).1 o).imp fun _ h => step (.inr (.inr (.inl h)))
  · exact ((exists_and_exists_of_addsBigon h).2 o).imp fun _ h => step (.inl (.inr (.inl h)))
  · exact (exists_isReidemeisterThree h o).imp fun _ h => step (.inl (.inr (.inr h)))

end Lift

section Codes

variable {D D' : LinkDiagram}

/-- When the slots of an official code are counted from the lower strands, it becomes a renumbering
of the planar code that it is read from. -/
theorem isIso_slotCode_ofUnoriented {U : Canon.UnorientedDiagram} {hU : U.IsPlanar}
    {ρ : (ofUnoriented U hU).Crossing → ZMod 4}
    (hρ : ∀ c, (ofUnoriented U hU).isOver (c, 1 + ρ c) = true) :
    ((ofUnoriented U hU).slotCode ρ).IsIso U := by
  have h := isIso_slotCode (ofUnoriented U hU) (ρ := fun _ => 0) Erasure.isOver_ofUnoriented
  rw [slotCode_zero_ofUnoriented] at h
  exact (isIso_slotCode _ hρ).symm.trans h

/-- Forgetting the directions keeps framed equivalence. -/
theorem framedReidemeisterEquiv_toUnorientedDiagram (h : D.FramedReidemeisterEquiv D') :
    D.toUnorientedDiagram.FramedReidemeisterEquiv D'.toUnorientedDiagram := by
  induction h with
  | rel D D' h =>
    refine .rel _ _ (h.imp (·.toUnoriented) fun ⟨D₁, D₂, h₁, h₂, hp₁, hp₂, h⟩ =>
      ⟨_, _, h₁.toUnoriented, h₂.toUnoriented, hp₁, hp₂, h.imp ?_ ?_⟩) <;>
      exact Or.imp (·.toUnoriented) (Or.imp (·.toUnoriented) (·.toUnoriented))
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- **Framed Reidemeister equivalence agrees, up to directions**: the codes of two planar oriented
diagrams `D` and `D'`, read without directions, are framed equivalent exactly when `D` is framed
equivalent to `D'` with some directions. -/
theorem exists_framedReidemeisterEquiv_iff (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    (∃ E : LinkDiagram, D.FramedReidemeisterEquiv E ∧
      E.toUnorientedDiagram.IsIso D'.toUnorientedDiagram) ↔
      (ofUnoriented D.toUnorientedDiagram hD).FramedReidemeisterEquivalent
        (ofUnoriented D'.toUnorientedDiagram hD') := by
  constructor
  · rintro ⟨E, h, hE⟩
    exact (UnorientedMoves.framedReidemeisterEquivalent_ofUnoriented_iff hD hD').2
      (.trans _ _ _ (framedReidemeisterEquiv_toUnorientedDiagram h) (.rel _ _ (.inl hE)))
  · intro h
    have key {Q : PD} (h : (ofUnoriented D.toUnorientedDiagram hD).FramedReidemeisterEquivalent Q) :
        ∃ p : Q.Orientation, D.FramedReidemeisterEquiv (Q.toLinkDiagram p) := by
      induction h with
      | refl => exact ⟨_, .symm _ _ (.rel _ _ (.inl (D.isIso_toLinkDiagram_ofUnoriented hD)))⟩
      | tail _ h ih =>
        obtain ⟨o, ho⟩ := ih
        exact (exists_framedReidemeisterEquiv o h).imp fun _ h => .trans _ _ _ ho h
    obtain ⟨p, hp⟩ := key h
    exact ⟨_, hp, isIso_slotCode_ofUnoriented OrientedMoveCodes.isOver_one_add_underInPos⟩

end Codes

end Published3.Links.FramedCodeMoves
