import Canon.Bridge.Proofs.Diagram.CodeInvariants
import Canon.Bridge.Proofs.Diagram.SlotCode
import Canon.Lemmas.Diagram.MoveComponents
import Canon.Lemmas.Diagram.TriangleOriented
import Canon.Other.Proofs.Knot.Diagram.Reidemeister
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso

/-!
# Oriented Reidemeister moves of the two codes of link diagrams

An official code `Diagram.PD` with an orientation is written as a code `Canon.LinkDiagram` by
`Diagram.PD.toLinkDiagram`. Relabellings and oriented Reidemeister moves of official codes become
isomorphisms and Reidemeister moves of the other codes.

## Main results

* `Published3.Links.OrientedMoves.isReidemeisterOne_of_addsOrientedCurl`,
  `isReidemeisterTwo_of_addsOrientedBigon`, `isReidemeisterThree_of_flipsOrientedTriangle`: the
  three moves.
* `Published3.Links.OrientedMoves.reidemeisterEquiv_of_step`: one relabelling or move of official
  codes is a Reidemeister equivalence of the other codes.
-/

namespace Published3.Links.OrientedMoves

open Diagram Diagram.PD

variable {P Q : PD} {o : P.Orientation} {p : Q.Orientation}

/-- The place where the lower strand comes in is the only one that is neither over nor out. -/
theorem eq_underInPos {c : P.Crossing} {i : ZMod 4} (h : P.isOver (c, i) = false)
    (h' : o.out (c, i) = false) : i = P.underInPos o c := by
  obtain ⟨⟨c', t⟩, ht⟩ := (P.slotDart o).surjective (c, i)
  obtain rfl : c' = c := congrArg Prod.fst ht
  rw [← ht, isOver_slotDart] at h
  rw [← ht, out_slotDart] at h'
  have key : ∀ (b : Bool) (t : Fin 4), decide (t = 1 ∨ t = 3) = false →
      (![false, b, true, !b] : Fin 4 → Bool) t = false → t = 0 := by decide
  obtain rfl := key _ t h h'
  exact (congrArg Prod.snd ht).symm.trans (add_zero _)

section Relabel

variable {f : P.Crossing → Q.Crossing} {r : P.Crossing → ZMod 4}
    (hover : ∀ x i, Q.isOver (f x, i + r x) = P.isOver (x, i))
    (hout : ∀ x i, p.out (f x, i + r x) = o.out (x, i))

include hover hout

/-- A relabelling that keeps upper strands and directions keeps the numbering of the ends from
the incoming end of the lower strand. -/
theorem slotDart_relabel (x : Fin P.numCrossings × Fin 4) :
    (f (P.slotDart o x).1, (P.slotDart o x).2 + r (P.slotDart o x).1) =
      Q.slotDart p (f x.1, x.2) := by
  have h₀ := P.isOver_slotDart o (x.1, 0)
  have h₁ := P.out_slotDart o (x.1, 0)
  have h : P.underInPos o x.1 + r x.1 = Q.underInPos p (f x.1) := by
    refine eq_underInPos ((hover _ _).trans ?_) ((hout _ _).trans ?_)
    · simpa [slotDart] using h₀
    · simpa [slotDart] using h₁
  refine Prod.ext rfl ?_
  show P.underInPos o x.1 + (ZMod.finEquiv 4) x.2 + r x.1 = Q.underInPos p (f x.1) + _
  rw [← h, add_right_comm]

/-- A relabelling that keeps upper strands and directions keeps the signs. -/
theorem isPositiveAt_relabel (x : P.Crossing) :
    P.isPositiveAt o x = Q.isPositiveAt p (f x) := by
  have h := hout x (P.slotDart o (x, 1)).2
  rw [show (f x, (P.slotDart o (x, 1)).2 + r x) = Q.slotDart p (f x, 1) from
    slotDart_relabel hover hout (x, 1), out_slotDart] at h
  exact (P.out_slotDart o (x, 1)).symm.trans h.symm

end Relabel

/-- Cutting out two related points from a pairing along a relation leaves a pairing along it. -/
theorem rel_detach {α : Type*} [DecidableEq α] (R : Setoid α) {e : α → α} {a b : α}
    (he : ∀ d, R d (e d)) (hab : R a b) (d : α) : R d (detach e a b d) := by
  have hs : ∀ x, R x (Equiv.swap a (e b) x) := fun x => by
    have h : R a (e b) := R.trans hab (he b)
    rcases eq_or_ne x a with rfl | ha
    · rwa [Equiv.swap_apply_left]
    · rcases eq_or_ne x (e b) with rfl | hb
      · rw [Equiv.swap_apply_right]
        exact R.symm h
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  exact R.trans (R.trans (hs d) (he _)) (hs _)

/-- The arcs pulled straight through some crossings run along arcs and straight through these
crossings. -/
theorem rel_straightened (R : Setoid Q.Dart) (hR : ∀ d, R d (Q.edge d)) :
    ∀ (cs : List Q.Crossing), (∀ d : Q.Dart, d.1 ∈ cs → R d (Q.opp d)) →
      ∀ d, R d (Q.straightened cs d)
  | [], _, d => hR d
  | c :: cs, hcs, d => by
    have ih := rel_straightened R hR cs fun d hd => hcs d (List.mem_cons_of_mem _ hd)
    exact rel_detach R (rel_detach R ih (hcs (c, 0) List.mem_cons_self))
      (hcs (c, 1) List.mem_cons_self) d

/-- An official code has as many components as its translation. -/
theorem numComponents_toLinkDiagram (P : PD) (o : P.Orientation) :
    (P.toLinkDiagram o).numComponents = P.numComponentsB :=
  P.numComponents_slotCode (P.underInPos o)

/-- **The erasures agree**: an official code with some crossings erased, the directions being
kept, is the other code with these crossings erased. -/
theorem isErasure_of_erasesVia {cs : List Q.Crossing} (hcs : cs.Nodup)
    {f : P.Crossing → Q.Crossing} {r : P.Crossing → ZMod 4} (h : Q.ErasesVia cs P f r)
    (hout : ∀ x i, p.out (f x, i + r x) = o.out (x, i)) :
    (Q.toLinkDiagram p).IsErasure cs.toFinset (P.toLinkDiagram o).toUnorientedDiagram f := by
  refine ⟨h.2.1, fun c => ?_, fun (x : Fin P.numCrossings × Fin 4) => ?_,
    (numComponents_toLinkDiagram P o).trans
    ((h.numComponents_eq hcs).trans (numComponents_toLinkDiagram Q p).symm)⟩
  · exact ⟨fun ⟨x, hx⟩ hc => (h.2.2.1 c).1 (List.mem_toFinset.1 hc) x hx,
      fun hc => by_contra fun hr => hc (List.mem_toFinset.2
        ((h.2.2.1 c).2 fun x hx => hr ⟨x, hx⟩))⟩
  · refine (Canon.UnorientedDiagram.mem_closureUnder_passThrough_iff _ _).2 ?_
    let R : Setoid Q.Dart := ((Q.toLinkDiagram p).throughSetoid cs.toFinset).comap
      (Q.slotDart p).symm
    have hR : ∀ d, R d (Q.edge d) := fun d => .rel _ _ (Or.inl
      (congrArg (fun d => (Q.slotDart p).symm (Q.edge d)) ((Q.slotDart p).apply_symm_apply d)))
    have hR' : ∀ d : Q.Dart, d.1 ∈ cs → R d (Q.opp d) := fun d hd => .rel _ _ (Or.inr
      ((if_pos (List.mem_toFinset.2 hd)).trans ((Q.slotDart p).injective
        ((Q.slotDart_opposite p _).trans ((congrArg Q.opp ((Q.slotDart p).apply_symm_apply d)).trans
          ((Q.slotDart p).apply_symm_apply _).symm)))))
    have key := rel_straightened R hR cs hR' (Q.slotDart p (f x.1, x.2))
    have hy := slotDart_relabel h.2.2.2.2 hout ((P.toLinkDiagram o).edge x)
    rw [slotDart_toLinkDiagram_edge] at hy
    rw [← slotDart_relabel h.2.2.2.2 hout, h.2.2.2.1, Prod.mk.eta, hy,
      slotDart_relabel h.2.2.2.2 hout] at key
    have hs := (Q.slotDart p).symm_apply_apply
    exact (congrArg₂ ((Q.toLinkDiagram p).throughSetoid cs.toFinset) (hs _) (hs _)).mp key

section Slots

variable (P o)

/-- The other end of an edge, read in the numbering of the ends. -/
theorem edge_symm_slotDart (d : P.Dart) :
    (P.toLinkDiagram o).edge ((P.slotDart o).symm d) = (P.slotDart o).symm (P.edge d) :=
  congrArg (fun d => (P.slotDart o).symm (P.edge d)) ((P.slotDart o).apply_symm_apply d)

/-- The next end round a crossing, read in the numbering of the ends. -/
theorem symm_slotDart_rot (d : P.Dart) :
    (P.slotDart o).symm (P.rot d) = (d.1, ((P.slotDart o).symm d).2 + 1) :=
  (P.slotDart o).symm_apply_eq.2 ((congrArg P.rot ((P.slotDart o).apply_symm_apply d)).symm.trans
    (P.slotDart_turn o ((P.slotDart o).symm d)).symm)

/-- The end across a crossing, read in the numbering of the ends. -/
theorem symm_slotDart_opp (d : P.Dart) :
    (P.slotDart o).symm (P.opp d) = (d.1, ((P.slotDart o).symm d).2 + 2) :=
  (P.slotDart o).symm_apply_eq.2 ((congrArg P.opp ((P.slotDart o).apply_symm_apply d)).symm.trans
    (P.slotDart_opposite o ((P.slotDart o).symm d)).symm)

/-- The end before the next one round a crossing, read in the numbering of the ends. -/
theorem symm_slotDart_eq (d : P.Dart) :
    (d.1, ((P.slotDart o).symm (P.rot d)).2 + 3) = (P.slotDart o).symm d := by
  rw [symm_slotDart_rot, add_assoc]
  exact Prod.ext rfl (add_zero _)

/-- The ends with odd numbers lie on the upper strand. -/
theorem symm_slotDart_mod_two (d : P.Dart) :
    (((P.slotDart o).symm d).2 : ℕ) % 2 = if P.isOver d then 1 else 0 := by
  have h := P.isOver_slotDart o ((P.slotDart o).symm d)
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  exact (by decide : ∀ s : Fin 4, (s : ℕ) % 2 = if decide (s = 1 ∨ s = 3) then 1 else 0) _

end Slots

variable {X Y : Σ D : PD, D.Orientation}

/-- **The first moves agree**: an official code with a curl added goes over into the other code
with a curl added. -/
theorem isReidemeisterOne_of_addsOrientedCurl {ccw first : Bool}
    (h : AddsOrientedCurl ccw first X Y) :
    (Y.1.toLinkDiagram Y.2).IsReidemeisterOne (X.1.toLinkDiagram X.2) := by
  obtain ⟨d, hd, -, -, f, r, he, hout⟩ := h
  refine ⟨d.1, ((Y.1.slotDart Y.2).symm d).2, f, ?_, ?_, isPositiveAt_relabel he.2.2.2.2 hout⟩
  · exact (edge_symm_slotDart Y.1 Y.2 d).trans (hd ▸ symm_slotDart_rot Y.1 Y.2 d)
  · exact isErasure_of_erasesVia (List.nodup_singleton _) he hout

/-- **The second moves agree**: an official code with a bigon added goes over into the other
code with a bigon added. -/
theorem isReidemeisterTwo_of_addsOrientedBigon {parallel first : Bool}
    (h : AddsOrientedBigon parallel first X Y) :
    (Y.1.toLinkDiagram Y.2).IsReidemeisterTwo (X.1.toLinkDiagram X.2) := by
  obtain ⟨a, b, hab, ha, hb, hoa, hob, -, -, f, r, he, hout⟩ := h
  have hs := symm_slotDart_rot Y.1 Y.2
  have hm := symm_slotDart_mod_two Y.1 Y.2
  have hra : Y.1.isOver (Y.1.rot a) = false :=
    (Y.1.isOver_rot a.1 a.2).trans (congrArg (!·) hoa)
  refine ⟨a.1, b.1, ((Y.1.slotDart Y.2).symm (Y.1.rot a)).2, ((Y.1.slotDart Y.2).symm b).2, f,
    ⟨hab, ?_, ?_, ?_⟩, ?_, isPositiveAt_relabel he.2.2.2.2 hout⟩
  · exact (edge_symm_slotDart Y.1 Y.2 (Y.1.rot a)).trans (congrArg _ ha)
  · refine (congrArg _ (symm_slotDart_eq Y.1 Y.2 a)).trans ((edge_symm_slotDart Y.1 Y.2 a).trans ?_)
    rw [← hb, Y.1.edge_edge]
    exact hs b
  · rw [hm, hm, hra, hob]
  · exact List.toFinset_cons (a := a.1) (l := [b.1]) ▸
      isErasure_of_erasesVia (by simpa using hab) he hout

/-- The exchange of ends at a triangle, one strand after the other. -/
theorem triangleSlide_apply (D : Canon.UnorientedDiagram) (a b c : Fin D.numCrossings)
    (s t u : Fin 4) (x : Fin D.numCrossings × Fin 4) : D.triangleSlide a b c s t u x =
      Equiv.swap (a, s + 2) (b, t) (Equiv.swap (a, s) (b, t + 2)
        (Equiv.swap (b, t + 3) (c, u) (Equiv.swap (b, t + 1) (c, u + 2)
          (Equiv.swap (c, u + 3) (a, s + 3) (Equiv.swap (c, u + 1) (a, s + 1) x))))) := by
  simp only [Canon.UnorientedDiagram.triangleSlide, Equiv.Perm.mul_apply]

section Triangle

variable (P o) {a b c : P.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)

include hab hbc hac

/-- The ends at the corners of a triangle change places in the same way in the two codes. -/
theorem triangleSlide_symm_slotDart (d : P.Dart) :
    (P.toLinkDiagram o).triangleSlide c.1 a.1 b.1 (((P.slotDart o).symm c).2 + 1)
      ((P.slotDart o).symm a).2 ((P.slotDart o).symm b).2 ((P.slotDart o).symm d) =
        (P.slotDart o).symm (P.trianglePerm a b c d) := by
  have hc : ∀ {x y : P.Dart}, x.1 ≠ y.1 →
      Equiv.swap (P.rot x) (P.opp y) * Equiv.swap (P.opp (P.rot x)) y =
        Equiv.swap (P.opp (P.rot x)) y * Equiv.swap (P.rot x) (P.opp y) := fun {x y} h =>
    (commute_swap_swap (q := P.opp y) (P.opp_ne (P.rot x)).symm (fun e => h (congrArg Prod.fst e :))
      (fun e => h (congrArg Prod.fst e :).symm) (P.opp_ne y)).eq
  have key : P.trianglePerm a b c =
      Equiv.swap (P.opp (P.rot c)) a * Equiv.swap (P.rot c) (P.opp a) *
        (Equiv.swap (P.opp (P.rot a)) b * Equiv.swap (P.rot a) (P.opp b)) *
        (Equiv.swap (P.opp (P.rot b)) c * Equiv.swap (P.rot b) (P.opp c)) := by
    rw [P.trianglePerm_rotate hac.symm hab hbc.symm, ← hc hac.symm, ← hc hab, ← hc hbc]
    simp only [trianglePerm, mul_assoc]
  have he : ∀ x : P.Dart, (P.slotDart o).symm x = (x.1, ((P.slotDart o).symm x).2) := fun _ => rfl
  have hr : ∀ x : P.Dart, (P.rot x).1 = x.1 := fun _ => rfl
  have h : ∀ (s t u : Fin 4) (x : Fin P.numCrossings × Fin 4),
      (P.toLinkDiagram o).triangleSlide c.1 a.1 b.1 s t u x =
        Equiv.swap (c.1, s + 2) (a.1, t) (Equiv.swap (c.1, s) (a.1, t + 2)
          (Equiv.swap (a.1, t + 3) (b.1, u) (Equiv.swap (a.1, t + 1) (b.1, u + 2)
            (Equiv.swap (b.1, u + 3) (c.1, s + 3) (Equiv.swap (b.1, u + 1) (c.1, s + 1) x))))) :=
    triangleSlide_apply (P.toLinkDiagram o).toUnorientedDiagram c.1 a.1 b.1
  rw [h, key]
  simp only [Equiv.Perm.mul_apply, symm_slotDart_opp, (P.slotDart o).symm.injective.map_swap,
    symm_slotDart_rot, add_assoc, show (1 + 3 : Fin 4) = 0 from rfl, add_zero, hr,
    show (1 + 2 : Fin 4) = 3 from rfl, show (1 + 1 : Fin 4) = 2 from rfl]
  rw [he a, he b, he c]

end Triangle

/-- **The third moves agree**: an official code with a strand moved across a crossing goes over
into the other code with a strand moved across that crossing. -/
theorem isReidemeisterThree_of_flipsOrientedTriangle {tm tb mb : Bool}
    (h : FlipsOrientedTriangle tm tb mb X Y) :
    (X.1.toLinkDiagram X.2).IsReidemeisterThree (Y.1.toLinkDiagram Y.2) := by
  obtain ⟨a, b, c, hab, hbc, hac, ha, hb, hc, hoa, hoc, -, -, -, hl, e, r, he, hover, hout⟩ := h
  have hs := symm_slotDart_rot X.1 X.2
  have hm := symm_slotDart_mod_two X.1 X.2
  have hrc : X.1.isOver (X.1.rot c) = true :=
    (X.1.isOver_rot c.1 c.2).trans (congrArg (!·) hoc)
  refine ⟨hl.symm, c.1, a.1, b.1, ((X.1.slotDart X.2).symm c).2 + 1,
    ((X.1.slotDart X.2).symm a).2, ((X.1.slotDart X.2).symm b).2, e,
    ⟨hac.symm, hab, hbc, ?_, ?_, ?_, ?_, ?_⟩,
    fun x => (isPositiveAt_relabel hover hout x).symm, fun x => ?_⟩
  · exact (congrArg _ (hs c)).symm.trans
      ((edge_symm_slotDart X.1 X.2 (X.1.rot c)).trans (congrArg _ hc))
  · exact (congrArg _ (hs a)).symm.trans
      ((edge_symm_slotDart X.1 X.2 (X.1.rot a)).trans (congrArg _ ha))
  · refine (congrArg _ (hs b)).symm.trans ((edge_symm_slotDart X.1 X.2 (X.1.rot b)).trans
      ((congrArg _ hb).trans ?_))
    rw [add_assoc]
    exact Prod.ext rfl (add_zero _).symm
  · have h := hm (X.1.rot c)
    rwa [hs c, hrc] at h
  · rw [hm, hoa]
    rfl
  · have key : ∀ d, Y.1.slotDart Y.2 (Prod.map e id ((X.1.slotDart X.2).symm d)) =
        (e d.1, d.2 + r d.1) := fun d => by
      have h := slotDart_relabel hover hout ((X.1.slotDart X.2).symm d)
      rw [Equiv.apply_symm_apply] at h
      exact h.symm
    obtain ⟨d, rfl⟩ := (X.1.slotDart X.2).symm.surjective x
    have hτ := triangleSlide_symm_slotDart X.1 X.2 hab hbc hac
    have h₁ := congrArg (Prod.map e id) ((congrArg _ (edge_symm_slotDart X.1 X.2 d)).trans
      (hτ (X.1.edge d)))
    have h₂ := congrArg (Prod.map e id) (hτ d)
    refine (Y.1.slotDart Y.2).injective ((congrArg _ h₁).trans ((key _).trans
      (Eq.trans ?_ ((Y.1.slotDart_toLinkDiagram_edge Y.2 _).trans
        (congrArg Y.1.edge ((congrArg _ h₂).trans (key _)))).symm)))
    rw [he, flipEdge, Prod.mk.eta, Equiv.symm_apply_apply]

/-- An oriented move of official codes is a move of the other codes, in one of the two
directions. -/
theorem reidemeisterStep_of_isOrientedMove {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool}
    (h : IsOrientedMove τ X Y) :
    (X.1.toLinkDiagram X.2).ReidemeisterStep (Y.1.toLinkDiagram Y.2) := by
  refine ⟨_, _, Canon.LinkDiagram.isIso_refl _, Canon.LinkDiagram.isIso_refl _,
    X.1.toLinkDiagram_isPlanar X.2, Y.1.toLinkDiagram_isPlanar Y.2, ?_⟩
  obtain ⟨ccw, first⟩ | ⟨par, first⟩ | ⟨tm, tb, mb⟩ := τ
  · exact .inr (.inl (isReidemeisterOne_of_addsOrientedCurl h))
  · exact .inr (.inr (.inl (isReidemeisterTwo_of_addsOrientedBigon h.1)))
  · exact .inl (.inr (.inr (isReidemeisterThree_of_flipsOrientedTriangle h)))

/-- **One step agrees**: official codes that differ by a relabelling or by one oriented
Reidemeister move are Reidemeister equivalent as other codes. -/
theorem reidemeisterEquiv_of_step
    (h : IsoCarrying X.1 Y.1 X.2.out Y.2.out ∨ ∃ τ, IsOrientedReidemeisterMove τ X Y) :
    (X.1.toLinkDiagram X.2).ReidemeisterEquiv (Y.1.toLinkDiagram Y.2) := by
  obtain h | ⟨τ, h | h⟩ := h
  · obtain ⟨e, r, hv, ho⟩ := h.exists_isIsoVia
    exact .rel _ _ (.inl (hv.isIso_toLinkDiagram fun d =>
      (congrFun ho _).trans (hv.mapOrientation_out X.2 d)))
  · exact .rel _ _ (.inr (reidemeisterStep_of_isOrientedMove h.1))
  · exact .symm _ _ (.rel _ _ (.inr (reidemeisterStep_of_isOrientedMove h.1)))

end Published3.Links.OrientedMoves
