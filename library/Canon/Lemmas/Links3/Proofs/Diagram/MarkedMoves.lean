import Canon.Diagram.ReidemeisterEquivalence
import Canon.Lemmas.Links3.Proofs.Diagram.CodeComponents
import Canon.Lemmas.Links3.Proofs.Diagram.Erasure
import Canon.Lemmas.Links3.Proofs.Diagram.OrientedMoves
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Marks

/-!
# Moves of codes with marked crossings

A marked code carries a mark at every crossing, and its moves act on the crossings with one chosen
mark only.  When there is one mark only, every crossing may be moved, and these are the official
oriented Reidemeister moves of the official code read from the marked one: for each of the three
moves, a `Canon.LinkDiagram` that comes from an official code differs from another one by the move
exactly when the official codes do, in some oriented form.

## Main results

* `Published3.Links.MarkedMoves.isReidemeisterOne_iff`, `isReidemeisterTwo_iff`,
  `isReidemeisterThree_iff`: the three moves.
* `Published3.Links.MarkedMoves.isMove_or_isMove_iff_exists`: one move of marked codes.
* `Published3.Links.MarkedMoves.moveEquiv_iff`: sequences of moves.
-/

namespace Published3.Links.MarkedMoves

open Diagram Diagram.PD OrientedMoves
open Canon (MarkedCode)

section Relabel

variable {P Q : PD} (o : P.Orientation) (p : Q.Orientation) (f : P.Crossing → Q.Crossing)

/-- The relabelling of the darts that keeps their numbers, counted from the incoming end of the
lower strand. -/
def shift (x : P.Crossing) : ZMod 4 := Q.underInPos p (f x) - P.underInPos o x

/-- The relabelling keeps the numbers of the darts. -/
theorem relabel_slotDart (y : Fin P.numCrossings × Fin 4) :
    ((f (P.slotDart o y).1, (P.slotDart o y).2 + shift o p f (P.slotDart o y).1) : Q.Dart) =
      Q.slotDart p (f y.1, y.2) := by
  refine Prod.ext rfl ?_
  show P.underInPos o y.1 + (ZMod.finEquiv 4) y.2 + (Q.underInPos p (f y.1) - P.underInPos o y.1) =
    Q.underInPos p (f y.1) + (ZMod.finEquiv 4) y.2
  ring

/-- The relabelling keeps the upper strands. -/
theorem isOver_relabel (x : P.Crossing) (i : ZMod 4) :
    Q.isOver (f x, i + shift o p f x) = P.isOver (x, i) := by
  obtain ⟨y, hy⟩ := (P.slotDart o).surjective (x, i)
  have h := relabel_slotDart o p f y
  rw [hy] at h
  exact (congrArg Q.isOver h).trans ((Q.isOver_slotDart p _).trans
    ((P.isOver_slotDart o y).symm.trans (congrArg P.isOver hy)))

variable {o p f}

/-- The relabelling keeps the directions when the signs agree. -/
theorem out_relabel (hs : ∀ x, P.isPositiveAt o x = Q.isPositiveAt p (f x)) (x : P.Crossing)
    (i : ZMod 4) : p.out (f x, i + shift o p f x) = o.out (x, i) := by
  obtain ⟨y, hy⟩ := (P.slotDart o).surjective (x, i)
  have h := relabel_slotDart o p f y
  rw [hy] at h
  refine (congrArg p.out h).trans ((Q.out_slotDart p _).trans ?_)
  rw [← hy, P.out_slotDart o y, hs]

/-- An erasure of the other codes that keeps the signs is an official erasure that keeps the
directions. -/
theorem erasesCarrying_of_isErasure {cs : List Q.Crossing} (hcs : cs.Nodup)
    (h : (Q.toLinkDiagram p).IsErasure cs.toFinset (P.toLinkDiagram o).toUnorientedDiagram f)
    (hs : ∀ x, P.isPositiveAt o x = Q.isPositiveAt p (f x)) :
    Q.ErasesCarrying cs P p.out o.out := by
  have hover : ∀ (P : PD) (o : P.Orientation) (c : P.Crossing),
      P.isOver (c, 1 + P.underInPos o c) = true := fun P o c => by
    rw [add_comm]
    exact P.isOver_slotDart o (c, 1)
  exact ⟨f, shift o p f, Erasure.erasesVia_of_isErasure hcs (hover P o) (hover Q p) h,
    out_relabel hs⟩

end Relabel

variable {X Y : Σ D : PD, D.Orientation}

/-- **The first moves agree.** -/
theorem isReidemeisterOne_iff : (Y.1.toLinkDiagram Y.2).IsReidemeisterOne (X.1.toLinkDiagram X.2) ↔
    ∃ ccw first, AddsOrientedCurl ccw first X Y := by
  refine ⟨?_, fun ⟨_, _, h⟩ => isReidemeisterOne_of_addsOrientedCurl h⟩
  rintro ⟨c, s, e, hk, he, hs⟩
  refine ⟨_, _, Y.1.slotDart Y.2 (c, s), ?_, rfl, rfl,
    erasesCarrying_of_isErasure (List.nodup_singleton _) he hs⟩
  exact (Y.1.slotDart_toLinkDiagram_edge Y.2 (c, s)).symm.trans
    ((congrArg (Y.1.slotDart Y.2) hk).trans (Y.1.slotDart_turn Y.2 (c, s)))

/-- The arc after the next dart round a crossing, in the numbering of the darts. -/
theorem edge_rot_slotDart (P : PD) (o : P.Orientation) (c : P.Crossing) (s : Fin 4) :
    P.edge (P.rot (P.slotDart o (c, s))) =
      P.slotDart o ((P.toLinkDiagram o).edge ((c, s + 1) : Fin P.numCrossings × Fin 4)) :=
  ((P.slotDart_toLinkDiagram_edge o (c, s + 1)).trans
    (congrArg P.edge (P.slotDart_turn o (c, s)))).symm

/-- **The second moves agree.** -/
theorem isReidemeisterTwo_iff : (Y.1.toLinkDiagram Y.2).IsReidemeisterTwo (X.1.toLinkDiagram X.2) ↔
    ∃ par first, AddsOrientedBigon par first X Y := by
  refine ⟨?_, fun ⟨_, _, h⟩ => isReidemeisterTwo_of_addsOrientedBigon h⟩
  rintro ⟨(c : Y.1.Crossing), (d : Y.1.Crossing), s, t, e, ⟨hcd, h₁, h₂, hst⟩, he, hs⟩
  have key : ∀ a b : Y.1.Dart, a.1 ≠ b.1 → Y.1.edge (Y.1.rot a) = b → Y.1.edge (Y.1.rot b) = a →
      Y.1.isOver a = true → Y.1.isOver b = false →
        (Y.1.toLinkDiagram Y.2).IsErasure ([a.1, b.1] : List Y.1.Crossing).toFinset
          (X.1.toLinkDiagram X.2).toUnorientedDiagram e →
            ∃ par first, AddsOrientedBigon par first X Y :=
    fun a b hab ha hb hoa hob he => ⟨_, _, a, b, hab, ha, hb, hoa, hob, decide_eq_true_iff,
      decide_eq_true_iff, erasesCarrying_of_isErasure (by simpa using hab) he hs⟩
  have hs4 : ∀ s : Fin 4, s + 3 + 1 = s := by decide
  have ha : Y.1.edge (Y.1.rot (Y.1.slotDart Y.2 (c, s + 3))) = Y.1.slotDart Y.2 (d, t) := by
    rw [edge_rot_slotDart, hs4]
    exact congrArg _ h₁
  have hb : Y.1.edge (Y.1.rot (Y.1.slotDart Y.2 (d, t))) = Y.1.slotDart Y.2 (c, s + 3) := by
    rw [edge_rot_slotDart]
    exact congrArg _ ((congrArg _ h₂.symm).trans ((Y.1.toLinkDiagram Y.2).edge_edge _))
  have ho : Y.1.isOver (Y.1.slotDart Y.2 (c, s + 3)) = !Y.1.isOver (Y.1.slotDart Y.2 (d, t)) := by
    rw [isOver_slotDart, isOver_slotDart]
    exact (by decide : ∀ s t : Fin 4, (s : ℕ) % 2 = (t : ℕ) % 2 →
      decide (s + 3 = 1 ∨ s + 3 = 3) = !decide (t = 1 ∨ t = 3)) s t hst
  have he' : ∀ S : Finset Y.1.Crossing, S = {c, d} →
      (Y.1.toLinkDiagram Y.2).IsErasure S (X.1.toLinkDiagram X.2).toUnorientedDiagram e := by
    rintro _ rfl
    exact he
  cases hd : Y.1.isOver (Y.1.slotDart Y.2 (d, t)) with
  | false => exact key _ _ hcd ha hb (ho.trans (congrArg (!·) hd)) hd (he' _ (by simp))
  | true =>
    exact key _ _ (Ne.symm hcd) hb ha hd (ho.trans (congrArg (!·) hd))
      (he' _ (by simp [Finset.pair_comm]))

/-- **The third moves agree.** -/
theorem isReidemeisterThree_iff :
    (X.1.toLinkDiagram X.2).IsReidemeisterThree (Y.1.toLinkDiagram Y.2) ↔
      ∃ tm tb mb, FlipsOrientedTriangle tm tb mb X Y := by
  refine ⟨?_, fun ⟨_, _, _, h⟩ => isReidemeisterThree_of_flipsOrientedTriangle h⟩
  rintro ⟨hl, (c : X.1.Crossing), (a : X.1.Crossing), (b : X.1.Crossing), s, t, u,
    (e : X.1.Crossing ≃ Y.1.Crossing), ⟨hca, hab, hbc, h₁, h₂, h₃, hs, ht⟩, hpos, he⟩
  have hs4 : ∀ s : Fin 4, s + 3 + 1 = s := by decide
  have hx : ∀ (c : X.1.Crossing) (s : Fin 4),
      (X.1.slotDart X.2).symm (X.1.slotDart X.2 (c, s)) = (c, s) := fun c s =>
    (X.1.slotDart X.2).symm_apply_apply (c, s)
  have hτ := triangleSlide_symm_slotDart X.1 X.2 (a := X.1.slotDart X.2 (a, t))
    (b := X.1.slotDart X.2 (b, u)) (c := X.1.slotDart X.2 (c, s + 3)) hab hbc hca.symm
  simp only [hx, hs4] at hτ
  refine ⟨_, _, _, X.1.slotDart X.2 (a, t), X.1.slotDart X.2 (b, u), X.1.slotDart X.2 (c, s + 3),
    hab, hbc, hca.symm, ?_, ?_, ?_, ?_, ?_, decide_eq_true_iff, decide_eq_true_iff,
    decide_eq_true_iff, hl.symm, e, shift X.2 Y.2 e, ?_, isOver_relabel X.2 Y.2 e,
    out_relabel fun x => (hpos x).symm⟩
  · rw [edge_rot_slotDart]
    exact congrArg _ h₂
  · rw [edge_rot_slotDart]
    exact congrArg _ h₃
  · rw [edge_rot_slotDart, hs4]
    exact congrArg _ h₁
  · rw [isOver_slotDart]
    exact (by decide : ∀ t : Fin 4, (t : ℕ) % 2 = 1 → decide (t = 1 ∨ t = 3) = true) t ht
  · rw [isOver_slotDart]
    exact (by decide : ∀ s : Fin 4, (s : ℕ) % 2 = 1 →
      decide (s + 3 = 1 ∨ s + 3 = 3) = false) s hs
  · intro x i
    have hm : ∀ d : X.1.Dart, ((e d.1, d.2 + shift X.2 Y.2 e d.1) : Y.1.Dart) =
        Y.1.slotDart Y.2 (Prod.map e id ((X.1.slotDart X.2).symm d)) := fun d => by
      have h := relabel_slotDart X.2 Y.2 e ((X.1.slotDart X.2).symm d)
      rwa [Equiv.apply_symm_apply] at h
    set π := X.1.trianglePerm (X.1.slotDart X.2 (a, t)) (X.1.slotDart X.2 (b, u))
      (X.1.slotDart X.2 (c, s + 3))
    have h := he ((X.1.slotDart X.2).symm (π.symm (x, i)))
    rw [edge_symm_slotDart] at h
    have h₄ := (hτ (π.symm (x, i))).trans (congrArg _ (π.apply_symm_apply (x, i)))
    refine (congrArg Y.1.edge (hm (x, i))).trans (Eq.trans ?_ (hm _).symm)
    refine (Y.1.slotDart_toLinkDiagram_edge Y.2 _).symm.trans (congrArg _ ?_)
    exact ((congrArg (Prod.map e id) (hτ _)).symm.trans (h.trans
      (congrArg (fun z => (Y.1.toLinkDiagram Y.2).edge (Prod.map e id z)) h₄))).symm

section OneMark

variable {κ : Type*} [Subsingleton κ] {free : κ} {X Y : MarkedCode κ}
  {A B : Σ D : PD, D.Orientation}

/-- With one mark, a move of marked codes in either direction is an official move of some oriented
form in either direction. -/
theorem isMove_or_isMove_iff (hX : X.diagram = A.1.toLinkDiagram A.2)
    (hY : Y.diagram = B.1.toLinkDiagram B.2) :
    X.IsMove Y free ∨ Y.IsMove X free ↔ ∃ τ, IsOrientedMove τ A B ∨ IsOrientedMove τ B A := by
  have key : ∀ {X Y : MarkedCode κ} {A B : Σ D : PD, D.Orientation},
      X.diagram = A.1.toLinkDiagram A.2 → Y.diagram = B.1.toLinkDiagram B.2 → (X.IsMove Y free ↔
        (∃ ccw first, AddsOrientedCurl ccw first B A) ∨
          (∃ par first, AddsOrientedBigon par first B A) ∨
            ∃ tm tb mb, FlipsOrientedTriangle tm tb mb A B) := by
    intro X Y A B hX hY
    rw [← isReidemeisterOne_iff, ← isReidemeisterTwo_iff, ← isReidemeisterThree_iff, ← hX, ← hY]
    refine or_congr ⟨fun ⟨c, s, e, hk, he, hs, _⟩ => ⟨c, s, e, hk, he, hs⟩,
      fun ⟨c, s, e, hk, he, hs⟩ => ⟨c, s, e, hk, he, hs, fun _ => Subsingleton.elim _ _,
        Subsingleton.elim _ _⟩⟩ (or_congr ⟨fun ⟨c, d, s, t, e, hb, he, hs, _⟩ =>
          ⟨c, d, s, t, e, hb, he, hs⟩, fun ⟨c, d, s, t, e, hb, he, hs⟩ =>
          ⟨c, d, s, t, e, hb, he, hs, fun _ => Subsingleton.elim _ _, Subsingleton.elim _ _,
            Subsingleton.elim _ _⟩⟩ (and_congr_right fun _ =>
              ⟨fun ⟨a, b, c, s, t, u, e, ht, hs, _, _, he⟩ => ⟨a, b, c, s, t, u, e, ht, hs, he⟩,
              fun ⟨a, b, c, s, t, u, e, ht, hs, he⟩ => ⟨a, b, c, s, t, u, e, ht, hs,
                fun _ => Subsingleton.elim _ _, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _,
                  Subsingleton.elim _ _⟩, he⟩⟩))
  have hτ : ∀ A B : Σ D : PD, D.Orientation, (∃ τ, IsOrientedMove τ A B) ↔
      (∃ ccw first, AddsOrientedCurl ccw first A B) ∨
        (∃ par first, AddsOrientedBigon par first A B) ∨
          ∃ tm tb mb, FlipsOrientedTriangle tm tb mb A B := by
    intro A B
    constructor
    · rintro ⟨⟨ccw, first⟩ | ⟨par, first⟩ | ⟨tm, tb, mb⟩, h⟩
      exacts [.inl ⟨ccw, first, h⟩, .inr (.inl ⟨par, first, h.1⟩), .inr (.inr ⟨tm, tb, mb, h⟩)]
    · rintro (⟨ccw, first, h⟩ | ⟨par, first, h⟩ | ⟨tm, tb, mb, h⟩)
      exacts [⟨.inl (ccw, first), h⟩, ⟨.inr (.inl (par, first)), h, sameGenus _ _⟩,
        ⟨.inr (.inr (tm, tb, mb)), h⟩]
  rw [exists_or, hτ, hτ, key hX hY, key hY hX]
  have h : ∀ p q r p' q' r' : Prop, (p ∨ q ∨ r) ∨ p' ∨ q' ∨ r' ↔ (p' ∨ q' ∨ r) ∨ p ∨ q ∨ r' := by
    tauto
  exact h _ _ _ _ _ _

/-- A planar code with signs, read as an official oriented code. -/
abbrev ofPlanar (D : Canon.LinkDiagram) (h : D.IsPlanar) : Σ D : PD, D.Orientation :=
  ⟨ofUnoriented D.toUnorientedDiagram h, ofLinkOrientation D h⟩

omit [Subsingleton κ] in
/-- The components without crossings have the same directions in all codes read from planar
ones, so a move keeps those that it does not create. -/
theorem isOrientedReidemeisterMove_iff (hX : X.diagram.IsPlanar) (hY : Y.diagram.IsPlanar)
    {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool} :
    IsOrientedReidemeisterMove τ (ofPlanar _ hX) (ofPlanar _ hY) ↔
      IsOrientedMove τ (ofPlanar _ hX) (ofPlanar _ hY) ∨
        IsOrientedMove τ (ofPlanar _ hY) (ofPlanar _ hX) := by
  have hl : ∀ {A B : Σ D : PD, D.Orientation}, IsOrientedMove τ A B → B.1.loops ≤ A.1.loops := by
    intro A B h
    obtain ⟨ccw, first⟩ | ⟨par, first⟩ | ⟨tm, tb, mb⟩ := τ
    · obtain ⟨d, -, -, -, f, r, he, -⟩ := h
      exact he.1 ▸ Nat.le_add_right _ _
    · obtain ⟨⟨a, b, -, -, -, -, -, -, -, f, r, he, -⟩, -⟩ := h
      exact he.1 ▸ Nat.le_add_right _ _
    · obtain ⟨a, b, c, -, -, -, -, -, -, -, -, -, -, -, he, -⟩ := h
      exact he.ge
  have key : ∀ {D D' : Canon.LinkDiagram} (h : D.IsPlanar) (h' : D'.IsPlanar),
      (ofPlanar D h).1.loops ≤ (ofPlanar D' h').1.loops →
        LoopsAmong (ofPlanar D h) (ofPlanar D' h') := by
    intro D D' h h' hl b
    cases b
    · simp [ofLinkOrientation]
    · simpa [ofLinkOrientation] using hl
  exact or_congr (and_iff_left_of_imp fun h => key hY hX (hl h))
    (and_iff_left_of_imp fun h => key hX hY (hl h))

/-- **Moves**: with one mark, planar marked codes differ by a move, in one of the two directions,
exactly when the official codes read from them differ by a Reidemeister move of some oriented
form. -/
theorem isMove_or_isMove_iff_exists (hX : X.diagram.IsPlanar) (hY : Y.diagram.IsPlanar) :
    X.IsMove Y free ∨ Y.IsMove X free ↔
      ∃ τ, IsOrientedReidemeisterMove τ (ofPlanar _ hX) (ofPlanar _ hY) := by
  simp only [isOrientedReidemeisterMove_iff]
  exact isMove_or_isMove_iff (toLinkDiagram_ofUnoriented _ hX).symm
    (toLinkDiagram_ofUnoriented _ hY).symm

/-- **Sequences of moves**: with one mark, planar marked codes are equivalent exactly when the
official codes read from them are related by oriented Reidemeister moves of any forms. -/
theorem moveEquiv_iff (hX : X.diagram.IsPlanar) (hY : Y.diagram.IsPlanar) :
    MarkedCode.MoveEquiv (fun X => X.diagram.IsPlanar) free X Y ↔
      OrientedReidemeisterEquivalent Set.univ (ofPlanar _ hX) (ofPlanar _ hY) := by
  constructor
  · intro h
    suffices H : (X.diagram.IsPlanar ↔ Y.diagram.IsPlanar) ∧ ∀ hX hY,
        OrientedReidemeisterEquivalent Set.univ (ofPlanar X.diagram hX) (ofPlanar Y.diagram hY) from
      H.2 hX hY
    clear hX hY
    induction h with
    | rel X Y h =>
      obtain ⟨hX, hY, h | h⟩ := h
      · exact ⟨iff_of_true hX hY, fun hX hY =>
          .of_isoCarrying (h.toDiagram.isoCarrying_ofLinkOrientation hX hY)⟩
      · obtain ⟨τ, h⟩ := (isMove_or_isMove_iff_exists hX hY).1 (.inl h)
        exact ⟨iff_of_true hX hY, fun _ _ => .of_isOrientedReidemeisterMove trivial h⟩
    | refl X => exact ⟨Iff.rfl, fun _ _ => .refl _ _⟩
    | symm X Y _ ih => exact ⟨ih.1.symm, fun hY hX => (ih.2 hX hY).symm⟩
    | trans X Y Z _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hX hZ => (ih.2 hX (ih.1.1 hX)).trans (ih'.2 _ hZ)⟩
  · intro h
    have hiso : ∀ {X Y : MarkedCode κ}, X.diagram.IsPlanar → Y.diagram.IsPlanar →
        X.diagram.IsIso Y.diagram → MarkedCode.MoveEquiv (fun X => X.diagram.IsPlanar) free X Y :=
      fun hX hY ⟨hl, e, hs, he⟩ => .of_isIso hX hY ⟨hl, e, hs, fun _ => Subsingleton.elim _ _, he⟩
    let m : (Σ D : PD, D.Orientation) → MarkedCode κ := fun A =>
      ⟨A.1.toLinkDiagram A.2, fun _ => free⟩
    have hm : ∀ A, (m A).diagram.IsPlanar := fun A => A.1.toLinkDiagram_isPlanar A.2
    have key : ∀ {A B}, OrientedReidemeisterEquivalent Set.univ A B →
        MarkedCode.MoveEquiv (fun X => X.diagram.IsPlanar) free (m A) (m B) := by
      intro A B h
      induction h with
      | refl => exact .refl _
      | @tail B C _ h ih =>
        refine ih.trans _ _ _ ?_
        obtain h | ⟨τ, -, h⟩ := h
        · obtain ⟨e, r, hv, ho⟩ := h.exists_isIsoVia
          exact hiso (hm B) (hm C) (hv.isIso_toLinkDiagram fun d =>
            (congrFun ho _).trans (hv.mapOrientation_out B.2 d))
        · obtain h | h := (isMove_or_isMove_iff (X := m B) (Y := m C) (free := free) rfl rfl).2
            ⟨τ, h.imp And.left And.left⟩
          · exact MarkedCode.MoveEquiv.of_move (hm B) (hm C) h
          · exact .symm _ _ (MarkedCode.MoveEquiv.of_move (hm C) (hm B) h)
    refine .trans _ _ _ (.symm _ _ (hiso (hm _) hX ?_)) (.trans _ _ _ (key h) (hiso (hm _) hY ?_))
    · exact X.diagram.isIso_toLinkDiagram_ofUnoriented hX
    · exact Y.diagram.isIso_toLinkDiagram_ofUnoriented hY

end OneMark

end Published3.Links.MarkedMoves
