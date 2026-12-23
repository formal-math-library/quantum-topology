/-
The doubled codes of a knot code and of the code with its disc turned over.
-/
import Canon.Lemmas.LinkPoly.Mutation.Turn
import Canon.Lemmas.LinkPoly.Mutation.Parallel.CableTurn
import Canon.Lemmas.LinkPoly.Mutation.Parallel.DoubleErase
import Canon.Lemmas.LinkPoly.Mutation.Parallel.GlueMap
import Canon.Lemmas.LinkPoly.Mutation.Parallel.TurnLayering

/-!
# Doubled codes of a mutation

Let `T` and `T'` be the doubled codes, with the circle of the disc, of a knot code and of the code
with the disc turned over.  Their outsides agree, and the inside of `T'` is that of `T` turned.

## Main definitions

* `Diagram.PD.DiscMutation.circleTurn`: a turn of the darts of the codes with the circle.
* `Diagram.PD.DiscMutation.doubledTurn`: the turn of the doubled codes that it induces.

## Main statements

* `Diagram.PD.DiscMutation.value_doubled_symm_right`: `T'` is `T` as an outside.
* `Diagram.PD.DiscMutation.value_doubled_symm_left`: `T'` is the turned `T` as an inside.
-/

namespace LinkPoly

namespace Mutation

open Diagram

/-- The turn of the eight points lies over the turn of the four points. -/
theorem double_turnPoint : ∀ (a : Fin 3) (q : ZMod 8),
    doubleGroup (turnPoint a q) = PD.CutDisc.pairing a (doubleGroup q) ∧
      doubleCopy (turnPoint a q) =
        (if decide (a ≠ 0) then 1 - doubleCopy q else doubleCopy q) ∧
      turnPoint a (turnPoint a q) = q := by
  decide

end Mutation

end LinkPoly

namespace Diagram

namespace PD

open LinkPoly LinkPoly.Mutation LinkPoly.Descent

namespace DiscMutation

variable {D D' : PD} (M : DiscMutation D D')

/-! ### The darts of the codes with the circle -/

/-- A turn of the darts of the codes with the circle: the darts of the code are turned, the point
`k` of the circle goes to `σ k`, reflected if `ρ`. -/
def circleTurn (σ : ZMod 4 ≃ ZMod 4) (ρ : Bool) :
    CircleCrossing D × ZMod 4 ≃ CircleCrossing D' × ZMod 4 where
  toFun
    | (.inl c, i) => liftDart (M.dart (c, i))
    | (.inr k, i) => (.inr (σ k), if ρ then -i else i)
  invFun
    | (.inl c, i) => liftDart (M.dart.symm (c, i))
    | (.inr k, i) => (.inr (σ.symm k), if ρ then -i else i)
  left_inv := by
    rintro ⟨c | k, i⟩
    · show liftDart (M.dart.symm ((M.dart (c, i)).1, (M.dart (c, i)).2)) = _
      rw [Prod.mk.eta, M.dart.symm_apply_apply]
      rfl
    · cases ρ <;> simp
  right_inv := by
    rintro ⟨c | k, i⟩
    · show liftDart (M.dart ((M.dart.symm (c, i)).1, (M.dart.symm (c, i)).2)) = _
      rw [Prod.mk.eta, M.dart.apply_symm_apply]
      rfl
    · cases ρ <;> simp

/-- The crossings at which the turn of the darts reflects. -/
def circleReflect (ρ : Bool) : CircleCrossing D → Bool :=
  Sum.elim (fun c => M.inside c && M.reverses) fun _ => ρ

/-- The crossings at which the turn of the darts exchanges over and under. -/
def circleExch : CircleCrossing D → Bool :=
  Sum.elim (fun c => M.inside c && M.reverses) fun _ => false

/-- The regions are kept. -/
theorem circleRegion_circleTurn (σ : ZMod 4 ≃ ZMod 4) (ρ : Bool)
    (x : CircleCrossing D × ZMod 4) :
    M.symm.circleRegion (M.circleTurn σ ρ x) = M.circleRegion x := by
  obtain ⟨c | k, i⟩ := x
  · exact congrArg some (M.symm_inside_dart (c, i))
  · have key : ∀ (ρ : Bool) (i : ZMod 4),
        (if (if ρ then -i else i) = 0 then some true
          else if (if ρ then -i else i) = 2 then some false else none : Option Bool) =
        if i = 0 then some true else if i = 2 then some false else none := by decide
    exact key ρ i

/-- A dart that is no end goes to a dart that is no end. -/
theorem dart_ne_ends {d : D.Dart} (h : ∀ k, d ≠ M.innerEnd k ∧ d ≠ M.outerEnd k) (k : ZMod 4) :
    M.dart d ≠ M.symm.innerEnd k ∧ M.dart d ≠ M.symm.outerEnd k :=
  ⟨fun e => (h (M.perm k)).1 (M.dart.injective e), fun e => (h k).2 (M.dart.injective e)⟩

/-- The next point goes to the next or to the previous one. -/
theorem perm_add_one (k : ZMod 4) :
    M.perm (k + 1) = if M.reverses then M.perm k - 1 else M.perm k + 1 := by
  rcases M.axis with ⟨e, e'⟩ | ⟨e, e' | e'⟩ <;> rw [e, e'] <;> revert k <;> decide

/-- The turn of the four points, as a bijection. -/
def permEquiv : ZMod 4 ≃ ZMod 4 :=
  ⟨M.perm, M.perm, M.perm_perm, M.perm_perm⟩

/-- Outside, arcs go to arcs. -/
theorem circleArc_circleTurn_outside {x : CircleCrossing D × ZMod 4}
    (hx : M.circleRegion x = some false) :
    M.symm.circleArc (M.circleTurn (Equiv.refl _) false x) =
      M.circleTurn (Equiv.refl _) false (M.circleArc x) := by
  rcases M.circle_cases x with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨d, hd, rfl⟩ | ⟨k, rfl | rfl | rfl | rfl⟩
  · simp [circleRegion, liftDart, M.inside_innerEnd] at hx
  · rw [M.circleArc_outerEnd]
    exact M.symm.circleArc_outerEnd k
  · rw [M.circleArc_of_ne hd]
    refine (M.symm.circleArc_of_ne (M.dart_ne_ends hd)).trans ?_
    rw [M.edge_dart d (M.cutDisc.inside_edge hd)]
    rfl
  · simp [circleRegion] at hx
  · simp +decide [circleRegion] at hx
  · rw [(M.circleArc_inr k).2.2.1]
    exact (M.symm.circleArc_inr k).2.2.1
  · simp +decide [circleRegion] at hx

/-- Inside and on the circle, arcs go to arcs. -/
theorem circleArc_circleTurn_inside {x : CircleCrossing D × ZMod 4}
    (hx : M.circleRegion x ≠ some false) :
    M.symm.circleArc (M.circleTurn M.permEquiv M.reverses x) =
      M.circleTurn M.permEquiv M.reverses (M.circleArc x) := by
  rcases M.circle_cases x with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨d, hd, rfl⟩ | ⟨k, rfl | rfl | rfl | rfl⟩
  · rw [M.circleArc_innerEnd]
    have e : M.symm.circleArc (liftDart (M.dart (M.innerEnd k))) = (.inr (M.perm k), 0) := by
      have h := M.symm.circleArc_innerEnd (M.perm k)
      rwa [show M.symm.innerEnd (M.perm k) = M.dart (M.innerEnd (M.perm (M.perm k))) from rfl,
        M.perm_perm] at h
    refine e.trans ?_
    show _ = (Sum.inr (M.perm k), if M.reverses then -(0 : ZMod 4) else 0)
    simp
  · simp [circleRegion, liftDart, M.inside_outerEnd] at hx
  · rw [M.circleArc_of_ne hd]
    refine (M.symm.circleArc_of_ne (M.dart_ne_ends hd)).trans ?_
    rw [M.edge_dart d (M.cutDisc.inside_edge hd)]
    rfl
  · rw [(M.circleArc_inr k).1]
    show M.symm.circleArc (.inr (M.perm k), if M.reverses then -(0 : ZMod 4) else 0) =
      liftDart (M.dart (M.innerEnd k))
    rw [neg_zero, ite_self, (M.symm.circleArc_inr _).1,
      show M.symm.innerEnd (M.perm k) = M.dart (M.innerEnd (M.perm (M.perm k))) from rfl,
      M.perm_perm]
  · rw [(M.circleArc_inr k).2.1]
    show M.symm.circleArc (.inr (M.perm k), if M.reverses then -(1 : ZMod 4) else 1) =
      (.inr (M.perm (k - 1)), if M.reverses then -(3 : ZMod 4) else 3)
    have h := M.perm_add_one (k - 1)
    rw [sub_add_cancel] at h
    cases hr : M.reverses <;>
      simp only [hr, Bool.false_eq_true, if_false, if_true] at h ⊢
    · rw [(M.symm.circleArc_inr _).2.1, h, add_sub_cancel_right]
    · rw [show -(1 : ZMod 4) = 3 from rfl, show -(3 : ZMod 4) = 1 from rfl,
        (M.symm.circleArc_inr _).2.2.2, h, sub_add_cancel]
  · simp +decide [circleRegion] at hx
  · rw [(M.circleArc_inr k).2.2.2]
    show M.symm.circleArc (.inr (M.perm k), if M.reverses then -(3 : ZMod 4) else 3) =
      (.inr (M.perm (k + 1)), if M.reverses then -(1 : ZMod 4) else 1)
    have h := M.perm_add_one k
    cases hr : M.reverses <;>
      simp only [hr, Bool.false_eq_true, if_false, if_true] at h ⊢
    · rw [(M.symm.circleArc_inr _).2.2.2, h]
    · rw [show -(1 : ZMod 4) = 3 from rfl, show -(3 : ZMod 4) = 1 from rfl,
        (M.symm.circleArc_inr _).2.1, h]

/-- Outside, the crossings are not reflected. -/
theorem circleReflect_outside {x : CircleCrossing D × ZMod 4}
    (hx : M.circleRegion x = some false) : M.circleReflect false x.1 = false := by
  obtain ⟨c | k, i⟩ := x
  · have h : M.inside c = false := Option.some.inj hx
    show (M.inside c && M.reverses) = false
    rw [h]
    rfl
  · rfl

/-- Inside and on the circle, the crossings are reflected as the plane is. -/
theorem circleReflect_inside {x : CircleCrossing D × ZMod 4}
    (hx : M.circleRegion x ≠ some false) : M.circleReflect M.reverses x.1 = M.reverses := by
  obtain ⟨c | k, i⟩ := x
  · have h : M.inside c = true := by
      cases e : M.inside c
      · exact absurd (congrArg some e) hx
      · rfl
    show (M.inside c && M.reverses) = M.reverses
    rw [h, Bool.true_and]
  · rfl

section Directions

variable {o : D.Orientation} {o' : D'.Orientation} {flip : Bool}
  (hflip : ∀ d, o'.out (M.dart d) = (o.out d != (M.inside d.1 && flip)))

include hflip in
/-- Outside, the directions are kept. -/
theorem circleOut_circleTurn_outside {x : CircleCrossing D × ZMod 4}
    (hx : M.circleRegion x = some false) :
    M.symm.circleOut o' (M.circleTurn (Equiv.refl _) false x) = M.circleOut o x := by
  obtain ⟨c | k, i⟩ := x
  · have h : M.inside c = false := Option.some.inj hx
    show o'.out (M.dart (c, i)) = o.out (c, i)
    simp [hflip, h]
  · have hi : i = 2 := by
      revert hx
      show (if i = 0 then some true else if i = 2 then some false else none : Option Bool) =
        some false → i = 2
      revert i
      decide
    subst hi
    show o'.out (M.symm.innerEnd k) = o.out (M.innerEnd k)
    have e := o'.out_edge (M.symm.innerEnd k)
    rw [M.symm.edge_innerEnd] at e
    have e' := o.out_edge (M.innerEnd k)
    rw [M.edge_innerEnd] at e'
    have e'' : o'.out (M.symm.outerEnd k) = o.out (M.outerEnd k) := by
      show o'.out (M.dart (M.outerEnd k)) = _
      simp [hflip, M.inside_outerEnd]
    rw [e'', e'] at e
    exact (Bool.not_inj e).symm

include hflip in
/-- Inside the directions are those of the turn, and the circle is reversed by a reflection. -/
theorem circleOut_circleTurn_inside {x : CircleCrossing D × ZMod 4}
    (hx : M.circleRegion x ≠ some false) :
    M.symm.circleOut o' (M.circleTurn M.permEquiv M.reverses x) =
      (M.circleOut o x != if M.circleRegion x = none then M.reverses else flip) := by
  obtain ⟨c | k, i⟩ := x
  · have h : M.inside c = true := by
      cases e : M.inside c
      · exact absurd (congrArg some e) hx
      · rfl
    show o'.out (M.dart (c, i)) = _
    simp [hflip, h, circleRegion, circleOut]
  · have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases key i with rfl | rfl | rfl | rfl
    · show M.symm.circleOut o' (.inr (M.perm k), if M.reverses then -(0 : ZMod 4) else 0) = _
      rw [neg_zero, ite_self]
      show (!o'.out (M.dart (M.innerEnd (M.perm (M.perm k))))) = ((!o.out (M.innerEnd k)) != flip)
      rw [M.perm_perm, hflip, M.inside_innerEnd]
      cases o.out (M.innerEnd k) <;> cases flip <;> rfl
    · show M.symm.circleOut o' (.inr (M.perm k), if M.reverses then -(1 : ZMod 4) else 1) = _
      cases M.reverses <;> rfl
    · exact absurd rfl hx
    · show M.symm.circleOut o' (.inr (M.perm k), if M.reverses then -(3 : ZMod 4) else 3) = _
      cases M.reverses <;> rfl

end Directions

/-! ### The numbered codes with the circle -/

variable (h1 : D.numComponentsB = 1) (h1' : D'.numComponentsB = 1)
  (o : D.Orientation) (o' : D'.Orientation) {flip : Bool}
  (hflip : ∀ d, o'.out (M.dart d) = (o.out d != (M.inside d.1 && flip)))

/-- Every dart of the code with the circle has a number. -/
theorem exists_circled_dart (d : (M.circled h1 o).code.Dart) :
    ∃ x : CircleCrossing D × ZMod 4, d = (circleNumber D x.1, x.2) :=
  ⟨((circleNumber D).symm d.1, d.2), Prod.ext ((circleNumber D).apply_symm_apply _).symm rfl⟩

/-- The regions of the code with the circle, at numbered crossings. -/
theorem region_circled (x : CircleCrossing D × ZMod 4) :
    (M.circled h1 o).region (circleNumber D x.1, x.2) = M.circleRegion x := by
  obtain ⟨c | k, i⟩ := x
  · exact M.region_numberDart h1 o (c, i)
  · exact (M.circled h1 o).region_mark k i

/-- The turn of the numbered darts. -/
noncomputable def circledTurn (σ : ZMod 4 ≃ ZMod 4) (ρ : Bool) :
    DartTurn (M.circled h1 o).code (M.symm.circled h1' o').code where
  dart := (circleEquiv D).trans ((M.circleTurn σ ρ).trans (circleEquiv D').symm)
  reflect c := M.circleReflect ρ ((circleNumber D).symm c)
  exch c := M.circleExch ((circleNumber D).symm c)
  dart_rot d := by
    obtain ⟨⟨x, i⟩, rfl⟩ := M.exists_circled_dart h1 o d
    show (circleEquiv D').symm
        (M.circleTurn σ ρ ((circleNumber D).symm (circleNumber D x), i + 1)) =
      if M.circleReflect ρ ((circleNumber D).symm (circleNumber D x)) then
        (((circleEquiv D').symm
            (M.circleTurn σ ρ ((circleNumber D).symm (circleNumber D x), i))).1,
          ((circleEquiv D').symm
            (M.circleTurn σ ρ ((circleNumber D).symm (circleNumber D x), i))).2 - 1)
      else (((circleEquiv D').symm
            (M.circleTurn σ ρ ((circleNumber D).symm (circleNumber D x), i))).1,
          ((circleEquiv D').symm
            (M.circleTurn σ ρ ((circleNumber D).symm (circleNumber D x), i))).2 + 1)
    rw [Equiv.symm_apply_apply]
    rcases x with c | k
    · have e := M.dart_rot (c, i)
      show (circleNumber D' (.inl (M.dart (D.rot (c, i))).1), (M.dart (D.rot (c, i))).2) = _
      rw [e]
      cases hb : M.inside c && M.reverses <;>
        simp only [circleReflect, Sum.elim_inl, hb, Bool.false_eq_true, if_false, if_true] <;>
        rfl
    · cases ρ
      · rfl
      · show (circleNumber D' (.inr (σ k)), -(i + 1)) = (circleNumber D' (.inr (σ k)), -i - 1)
        rw [neg_add, sub_eq_add_neg]
  isOver_dart d := by
    obtain ⟨⟨x, i⟩, rfl⟩ := M.exists_circled_dart h1 o d
    show circleOver (circleEquiv D' ((circleEquiv D').symm
        (M.circleTurn σ ρ ((circleNumber D).symm (circleNumber D x), i)))) =
      (circleOver ((circleNumber D).symm (circleNumber D x), i) !=
        M.circleExch ((circleNumber D).symm (circleNumber D x)))
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    rcases x with c | k
    · exact M.isOver_dart (c, i)
    · show decide ((if ρ then -i else i) = 1 ∨ (if ρ then -i else i) = 3) =
        (decide (i = 1 ∨ i = 3) != false)
      revert i ρ
      decide

variable (σ : ZMod 4 ≃ ZMod 4) (ρ : Bool)

/-- The turn at numbered crossings. -/
theorem circledTurn_dart (x : CircleCrossing D × ZMod 4) :
    (M.circledTurn h1 h1' o o' σ ρ).dart (circleNumber D x.1, x.2) =
      (circleNumber D' (M.circleTurn σ ρ x).1, (M.circleTurn σ ρ x).2) := by
  show (circleEquiv D').symm
    (M.circleTurn σ ρ ((circleNumber D).symm (circleNumber D x.1), x.2)) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The turn keeps the regions. -/
theorem region_circledTurn (d : (M.circled h1 o).code.Dart) :
    (M.symm.circled h1' o').region ((M.circledTurn h1 h1' o o' σ ρ).dart d) =
      (M.circled h1 o).region d := by
  obtain ⟨x, rfl⟩ := M.exists_circled_dart h1 o d
  rw [M.circledTurn_dart, M.symm.region_circled, M.region_circled, M.circleRegion_circleTurn]

/-- The turn keeps the numbers of copies. -/
theorem strandMult_circledTurn (d : (M.circled h1 o).code.Dart) :
    (M.symm.circled h1' o').code.strandMult (M.symm.circled h1' o').doubleMult
        ((M.circledTurn h1 h1' o o' σ ρ).dart d) =
      (M.circled h1 o).code.strandMult (M.circled h1 o).doubleMult d := by
  rw [MarkedCode.strandMult_doubleMult, MarkedCode.strandMult_doubleMult, M.region_circledTurn]

/-- The turn of a marked crossing. -/
theorem circledTurn_mark (k i : ZMod 4) :
    (M.circledTurn h1 h1' o o' σ ρ).dart ((M.circled h1 o).mark k, i) =
      ((M.symm.circled h1' o').mark (σ k), if ρ then -i else i) :=
  M.circledTurn_dart h1 h1' o o' σ ρ (.inr k, i)

/-- The marked crossings are reflected by `ρ`, and nothing is exchanged there. -/
theorem circledTurn_flags_mark (k : ZMod 4) :
    (M.circledTurn h1 h1' o o' σ ρ).reflect ((M.circled h1 o).mark k) = ρ ∧
      (M.circledTurn h1 h1' o o' σ ρ).exch ((M.circled h1 o).mark k) = false := by
  constructor
  · show M.circleReflect ρ ((circleNumber D).symm (circleNumber D (.inr k))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · show M.circleExch ((circleNumber D).symm (circleNumber D (.inr k))) = _
    rw [Equiv.symm_apply_apply]
    rfl

/-- Away from the circle the crossings inside are turned as the plane is. -/
theorem circledTurn_flags {c : (M.circled h1 o).code.Crossing}
    (hc : ¬ (M.circled h1 o).IsMarked c) :
    (M.circledTurn h1 h1' o o' σ ρ).reflect c = ((M.circled h1 o).inner c && M.reverses) ∧
      (M.circledTurn h1 h1' o o' σ ρ).exch c = ((M.circled h1 o).inner c && M.reverses) := by
  obtain ⟨x, rfl⟩ := (circleNumber D).surjective c
  rcases x with c | k
  · refine ⟨?_, ?_⟩
    · show M.circleReflect ρ ((circleNumber D).symm (circleNumber D (.inl c))) =
        (Sum.elim M.inside (fun _ => true) ((circleNumber D).symm (circleNumber D (.inl c))) &&
          M.reverses)
      rw [Equiv.symm_apply_apply]
      rfl
    · show M.circleExch ((circleNumber D).symm (circleNumber D (.inl c))) =
        (Sum.elim M.inside (fun _ => true) ((circleNumber D).symm (circleNumber D (.inl c))) &&
          M.reverses)
      rw [Equiv.symm_apply_apply]
      rfl
  · exact absurd ⟨k, rfl⟩ hc

/-- Outside, arcs go to arcs between crossings that are not reflected. -/
theorem edge_circledTurn_outside {d : (M.circled h1 o).code.Dart}
    (hd : (M.circled h1 o).region d = some false) :
    (M.symm.circled h1' o').code.edge
          ((M.circledTurn h1 h1' o o' (Equiv.refl _) false).dart d) =
        (M.circledTurn h1 h1' o o' (Equiv.refl _) false).dart ((M.circled h1 o).code.edge d) ∧
      (M.circledTurn h1 h1' o o' (Equiv.refl _) false).reflect d.1 = false := by
  obtain ⟨x, rfl⟩ := M.exists_circled_dart h1 o d
  rw [M.region_circled] at hd
  refine ⟨?_, ?_⟩
  · rw [M.edge_circled, M.circledTurn_dart, M.circledTurn_dart, M.symm.edge_circled,
      M.circleArc_circleTurn_outside hd]
  · show M.circleReflect false ((circleNumber D).symm (circleNumber D x.1)) = false
    rw [Equiv.symm_apply_apply]
    exact M.circleReflect_outside hd

/-- Inside and on the circle, arcs go to arcs between crossings that are reflected as the plane
is. -/
theorem edge_circledTurn_inside {d : (M.circled h1 o).code.Dart}
    (hd : (M.circled h1 o).region d ≠ some false) :
    (M.symm.circled h1' o').code.edge
          ((M.circledTurn h1 h1' o o' M.permEquiv M.reverses).dart d) =
        (M.circledTurn h1 h1' o o' M.permEquiv M.reverses).dart ((M.circled h1 o).code.edge d) ∧
      (M.circledTurn h1 h1' o o' M.permEquiv M.reverses).reflect d.1 = M.reverses := by
  obtain ⟨x, rfl⟩ := M.exists_circled_dart h1 o d
  rw [M.region_circled] at hd
  refine ⟨?_, ?_⟩
  · rw [M.edge_circled, M.circledTurn_dart, M.circledTurn_dart, M.symm.edge_circled,
      M.circleArc_circleTurn_inside hd]
  · show M.circleReflect M.reverses ((circleNumber D).symm (circleNumber D x.1)) = M.reverses
    rw [Equiv.symm_apply_apply]
    exact M.circleReflect_inside hd

/-! ### The doubled codes -/

/-- **The turn of the doubled codes.** -/
noncomputable def doubledTurn :
    DartTurn (M.circled h1 o).doubled.code (M.symm.circled h1' o').doubled.code :=
  (M.circledTurn h1 h1' o o' σ ρ).cable (M.strandMult_circledTurn h1 h1' o o' σ ρ)

/-- The dart beneath an image. -/
theorem fst_cableCoord_doubledTurn (x : (M.circled h1 o).doubled.code.Dart) :
    ((M.symm.circled h1' o').code.cableCoord (M.symm.circled h1' o').doubleMult
        ((M.doubledTurn h1 h1' o o' σ ρ).dart x)).1 =
      (M.circledTurn h1 h1' o o' σ ρ).dart
        ((M.circled h1 o).code.cableCoord (M.circled h1 o).doubleMult x).1 :=
  congrArg Prod.fst ((M.circledTurn h1 h1' o o' σ ρ).cableCoord_cable
    (M.strandMult_circledTurn h1 h1' o o' σ ρ) x)

/-- The turn of the doubled codes keeps the regions. -/
theorem region_doubledTurn (x : (M.circled h1 o).doubled.code.Dart) :
    (M.symm.circled h1' o').doubled.region ((M.doubledTurn h1 h1' o o' σ ρ).dart x) =
      (M.circled h1 o).doubled.region x := by
  rw [MarkedCode.region_doubled, MarkedCode.region_doubled, M.fst_cableCoord_doubledTurn,
    M.region_circledTurn]

/-- The turn of a doubled mark. -/
theorem doubledTurn_mark (q q' : ZMod 8) (hg : doubleGroup q' = σ (doubleGroup q))
    (hc : doubleCopy q' = if ρ then 1 - doubleCopy q else doubleCopy q) (i : ZMod 4) :
    (M.doubledTurn h1 h1' o o' σ ρ).dart ((M.circled h1 o).doubled.mark q, i) =
      ((M.symm.circled h1' o').doubled.mark q', if ρ then -i else i) := by
  let K := M.circled h1 o
  let K' := M.symm.circled h1' o'
  have h0 : (M.doubledTurn h1 h1' o o' σ ρ).dart (K.doubled.mark q, 0) =
      (K'.doubled.mark q', 0) := by
    refine K'.code.cableCoord_injective K'.doubleMult ?_
    refine ((M.circledTurn h1 h1' o o' σ ρ).cableCoord_cable
      (M.strandMult_circledTurn h1 h1' o o' σ ρ) _).trans ?_
    rw [K.cableCoord_doubleMark_zero, K'.cableCoord_doubleMark_zero, DartTurn.coordImage]
    dsimp only
    rw [M.circledTurn_mark h1 h1' o o' σ ρ, DartTurn.mirror,
      (M.circledTurn_flags_mark h1 h1' o o' σ ρ (doubleGroup q)).1,
      (M.circledTurn_flags_mark h1 h1' o o' σ ρ (doubleGroup q)).2, K.strandMult_mark_zero,
      hg, hc]
    cases ρ
    · simp
      rfl
    · simp only [neg_zero, if_true, Bool.bne_false]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      dsimp only
  have hr : (M.doubledTurn h1 h1' o o' σ ρ).reflect (K.doubled.mark q) = ρ := by
    show (M.circledTurn h1 h1' o o' σ ρ).reflect
      (K.code.cableTriple K.doubleMult (K.doubleMark q)).1 = ρ
    rw [K.cableTriple_doubleMark]
    exact (M.circledTurn_flags_mark h1 h1' o o' σ ρ _).1
  rw [(M.doubledTurn h1 h1' o o' σ ρ).dart_place, h0, hr, add_zero]

/-- Away from the circle the doubled crossings inside are turned as the plane is. -/
theorem doubledTurn_flags {c : (M.circled h1 o).doubled.code.Crossing}
    (hc : ¬ (M.circled h1 o).doubled.IsMarked c) :
    (M.doubledTurn h1 h1' o o' σ ρ).reflect c =
        ((M.circled h1 o).doubled.inner c && M.reverses) ∧
      (M.doubledTurn h1 h1' o o' σ ρ).exch c =
        ((M.circled h1 o).doubled.inner c && M.reverses) :=
  M.circledTurn_flags h1 h1' o o' σ ρ fun h => hc (((M.circled h1 o).isMarked_doubled_iff c).2 h)

/-- Outside, arcs of the doubled codes go to arcs. -/
theorem edge_doubledTurn_outside {x : (M.circled h1 o).doubled.code.Dart}
    (hx : (M.circled h1 o).doubled.region x = some false) :
    (M.doubledTurn h1 h1' o o' (Equiv.refl _) false).dart ((M.circled h1 o).doubled.code.edge x) =
      (M.symm.circled h1' o').doubled.code.edge
        ((M.doubledTurn h1 h1' o o' (Equiv.refl _) false).dart x) := by
  rw [MarkedCode.region_doubled] at hx
  refine DartTurn.cable_edge _ _ (M.circled h1 o).inCable_doubleMult
    (M.symm.circled h1' o').inCable_doubleMult x fun _ => ?_
  obtain ⟨e1, e2⟩ := M.edge_circledTurn_outside h1 h1' o o' hx
  exact ⟨e1, ((M.edge_circledTurn_outside h1 h1' o o'
    (by rw [MarkedCode.region_edge]; exact hx)).2).trans e2.symm⟩

/-- Inside and on the circle, arcs of the doubled codes go to arcs. -/
theorem edge_doubledTurn_inside {x : (M.circled h1 o).doubled.code.Dart}
    (hx : (M.circled h1 o).doubled.region x ≠ some false) :
    (M.doubledTurn h1 h1' o o' M.permEquiv M.reverses).dart
        ((M.circled h1 o).doubled.code.edge x) =
      (M.symm.circled h1' o').doubled.code.edge
        ((M.doubledTurn h1 h1' o o' M.permEquiv M.reverses).dart x) := by
  rw [MarkedCode.region_doubled] at hx
  refine DartTurn.cable_edge _ _ (M.circled h1 o).inCable_doubleMult
    (M.symm.circled h1' o').inCable_doubleMult x fun _ => ?_
  obtain ⟨e1, e2⟩ := M.edge_circledTurn_inside h1 h1' o o' hx
  exact ⟨e1, ((M.edge_circledTurn_inside h1 h1' o o'
    (by rw [MarkedCode.region_edge]; exact hx)).2).trans e2.symm⟩

include hflip in
/-- Outside, the directions of the doubled codes are kept. -/
theorem out_doubledTurn_outside {x : (M.circled h1 o).doubled.code.Dart}
    (hx : (M.circled h1 o).doubled.region x = some false) :
    (M.symm.circled h1' o').doubled.ori.out
        ((M.doubledTurn h1 h1' o o' (Equiv.refl _) false).dart x) =
      (M.circled h1 o).doubled.ori.out x := by
  rw [MarkedCode.region_doubled] at hx
  show (M.symm.circled h1' o').ori.out
    ((M.symm.circled h1' o').code.cableCoord (M.symm.circled h1' o').doubleMult _).1 =
    (M.circled h1 o).ori.out ((M.circled h1 o).code.cableCoord (M.circled h1 o).doubleMult x).1
  rw [M.fst_cableCoord_doubledTurn]
  generalize ((M.circled h1 o).code.cableCoord (M.circled h1 o).doubleMult x).1 = d at hx ⊢
  obtain ⟨y, rfl⟩ := M.exists_circled_dart h1 o d
  rw [M.region_circled] at hx
  rw [M.circledTurn_dart, M.symm.out_circled, M.out_circled]
  exact M.circleOut_circleTurn_outside hflip hx

include hflip in
/-- Inside, the directions are those of the turn. -/
theorem out_doubledTurn_inside {x : (M.circled h1 o).doubled.code.Dart}
    (hx : (M.circled h1 o).doubled.region x ≠ some false) :
    (M.symm.circled h1' o').doubled.ori.out
        ((M.doubledTurn h1 h1' o o' M.permEquiv M.reverses).dart x) =
      ((M.circled h1 o).doubled.ori.out x !=
        if (M.circled h1 o).doubled.region x = none then M.reverses else flip) := by
  rw [MarkedCode.region_doubled] at hx ⊢
  show (M.symm.circled h1' o').ori.out
    ((M.symm.circled h1' o').code.cableCoord (M.symm.circled h1' o').doubleMult _).1 =
    ((M.circled h1 o).ori.out ((M.circled h1 o).code.cableCoord (M.circled h1 o).doubleMult x).1 !=
      _)
  rw [M.fst_cableCoord_doubledTurn]
  generalize ((M.circled h1 o).code.cableCoord (M.circled h1 o).doubleMult x).1 = d at hx ⊢
  obtain ⟨y, rfl⟩ := M.exists_circled_dart h1 o d
  rw [M.region_circled] at hx ⊢
  rw [M.circledTurn_dart, M.symm.out_circled, M.out_circled]
  exact M.circleOut_circleTurn_inside hflip hx

/-! ### The values -/

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}

/-- **The doubled code of the turned code is that of the code, as an outside.** -/
theorem value_doubled_symm_right (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (hcar : M.Carries o o')
    (X : MarkedCode 8) :
    MarkedCode.value a z δ X (M.symm.circled h1' o').doubled =
      MarkedCode.value a z δ X (M.circled h1 o).doubled := by
  obtain ⟨flip, hflip⟩ := hcar
  let T := (M.circled h1 o).doubled
  let T' := (M.symm.circled h1' o').doubled
  let L := M.doubledTurn h1 h1' o o' (Equiv.refl _) false
  have hreg : ∀ x, T'.region (L.dart x) = T.region x :=
    M.region_doubledTurn h1 h1' o o' (Equiv.refl _) false
  refine MarkedCode.value_congr_right hδ
    (L.dart.subtypeEquiv fun x => by rw [hreg]) ?_ ?_ ?_ ?_ ?_ ?_ X
  · rw [M.loops_doubled_circled h1 o, M.symm.loops_doubled_circled h1' o']
  · intro p h
    exact M.doubledTurn_mark h1 h1' o o' (Equiv.refl _) false p p rfl rfl 2
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hs (rfl : y = T.code.rot x)
    show L.dart (T.code.rot x) = T'.code.rot (L.dart x)
    rw [L.dart_rot, show L.reflect x.1 = (T.inner x.1 && M.reverses) from
      (M.doubledTurn_flags h1 h1' o o' (Equiv.refl _) false hs.1).1, hs.2]
    rfl
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ (rfl : y = T.code.edge x)
    exact M.edge_doubledTurn_outside h1 h1' o o' hx
  · rintro ⟨x, hx⟩
    show T'.code.isOver (L.dart x) = T.code.isOver x
    rw [L.isOver_dart]
    by_cases hm : T.IsMarked x.1
    · obtain ⟨q, hq⟩ := hm
      rw [show L.exch x.1 = false by
        rw [← hq]
        show (M.circledTurn h1 h1' o o' (Equiv.refl _) false).exch
          ((M.circled h1 o).code.cableTriple _ ((M.circled h1 o).doubleMark q)).1 = false
        rw [MarkedCode.cableTriple_doubleMark]
        exact (M.circledTurn_flags_mark h1 h1' o o' _ _ _).2, Bool.bne_false]
    · have hs : T.inner x.1 = false := by
        rw [T.region_of_not_isMarked hm] at hx
        exact Option.some.inj hx
      rw [show L.exch x.1 = (T.inner x.1 && M.reverses) from
        (M.doubledTurn_flags h1 h1' o o' (Equiv.refl _) false hm).2, hs, Bool.false_and,
        Bool.bne_false]
  · rintro ⟨x, hx⟩
    exact M.out_doubledTurn_outside h1 h1' o o' hflip hx

/-- **The doubled code of the turned code is the turned doubled code, as an inside.** -/
theorem value_doubled_symm_left (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (t : Fin 3)
    (hperm : ∀ k, M.perm k = CutDisc.pairing t k) (hrev : M.reverses = decide (t ≠ 0))
    (hflip : ∀ d, o'.out (M.dart d) = (o.out d != (M.inside d.1 && flip))) (U : MarkedCode 8) :
    MarkedCode.value a z δ (M.symm.circled h1' o').doubled U =
      MarkedCode.value a z δ ((M.circled h1 o).doubled.turnBy t flip) U := by
  let T := (M.circled h1 o).doubled
  let T' := (M.symm.circled h1' o').doubled
  let L := M.doubledTurn h1 h1' o o' M.permEquiv M.reverses
  let h := T.turnByTurning t flip
  have hreg : ∀ x, T'.region (L.dart x) = T.region x :=
    M.region_doubledTurn h1 h1' o o' M.permEquiv M.reverses
  let φ : {d : (T.turnBy t flip).code.Dart // (T.turnBy t flip).region d ≠ some false} ≃
      {d : T'.code.Dart // T'.region d ≠ some false} :=
    (h.dart.symm.trans L.dart).subtypeEquiv fun d => by
      obtain ⟨y, rfl⟩ := h.dart.surjective d
      show _ ↔ T'.region (L.dart (h.dart.symm (h.dart y))) ≠ some false
      rw [Equiv.symm_apply_apply, hreg, h.region_dart]
  have hφ : ∀ y hy, (φ ⟨h.dart y, hy⟩).1 = L.dart y := fun y hy => by
    show L.dart (h.dart.symm (h.dart y)) = _
    rw [Equiv.symm_apply_apply]
  refine MarkedCode.value_congr_left hδ φ ?_ ?_ ?_ ?_ ?_ ?_ U
  · rw [M.symm.loops_doubled_circled h1' o', h.loops_eq, M.loops_doubled_circled h1 o]
  · intro p i hp
    have e : h.dart (T.mark (turnPoint t p), turnPlace (decide (t ≠ 0)) i) =
        ((T.turnBy t flip).mark p, i) := by
      rw [h.dart_mark, turnPlace_self]
    obtain ⟨hg, hc, -⟩ := double_turnPoint t (turnPoint t p)
    rw [(double_turnPoint t p).2.2] at hg hc
    have e' : (φ ⟨((T.turnBy t flip).mark p, i), hp⟩).1 =
        L.dart (T.mark (turnPoint t p), turnPlace (decide (t ≠ 0)) i) := by
      show L.dart (h.dart.symm ((T.turnBy t flip).mark p, i)) = _
      rw [← e, Equiv.symm_apply_apply]
    rw [e', M.doubledTurn_mark h1 h1' o o' M.permEquiv M.reverses _ p
      (hg.trans (hperm _).symm) (by rw [hrev]; exact hc)]
    refine Prod.ext rfl ?_
    show (if M.reverses then _ else _) = i
    rw [hrev]
    exact turnPlace_self _ i
  · rintro ⟨x, hx⟩ ⟨x', hx'⟩ hs (rfl : x' = (T.turnBy t flip).code.rot x)
    obtain ⟨y, rfl⟩ := h.dart.surjective x
    have hy : T.OnSide true y.1 := (h.onSide_cross true y.1).1 hs
    have e : (T.turnBy t flip).code.rot (h.dart y) =
        h.dart (y.1, y.2 + turnPlace (decide (t ≠ 0)) 1) :=
      Prod.ext rfl (show turnPlace _ y.2 + h.shift y.1 + 1 =
        turnPlace _ (y.2 + turnPlace _ 1) + h.shift y.1 by
          rw [turnPlace_add, turnPlace_self]; abel)
    rw [hφ, show (φ ⟨(T.turnBy t flip).code.rot (h.dart y), hx'⟩).1 =
      L.dart (y.1, y.2 + turnPlace (decide (t ≠ 0)) 1) by
        exact (congrArg (fun w => L.dart (h.dart.symm w)) e).trans
          (congrArg L.dart (h.dart.symm_apply_apply _))]
    have hr : L.reflect y.1 = decide (t ≠ 0) := by
      rw [show L.reflect y.1 = (T.inner y.1 && M.reverses) from
        (M.doubledTurn_flags h1 h1' o o' M.permEquiv M.reverses hy.1).1, hy.2, hrev, Bool.true_and]
    cases ht : decide (t ≠ 0) <;> rw [ht] at hr
    · exact (L.dart_rot y).trans (by rw [hr]; rfl)
    · show L.dart (y.1, y.2 + -1) = _
      rw [← sub_eq_add_neg, L.dart_sub_one, hr]
      rfl
  · rintro ⟨x, hx⟩ ⟨x', hx'⟩ (rfl : x' = (T.turnBy t flip).code.edge x)
    obtain ⟨y, rfl⟩ := h.dart.surjective x
    rw [h.region_dart] at hx
    rw [hφ]
    show L.dart (h.dart.symm ((T.turnBy t flip).code.edge (h.dart y))) = _
    rw [h.edge_dart, Equiv.symm_apply_apply]
    exact M.edge_doubledTurn_inside h1 h1' o o' hx
  · rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := h.dart.surjective x
    rw [h.region_dart] at hx
    rw [hφ, show (T.turnBy t flip).code.isOver (h.dart y) =
      (T.code.isOver y != (decide (t ≠ 0) && decide (¬ T.IsMarked y.1))) from h.isOver_eq y,
      L.isOver_dart]
    refine congrArg (bne (T.code.isOver y)) ?_
    by_cases hm : T.IsMarked y.1
    · rw [decide_eq_false (not_not.2 hm), Bool.and_false]
      obtain ⟨q, hq⟩ := hm
      rw [← hq]
      show (M.circledTurn h1 h1' o o' M.permEquiv M.reverses).exch
        ((M.circled h1 o).code.cableTriple _ ((M.circled h1 o).doubleMark q)).1 = false
      rw [MarkedCode.cableTriple_doubleMark]
      exact (M.circledTurn_flags_mark h1 h1' o o' _ _ _).2
    · have hin : T.inner y.1 = true := by
        rw [T.region_of_not_isMarked hm] at hx
        cases e : T.inner y.1
        · exact absurd (congrArg some e) hx
        · rfl
      rw [show L.exch y.1 = (T.inner y.1 && M.reverses) from
        (M.doubledTurn_flags h1 h1' o o' M.permEquiv M.reverses hm).2, hin, decide_eq_true hm,
        hrev, Bool.and_true, Bool.true_and]
  · rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := h.dart.surjective x
    rw [h.region_dart] at hx
    rw [hφ, show (T.turnBy t flip).ori.out (h.dart y) =
      (T.ori.out y != (if T.region y = none then decide (t ≠ 0) else flip)) from h.out_eq y,
      ← hrev]
    exact M.out_doubledTurn_inside h1 h1' o o' hflip hx

end DiscMutation

end PD

end Diagram
