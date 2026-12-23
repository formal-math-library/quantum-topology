/-
The surfaces with minimal seams of a third move exist.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.HoleCircle
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.JoinState
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.RetractStates
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.SaddleCount

/-!
# The surfaces of a third move

There are surfaces with minimal seams, in both directions, between states that agree outside the
hole: between states of the two sides that show one picture, and between the straight state and the
state with the circle of the same side or of the other one.

## Main results

* `FurtherTheory.exists_isSpannedWithMinimalSeams_circle`: the surfaces on one side.
* `FurtherTheory.exists_isSpannedWithMinimalSeams_slidesTo`: those from one side to the other.
-/

noncomputable section

namespace FurtherTheory

open BarNatan Diagram Diagram.PD _root_.ClarkMorrisonWalker _root_.ClarkMorrisonWalker.Triangle
  DisorientedSurface Function Sum

section General

variable {R : Type} [CommRing R] {ω : Rˣ} {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L L' : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}
  {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
  {a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}

/-- The circles of a state of the composite diagram. -/
abbrev stateCircles (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
    (L : OrientedTangleDiagram s₀) (T : ∀ j, OrientedTangleDiagram (ss j)) {m : ℕ}
    (J : D.PieceRegion (withActive L T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
    (hJ : D.IsRegionGluing (withActive L T) J)
    (a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool) : Type :=
  ((D.composite (withActive L T) J ν hJ).toCode.1.disorientedSmoothing
    (D.composite (withActive L T) J ν hJ).toCode.2 a).EndCycle

/-- Two states that a surface with minimal seams joins have as many circles, if none is in the
hole. -/
theorem natCard_stateCircles_eq (hL : IsEmpty (L.smoothing (holeState L T a)).Loop)
    (hL' : IsEmpty (L'.smoothing (holeState L' T a')).Loop)
    {y : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
      stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a'}
    (hy : IsSpannedWithMinimalSeams D T J ν hJ J' ν' hJ' a a' y) :
    Nat.card (stateCircles D L T J ν hJ a) = Nat.card (stateCircles D L' T J' ν' hJ' a') := by
  obtain ⟨-, mate, ⟨-, hm, hχ⟩, -⟩ := hy
  exact Nat.card_congr ((connects_actSurface hm hL hL').cycleEquiv hχ)

/-- States that differ at two crossings in the hole only have numbers of circles of one parity. -/
theorem even_natCard_stateCircles_add
    {a a' : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
    (hout : AgreesOutside L L T a a') {i j : Fin L.numCrossings} (hij : i ≠ j)
    (h : ∀ k, holeState L T a' k ≠ holeState L T a k ↔ k = i ∨ k = j) :
    Even (Nat.card (stateCircles D L T J ν hJ a) + Nat.card (stateCircles D L T J ν hJ a')) := by
  have inj : ∀ {x y}, (holeCrossing L T).symm x = (holeCrossing L T).symm y ↔ x = y :=
    (holeCrossing L T).symm.apply_eq_iff_eq
  refine even_natCard_endCycle_add (i := (holeCrossing L T).symm (inl i))
    (j := (holeCrossing L T).symm (inl j)) _ (fun e => hij (inl.inj (inj.1 e))) fun k => ?_
  obtain ⟨k | y, rfl⟩ := (holeCrossing L T).symm.surjective k
  · exact (h k).trans (or_congr (inj.trans inl.inj_iff).symm (inj.trans inl.inj_iff).symm)
  · exact iff_of_false (not_not.2 (hout y).symm) fun e =>
      e.elim (fun e => nomatch inj.1 e) fun e => nomatch inj.1 e

/-- Minimal curves in the hole give surfaces with minimal seams in both directions. -/
theorem exists_isSpannedWithMinimalSeams_both {mate : HoleMark L L' → HoleMark L L'}
    (C : TurningCurves L L' (holeState L T a) (holeState L' T a') mate) (hC : C.IsMinimal)
    (h0 : L.arcs.loops = 0) (h0' : L'.arcs.loops = 0) (hout : AgreesOutside L L' T a a')
    (hc : Nat.card (L.smoothing (holeState L T a)).Loop +
      Nat.card (L'.smoothing (holeState L' T a')).Loop ≤ 1)
    (heven : Even (Nat.card (stateCircles D L T J ν hJ a) +
      Nat.card (stateCircles D L' T J' ν' hJ' a'))) :
    (∃ y : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
        stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a',
      IsSpannedWithMinimalSeams D T J ν hJ J' ν' hJ' a a' y) ∧
      ∃ y : stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a' ⟶
        stateObject R ω (D.composite (withActive L T) J ν hJ) a,
      IsSpannedWithMinimalSeams D T J' ν' hJ' J ν hJ a' a y :=
  ⟨exists_isSpannedWithMinimalSeams_of_even ω C hC h0 h0' hout hc heven,
    exists_isSpannedWithMinimalSeams_of_even ω C.reverse hC.reverse h0' h0
      (fun y => (hout y).symm) (add_comm _ (Nat.card _) ▸ hc) (add_comm _ (Nat.card _) ▸ heven)⟩

end General

section Move

variable {R : Type} [CommRing R] {ω : Rˣ} {d : ℕ} {h : Equiv.Perm (Fin 3)} {a b c : Bool}
  {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) []}
  {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive (moveSide h a b c false).1 T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive (moveSide h a b c false).1 T))) ≃
    D.SeamLoop (withActive (moveSide h a b c false).1 T)}
  {hJ : D.IsRegionGluing (withActive (moveSide h a b c false).1 T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive (moveSide h a b c true).1 T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive (moveSide h a b c true).1 T))) ≃
    D.SeamLoop (withActive (moveSide h a b c true).1 T)}
  {hJ' : D.IsRegionGluing (withActive (moveSide h a b c true).1 T) J'}

theorem add_one_ne_add_two : ∀ k : Fin 3, k + 1 ≠ k + 2 := by
  decide

/-- The straight state and the state with the circle differ at two crossings. -/
theorem triangleCircle_ne_straightState (h : Equiv.Perm (Fin 3)) (k : Fin 3) :
    triangleCircle (heights h) k ≠ straightState h k ↔ k = apex h + 1 ∨ k = apex h + 2 := by
  revert h k
  decide +kernel

variable (h a b c) in
theorem card_loop_straight_add_le (i : Bool) {u : (moveSide h a b c false).1.State}
    (hu : u = straightState h) (w : (moveSide h a b c i).1.State) :
    Nat.card ((moveSide h a b c false).1.smoothing u).Loop +
      Nat.card ((moveSide h a b c i).1.smoothing w).Loop ≤ 1 := by
  have := isEmpty_loop_of_isRetractState h a b c (.inr hu)
  have := card_loop_moveSide_le h a b c i w
  rwa [Nat.card_of_isEmpty, zero_add]

/-- On one side there are surfaces with minimal seams between the straight state and the state with
the circle. -/
theorem exists_isSpannedWithMinimalSeams_circle {u w}
    (hout : AgreesOutside (moveSide h a b c false).1 (moveSide h a b c false).1 T u w)
    (hu : holeState _ T u = straightState h) (hw : holeState _ T w = triangleCircle (heights h)) :
    (∃ y : stateObject R ω (D.composite (withActive _ T) J ν hJ) u ⟶
        stateObject R ω (D.composite (withActive _ T) J ν hJ) w,
      IsSpannedWithMinimalSeams D T J ν hJ J ν hJ u w y) ∧
      ∃ y : stateObject R ω (D.composite (withActive _ T) J ν hJ) w ⟶
        stateObject R ω (D.composite (withActive _ T) J ν hJ) u,
      IsSpannedWithMinimalSeams D T J ν hJ J ν hJ w u y := by
  obtain ⟨mate, C, hC⟩ := exists_isMinimal_circle false hu (congrFun hw)
  exact exists_isSpannedWithMinimalSeams_both C hC rfl rfl hout
    (card_loop_straight_add_le h a b c false hu _)
    (even_natCard_stateCircles_add hout (i := (apex h + 1 : Fin 3)) (j := (apex h + 2 : Fin 3))
      (add_one_ne_add_two _) fun k => by rw [hu, hw]; exact triangleCircle_ne_straightState h k)

/-- From one side to the other there are surfaces with minimal seams between the straight state and
the state with the circle. -/
theorem exists_isSpannedWithMinimalSeams_otherCircle {u w}
    (hout : AgreesOutside (moveSide h a b c false).1 (moveSide h a b c true).1 T u w)
    (hu : holeState _ T u = straightState h) (hw : holeState _ T w = triangleCircle (heights h)) :
    (∃ y : stateObject R ω (D.composite (withActive _ T) J ν hJ) u ⟶
        stateObject R ω (D.composite (withActive _ T) J' ν' hJ') w,
      IsSpannedWithMinimalSeams D T J ν hJ J' ν' hJ' u w y) ∧
      ∃ y : stateObject R ω (D.composite (withActive _ T) J' ν' hJ') w ⟶
        stateObject R ω (D.composite (withActive _ T) J ν hJ) u,
      IsSpannedWithMinimalSeams D T J' ν' hJ' J ν hJ w u y := by
  obtain ⟨mate, C, hC⟩ := exists_isMinimal_circle true hu (congrFun hw)
  refine exists_isSpannedWithMinimalSeams_both C hC rfl rfl hout
    (card_loop_straight_add_le h a b c true hu _) ?_
  let v := joinState (moveSide h a b c true).1 T (straightState h) (outsideState _ T u)
  have hv : holeState _ T v = straightState h := holeState_joinState
  have hv' : holeState _ T v = slideState h (holeState _ T u) := by
    rw [hv, hu, (slideState_slideState h (straightState h)).2.2]
  obtain ⟨y, hy⟩ := exists_isSpannedWithMinimalSeams_slide (R := R) (ω := ω) (J := J) (ν := ν)
    (hJ := hJ) (J' := J') (ν' := ν') (hJ' := hJ') (congrFun outsideState_joinState.symm)
    (.inr hu) hv'
  have hp := showsSamePicture_slideState a b c (.inr hu)
  rw [← hv'] at hp
  rw [natCard_stateCircles_eq hp.2.1 hp.2.2 hy]
  exact even_natCard_stateCircles_add (fun y => (congrFun outsideState_joinState y).trans (hout y))
    (i := (apex h + 1 : Fin 3)) (j := (apex h + 2 : Fin 3)) (add_one_ne_add_two _) fun k => by
      rw [hv, hw]; exact triangleCircle_ne_straightState h k

/-- **From one side of a third move to the other there are surfaces with minimal seams** between a
state of the retract and a state into which it is included, in both directions, if the two agree
outside. -/
theorem exists_isSpannedWithMinimalSeams_slidesTo {u w}
    (hout : AgreesOutside (moveSide h a b c false).1 (moveSide h a b c true).1 T u w)
    (hu : IsRetractState h (holeState _ T u))
    (hw : SlidesTo h (holeState _ T u) (holeState _ T w)) :
    (∃ y : stateObject R ω (D.composite (withActive _ T) J ν hJ) u ⟶
        stateObject R ω (D.composite (withActive _ T) J' ν' hJ') w,
      IsSpannedWithMinimalSeams D T J ν hJ J' ν' hJ' u w y) ∧
      ∃ y : stateObject R ω (D.composite (withActive _ T) J' ν' hJ') w ⟶
        stateObject R ω (D.composite (withActive _ T) J ν hJ) u,
      IsSpannedWithMinimalSeams D T J' ν' hJ' J ν hJ w u y := by
  rcases hw with hw | ⟨hu, hw⟩
  · exact exists_isSpannedWithMinimalSeams_samePicture hout
      (hw ▸ showsSamePicture_slideState a b c hu)
  · exact exists_isSpannedWithMinimalSeams_otherCircle hout hu hw

end Move

end FurtherTheory
