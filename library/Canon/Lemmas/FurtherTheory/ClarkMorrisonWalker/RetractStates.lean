/-
The states of the two sides of a third Reidemeister move that simplifying cancels or keeps.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.HoleCount
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.TriangleCurves

/-!
# The states of the retract

Simplifying a side of a third move cancels three states in a row, with the one that has the small
circle in the middle, and keeps the others.  Each of these shows the same picture as the state to
which it slides.

## Main definitions and results

* `ClarkMorrisonWalker.Triangle.cancelledState`: the three states that simplifying cancels.
* `ClarkMorrisonWalker.Triangle.showsSamePicture_slideState`: the slide keeps the picture.
* `ClarkMorrisonWalker.exists_isSpannedWithMinimalSeams_samePicture`: the surfaces between states
  with one picture.
-/

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan CategoryTheory Function Sum
open BarNatan.OrientedTangleDiagram (triangle triangle')

namespace Triangle

variable (h : Equiv.Perm (Fin 3))

/-- The states that simplifying cancels, in order of height: the one with the circle is in the
middle. -/
def cancelledState (i : Fin 3) : Fin 3 → Bool :=
  if i = 1 then triangleCircle (heights h)
  else fun k => if k = apex h then triangleCircle (heights h) k else decide (i = 2)

/-- The cancelled states are those not of the retract. -/
theorem isRetractState_iff (v : Fin 3 → Bool) :
    IsRetractState h v ↔ ∀ i, cancelledState h i ≠ v := by
  revert h v
  decide +kernel

theorem cancelledState_injective : Function.Injective (cancelledState h) := by
  revert h
  decide +kernel

/-- The edges of the cube between cancelled states and from them to the straight state. -/
theorem edge_cancelledState (i j : Fin 3) :
    ((∃ k, cancelledState h i k = false ∧
      cancelledState h j = update (cancelledState h i) k true) → j.val = i.val + 1) ∧
    ((∃ k, cancelledState h i k = false ∧ straightState h = update (cancelledState h i) k true) →
      i = 0) ∧
    ((∃ k, straightState h k = false ∧ cancelledState h i = update (straightState h) k true) →
      i = 2) ∧
    (∃ k, cancelledState h 1 k = true ∧
      cancelledState h 0 = update (cancelledState h 1) k false) ∧
    ∃ k, cancelledState h 1 k = false ∧
      cancelledState h 2 = update (cancelledState h 1) k true := by
  revert h i j
  decide +kernel

/-- The slide is an involution that keeps the retract and the straight state. -/
theorem slideState_slideState (v : Fin 3 → Bool) : slideState h (slideState h v) = v ∧
    (IsRetractState h (slideState h v) ↔ IsRetractState h v) ∧
      slideState h (straightState h) = straightState h := by
  revert h v
  decide +kernel

variable (a b c : Bool)

/-- Both pictures of the state with the circle have one, and no picture after a slide has. -/
theorem loop_triangle : Nonempty ((triangle h a b c).smoothing (triangleCircle (heights h))).Loop ∧
    Nonempty ((triangle' h a b c).smoothing (triangleCircle (heights h))).Loop ∧
      ∀ v, IsRetractState h v → IsEmpty ((triangle' h a b c).smoothing (slideState h v)).Loop := by
  have key : ∀ h : Equiv.Perm (Fin 3),
      Fintype.card (triModelL ((TangleDiagram.triangle h).overState
        (triangleCircle (heights h)))).Loop ≠ 0 ∧
      Fintype.card (triModelR ((TangleDiagram.triangle' h).overState
        (triangleCircle (heights h)))).Loop ≠ 0 ∧ ∀ v, IsRetractState h v →
        Fintype.card
          (triModelR ((TangleDiagram.triangle' h).overState (slideState h v))).Loop = 0 := by
    decide +kernel
  have e : ∀ v, Fintype.card ((TangleDiagram.triangle h).smoothing v).Loop =
      Fintype.card (triModelL ((TangleDiagram.triangle h).overState v)).Loop := fun v => by
    rw [(TangleDiagram.triangle h).smoothing_eq_overState v]
    exact (triModelL_isTriModel _).2
  have e' : ∀ v, Fintype.card ((TangleDiagram.triangle' h).smoothing v).Loop =
      Fintype.card (triModelR ((TangleDiagram.triangle' h).overState v)).Loop := fun v => by
    rw [(TangleDiagram.triangle' h).smoothing_eq_overState v]
    exact (triModelR_isTriModel _).2
  exact ⟨Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero ((e _).trans_ne (key h).1)),
    Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero ((e' _).trans_ne (key h).2.1)),
    fun v hv => Fintype.card_eq_zero_iff.1 ((e' _).trans ((key h).2.2 v hv))⟩

variable {h} in
/-- A state of the retract and the state to which it slides show one picture. -/
theorem showsSamePicture_slideState {v : Fin 3 → Bool} (hv : IsRetractState h v) :
    ShowsSamePicture (triangle h a b c) (triangle' h a b c) v (slideState h v) :=
  (picturesMeet_slide h a b c hv (.inl rfl)).resolve_right fun hx => hx.elim
    (fun hl => (isEmpty_loop_of_isRetractState h a b c hv).elim hl.1.some)
    fun hl => ((loop_triangle h a b c).2.2 v hv).elim hl.1.some

end Triangle

open Triangle

section Rule

variable {R : Type} [CommRing R] {ω : Rˣ} {d : ℕ} {ss : Fin d → List Bool} {s₀ : List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L L' : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}

/-- An entry by a rule that is not zero is a multiple, by a coefficient of the rule, of a surface
with minimal seams. -/
theorem exists_of_isRuledMultiple {step : L.State → L'.State → R → Prop}
    {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
    {a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}
    {x : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
      stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a'}
    (hx : IsRuledMultiple D T J ν hJ J' ν' hJ' step a a' x) : x = 0 ∨
      ∃ k y, step (holeState L T a) (holeState L' T a') k ∧
        IsSpannedWithMinimalSeams D T J ν hJ J' ν' hJ' a a' y ∧ x = k • y := by
  rcases hx with ⟨k, y, ⟨hk, hy⟩, hx⟩ | ⟨-, hx⟩
  · exact .inr ⟨k, y, hk, hy, hx⟩
  · exact .inl hx

end Rule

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

/-- **Between states of the two sides with one picture there are surfaces with minimal seams**,
forth and back, whatever is outside. -/
theorem exists_isSpannedWithMinimalSeams_samePicture {u w}
    (hout : AgreesOutside (moveSide h a b c false).1 (moveSide h a b c true).1 T u w)
    (hp : ShowsSamePicture (moveSide h a b c false).1 (moveSide h a b c true).1 (holeState _ T u)
      (holeState _ T w)) :
    (∃ y : stateObject R ω (D.composite (withActive _ T) J ν hJ) u ⟶
        stateObject R ω (D.composite (withActive _ T) J' ν' hJ') w,
      IsSpannedWithMinimalSeams D T J ν hJ J' ν' hJ' u w y) ∧
      ∃ y : stateObject R ω (D.composite (withActive _ T) J' ν' hJ') w ⟶
        stateObject R ω (D.composite (withActive _ T) J ν hJ) u,
      IsSpannedWithMinimalSeams D T J' ν' hJ' J ν hJ w u y := by
  obtain ⟨mate, ⟨C⟩⟩ := FurtherTheory.exists_holeCurves hp
  exact ⟨FurtherTheory.exists_isSpannedWithMinimalSeams ω C hp.2.1 hp.2.2 hout,
    FurtherTheory.exists_isSpannedWithMinimalSeams ω C.reverse hp.2.2 hp.2.1 fun y => (hout y).symm⟩

/-- Between a state of the retract and the state to which it slides there is a surface with minimal
seams. -/
theorem exists_isSpannedWithMinimalSeams_slide {u w}
    (hout : AgreesOutside (moveSide h a b c false).1 (moveSide h a b c true).1 T u w)
    (hu : IsRetractState h (holeState _ T u))
    (hw : holeState _ T w = slideState h (holeState _ T u)) :
    ∃ y : stateObject R ω (D.composite (withActive _ T) J ν hJ) u ⟶
      stateObject R ω (D.composite (withActive _ T) J' ν' hJ') w,
        IsSpannedWithMinimalSeams D T J ν hJ J' ν' hJ' u w y :=
  (exists_isSpannedWithMinimalSeams_samePicture hout
    (hw ▸ showsSamePicture_slideState a b c hu)).1

end ClarkMorrisonWalker
