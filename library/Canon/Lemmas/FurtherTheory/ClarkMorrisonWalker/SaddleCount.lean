/-
The Euler characteristic of the surface of an interaction with a saddle or a circle in its hole.
-/
import Canon.Lemmas.Combinatorics.CycleCount
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ActSpherical
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.HoleCount
import Canon.Lemmas.Khovanov.PlanarCube

/-!
# Surfaces of interactions with a saddle or a circle in the hole

If the curves in the hole of an interaction turn back below and above in two ways that differ by a
saddle, the surface has Euler characteristic at least minus one.  With discs on the circles of its
ends it is even, and each component but that on a circle in the hole meets both ends.  So the
Euler characteristic is zero if the numbers of circles at the two ends have one parity.

## Main results

* `FurtherTheory.neg_one_le_eulerChar_actSurface`, `FurtherTheory.eulerChar_actSurface_eq_zero`.
* `FurtherTheory.exists_isSpannedWithMinimalSeams_of_even`: minimal curves in the hole give a
  surface with minimal seams.
-/

noncomputable section

namespace FurtherTheory

open BarNatan Diagram Diagram.PD _root_.ClarkMorrisonWalker DisorientedSurface Function
  OutsideEntries Relation Sum

/-- One more pair joins at most two classes. -/
theorem natCard_quot_le_add_one {α : Type*} [Finite α] {r r' : α → α → Prop} (x y : α)
    (h : ∀ u v, r' u v → (EqvGen.setoid r).glue x y u v) :
    Nat.card (Quot r) ≤ Nat.card (Quot r') + 1 := by
  have h₁ := Nat.card_le_card_of_surjective (β := Quot r) (fun q : Quotient (EqvGen.setoid r) =>
    Quotient.lift (Quot.mk r) (fun _ _ => Quot.eqvGen_sound) q) fun q =>
      q.exists_rep.imp' (Quotient.mk _) fun _ h => h
  have h₂ := Nat.card_le_card_of_surjective (α := Quot r') (fun q => Quot.lift (Quotient.mk
    ((EqvGen.setoid r).glue x y)) (fun u v huv => Quotient.sound (h u v huv)) q) fun q =>
      q.exists_rep.imp' (Quot.mk _) fun _ h => h
  exact h₁.trans ((Setoid.natCard_quotient_le_glue_add_one _ x y).trans (Nat.add_le_add_right h₂ 1))

/-- One crossing smoothed in the other way changes the parity of the number of circles. -/
theorem odd_card_circle_add (P : PD) (s : P.State) (c : P.Crossing) :
    Odd (Fintype.card (P.Circle s) + Fintype.card (P.Circle (update s c (!s c)))) := by
  have key : ∀ s : P.State, s c = false →
      Odd (Fintype.card (P.Circle s) + Fintype.card (P.Circle (update s c true))) := fun s hs => by
    rcases KhovanovB.PlanarCube.card_circle_update P.isPlanar s c hs with ⟨-, h⟩ | ⟨-, h⟩
    · exact ⟨Fintype.card (P.Circle (update s c true)), by omega⟩
    · exact ⟨Fintype.card (P.Circle s), by omega⟩
  cases hs : s c
  · exact key s hs
  · have := key (update s c false) (update_self ..)
    rwa [update_idem, ← hs, update_eq_self, add_comm] at this

/-- States that differ at two crossings have numbers of circles of one parity. -/
theorem even_natCard_endCycle_add {P : PD} (o : P.Orientation) {s s' : P.State} {i j : P.Crossing}
    (hij : i ≠ j) (h : ∀ k, s' k ≠ s k ↔ k = i ∨ k = j) :
    Even (Nat.card (P.disorientedSmoothing o s).EndCycle +
      Nat.card (P.disorientedSmoothing o s').EndCycle) := by
  obtain rfl : s' = update (update s i (!s i)) j (!update s i (!s i) j) := by
    funext k
    by_cases hj : k = j
    · subst hj
      rw [update_self, update_of_ne hij.symm]
      exact Bool.eq_not_of_ne ((h k).2 (.inr rfl))
    · rw [update_of_ne hj]
      by_cases hi : k = i
      · subst hi
        rw [update_self]
        exact Bool.eq_not_of_ne ((h k).2 (.inl rfl))
      · rw [update_of_ne hi]
        exact not_not.1 fun hk => ((h k).1 hk).elim hi hj
  rw [natCard_endCycle, natCard_endCycle]
  obtain ⟨x, hx⟩ := odd_card_circle_add P s i
  obtain ⟨y, hy⟩ := odd_card_circle_add P (update s i (!s i)) j
  exact ⟨x + y + 1 - Fintype.card (P.Circle (update s i (!s i))), by omega⟩

section Act

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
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
  {mate : HoleMark L L' → HoleMark L L'}

/-- A saddle in the hole joins at most two curves outside. -/
theorem natCard_outerStep_le {τ τ' : Fin s₀.length → Fin s₀.length} (h : IsSaddle τ τ')
    (b : (Σ j, Fin (T j).numCrossings) → Bool) {r : OuterPoint s₀ T → OuterPoint s₀ T → Prop}
    (hr : ∀ u v, r u v → OuterStep D τ b u v ∨ OuterStep D τ' b u v) :
    Nat.card (Quot (OuterStep D τ b)) ≤ Nat.card (Quot r) + 1 := by
  obtain ⟨p, q, h⟩ := h
  let e : Fin s₀.length → OuterPoint s₀ T := fun x => inl (inr ⟨0, x⟩)
  have turn : ∀ {x y}, x = y ∨ x = τ y → EqvGen (OuterStep D τ b) (e x) (e y) := by
    rintro x y (rfl | rfl)
    exacts [.refl _, .symm _ _ (.rel _ _ (.inr rfl))]
  refine natCard_quot_le_add_one (e p) (e q) fun u v huv => ?_
  rcases hr u v huv with huv | rfl | rfl
  · exact .inl (.rel _ _ huv)
  · exact .inl (.rel _ _ (.inl rfl))
  · rcases u with (x | ⟨j, x⟩) | ⟨j, (x | ⟨c, x⟩)⟩
    · exact x.elim0
    · cases j using Fin.cases with
      | zero =>
        rcases h x with hx | ⟨hx, hx'⟩ | ⟨hx, hx'⟩
        · exact .inl (.rel _ _ (.inr (congrArg e hx.symm)))
        · exact .inr (.inl ⟨turn hx, (turn hx').symm⟩)
        · exact .inr (.inr ⟨turn hx, (turn hx').symm⟩)
      | succ j => exact .inl (.rel _ _ (.inr rfl))
    · exact .inl (.rel _ _ (.inr rfl))
    · exact .inl (.rel _ _ (.inr rfl))

/-- **With minimal curves in the hole the Euler characteristic is at least minus one.** -/
theorem neg_one_le_eulerChar_actSurface
    (C : TurningCurves L L' (holeState L T a) (holeState L' T a') mate) (hC : C.IsMinimal)
    (h0 : L.arcs.loops = 0) (h0' : L'.arcs.loops = 0) (hout : AgreesOutside L L' T a a')
    (hm : IsSeamPairing (stateMate (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a')))) :
    -1 ≤ (stateSurface hm (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)).eulerChar := by
  rcases hC with ⟨C, rfl⟩ | ⟨h, h', hc⟩
  · exact (zero_le_eulerChar_actSurface C h0 h0' hout hm).trans' (by decide)
  have h₁ := le_eulerChar_actSurface C h0 h0' hout hm fun _ => rfl
  have h₂ := natCard_outerStep_le (D := D) h (fun y => a ((holeCrossing L T).symm (inr y)))
    (r := fun u v => OuterStep D C.turn _ u v ∨ OuterStep D C.turn' _ u v) fun _ _ => id
  have h₃ := natCard_outerStep_le (D := D) h' (fun y => a ((holeCrossing L T).symm (inr y)))
    (r := fun u v => OuterStep D C.turn _ u v ∨ OuterStep D C.turn' _ u v) fun _ _ => Or.symm
  omega

/-- **The Euler characteristic is zero by parity**: it is if it is at least minus one, at most one
circle lies in the hole and the numbers of circles at the ends have one parity. -/
theorem eulerChar_actSurface_eq_zero
    (hm : IsSeamPairing (stateMate (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a'))))
    (hχ : -1 ≤ (stateSurface hm (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)).eulerChar)
    (hc : Nat.card (L.smoothing (holeState L T a)).Loop +
      Nat.card (L'.smoothing (holeState L' T a')).Loop ≤ 1)
    (heven : Even (Nat.card ((D.composite (withActive L T) J ν hJ).toCode.1.disorientedSmoothing
      (D.composite (withActive L T) J ν hJ).toCode.2 a).EndCycle +
        Nat.card ((D.composite (withActive L' T) J' ν' hJ').toCode.1.disorientedSmoothing
          (D.composite (withActive L' T) J' ν' hJ').toCode.2 a').EndCycle)) :
    (stateSurface hm (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)).eulerChar = 0 := by
  let Y := stateSurface hm (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)
  obtain ⟨f, hf⟩ := exists_mem_range_upperComp_or hm
  obtain ⟨f', hf'⟩ := exists_mem_range_lowerComp_or hm
  have h₁ : Nat.card Y.Component ≤ _ := natCard_le_of_mem_range_or hf
  have h₂ : Nat.card Y.Component ≤ _ := natCard_le_of_mem_range_or hf'
  have h₃ := Y.eulerChar_add_le
  obtain ⟨n, h₄⟩ := even_eulerChar_add
    (exists_markPotential (D.composite (withActive L T) J ν hJ).toCode.1 _ a)
    (exists_markPotential (D.composite (withActive L' T) J' ν' hJ').toCode.1 _ a') Y
  obtain ⟨k, h₅⟩ := heven
  show Y.eulerChar = 0
  have h₆ : -1 ≤ Y.eulerChar := hχ
  omega

/-- **Seams in the hole with minimal curves give a surface with minimal seams**, if at most one
circle lies in the hole and the numbers of circles at the ends have one parity. -/
theorem exists_isSpannedWithMinimalSeams_of_even {R : Type} [CommRing R] (ω : Rˣ)
    (C : TurningCurves L L' (holeState L T a) (holeState L' T a') mate) (hC : C.IsMinimal)
    (h0 : L.arcs.loops = 0) (h0' : L'.arcs.loops = 0) (hout : AgreesOutside L L' T a a')
    (hc : Nat.card (L.smoothing (holeState L T a)).Loop +
      Nat.card (L'.smoothing (holeState L' T a')).Loop ≤ 1)
    (heven : Even (Nat.card ((D.composite (withActive L T) J ν hJ).toCode.1.disorientedSmoothing
      (D.composite (withActive L T) J ν hJ).toCode.2 a).EndCycle +
        Nat.card ((D.composite (withActive L' T) J' ν' hJ').toCode.1.disorientedSmoothing
          (D.composite (withActive L' T) J' ν' hJ').toCode.2 a').EndCycle)) :
    ∃ y : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
        stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a',
      IsSpannedWithMinimalSeams D T J ν hJ J' ν' hJ' a a' y := by
  have hm := isSeamPairing_actMate (J := J) (ν := ν) (hJ := hJ) (J' := J') (ν' := ν') (hJ' := hJ')
    hout C.stays fun n hn => ⟨C.mate_mate n hn, C.enters_mate n hn⟩
  have hχ := eulerChar_actSurface_eq_zero hm
    (neg_one_le_eulerChar_actSurface C hC h0 h0' hout hm) hc heven
  exact ⟨_, hout, mate, ⟨C.stays, hm, hχ⟩, hm, rfl⟩

end Act

end FurtherTheory
