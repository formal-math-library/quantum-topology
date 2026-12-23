/-
Surfaces with minimal seams between states without circles in the hole are isomorphisms.
-/
import Canon.Lemmas.ClarkMorrisonWalker.MoveThreeNormal
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ActConnects
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.Unmarking

/-!
# Slides are isomorphisms

Between two states without circles in the hole a surface with minimal seams consists of cylinders,
so it is an isomorphism.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.IsCylinders.consistsOfAnnuli`: each component of
  cylinders is an annulus.
* `FurtherTheory.isSeamSurface_iff`: the disorientation cylinder is the surface with minimal seams
  that two states with one picture span.
* `FurtherTheory.isCylinders_actSurface`: the surface of an interaction between such states.
* `FurtherTheory.isIso_of_isSpannedWithMinimalSeams`: slides are isomorphisms.
-/

noncomputable section

open BarNatan CategoryTheory ClarkMorrisonWalker Diagram Diagram.PD DisorientedSurface
open FurtherNotions.ClarkMorrisonWalker (ConsistsOfAnnuli)

/-- Cylinders are annuli that lead from the circles of one end to those of the other. -/
theorem ClarkMorrisonWalker.DisorientedSurface.IsCylinders.consistsOfAnnuli
    {S T : DisorientedSmoothing} {Y : DisorientedSurface S T} (h : Y.IsCylinders) :
    ConsistsOfAnnuli Y := fun k =>
  ⟨h.componentEuler_eq_zero k, (h.bijective h.euler).1.existsUnique k,
    (h.bijective h.euler).2.existsUnique k⟩

/-- Annuli have Euler characteristic zero. -/
theorem FurtherNotions.ClarkMorrisonWalker.ConsistsOfAnnuli.eulerChar_eq_zero
    {S T : DisorientedSmoothing} {Y : DisorientedSurface S T} (h : ConsistsOfAnnuli Y) :
    Y.eulerChar = 0 := by
  let _ : Fintype Y.Component := Fintype.ofFinite _
  exact Y.sum_componentEuler.symm.trans (Finset.sum_eq_zero fun k _ => (h k).1)

namespace FurtherTheory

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

/-- Without circles in the hole a surface of an interaction of Euler characteristic zero consists
of cylinders. -/
theorem isCylinders_actSurface {mate : HoleMark L L' → HoleMark L L'}
    (hm : IsSeamPairing (stateMate (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a'))))
    (hL : IsEmpty (L.smoothing (holeState L T a)).Loop)
    (hL' : IsEmpty (L'.smoothing (holeState L' T a')).Loop)
    (hχ : (stateSurface hm (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)).eulerChar = 0) :
    (stateSurface hm (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)).IsCylinders where
  toConnects := connects_actSurface hm hL hL'
  dots _ := rfl
  euler := hχ

/-- **The disorientation cylinder with minimal seams** is the surface with minimal seams that two
states with one picture in the hole span. -/
theorem isSeamSurface_iff {y : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
      stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a'} :
    IsSeamSurface D T J ν hJ J' ν' hJ' a a' y ↔
      ShowsSamePicture L L' (holeState L T a) (holeState L' T a') ∧
        IsSpannedWithMinimalSeams D T J ν hJ J' ν' hJ' a a' y := by
  constructor
  · rintro ⟨ho, hp, mate, hs, hm, hY, rfl⟩
    exact ⟨hp, ho, mate, ⟨hs, hm, hY.eulerChar_eq_zero⟩, hm, rfl⟩
  · rintro ⟨hp, ho, mate, ⟨hs, hm, hχ⟩, -, rfl⟩
    exact ⟨ho, hp, mate, hs, hm, (isCylinders_actSurface hm hp.2.1 hp.2.2 hχ).consistsOfAnnuli, rfl⟩

/-- **A surface with minimal seams between states without circles in the hole is an
isomorphism**. -/
theorem isIso_of_isSpannedWithMinimalSeams
    (hL : IsEmpty (L.smoothing (holeState L T a)).Loop)
    (hL' : IsEmpty (L'.smoothing (holeState L' T a')).Loop)
    {y : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
      stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a'}
    (hy : IsSpannedWithMinimalSeams D T J ν hJ J' ν' hJ' a a' y) : IsIso y := by
  obtain ⟨-, mate, ⟨-, hm, hχ⟩, -, rfl⟩ := hy
  exact (isCylinders_actSurface hm hL hL' hχ).isIso
    (exists_markPotential _ (D.composite (withActive L T) J ν hJ).toCode.2 a)
    (exists_markPotential _ (D.composite (withActive L' T) J' ν' hJ').toCode.2 a')

end FurtherTheory
