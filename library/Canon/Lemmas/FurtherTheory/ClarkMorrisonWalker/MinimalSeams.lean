/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ThirdMoveOfCore
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.TriangleSeams

/-!
# The disorientation cylinder with minimal seams

Between two states of the two sides of a third Reidemeister move that show one picture there is
exactly one disorientation cylinder with minimal seams, as in Lemma 2.10 and Corollary A.5 of Clark,
Morrison and Walker.

## Main results

* `ClarkMorrisonWalker.existsUnique_isSeamSurface_iff`: existence and uniqueness.
-/

open BarNatan CategoryTheory

namespace ClarkMorrisonWalker

open Triangle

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

/-- **The disorientation cylinder with minimal seams is unique.** Between two states of the sides of
a third move there is one if and only if the states agree outside the hole and show one picture in
it, and then there is only one. -/
theorem existsUnique_isSeamSurface_iff {v w} :
    (∃! y : stateObject R ω (D.composite (withActive (moveSide h a b c false).1 T) J ν hJ) v ⟶
        stateObject R ω (D.composite (withActive (moveSide h a b c true).1 T) J' ν' hJ') w,
      IsSeamSurface D T J ν hJ J' ν' hJ' v w y) ↔
      AgreesOutside (moveSide h a b c false).1 (moveSide h a b c true).1 T v w ∧
        ShowsSamePicture (moveSide h a b c false).1 (moveSide h a b c true).1 (holeState _ T v)
          (holeState _ T w) := by
  constructor
  · rintro ⟨y, hy, -⟩
    exact ⟨hy.1, hy.2.1⟩
  · rintro ⟨ho, hp⟩
    obtain ⟨y, hy⟩ := (exists_isSeamSurface (R := R) (ω := ω) (J := J) (ν := ν) (hJ := hJ)
      (J' := J') (ν' := ν') (hJ' := hJ') ho hp).1
    refine ⟨y, hy, fun y' hy' => ?_⟩
    exact FurtherTheory.eq_of_isSpanned_moveSide Bool.false_ne_true (.inl hp)
      ⟨(0 : Fin 6), congrFun hp.1 _⟩ (FurtherTheory.isSeamSurface_iff.1 hy').2
        (FurtherTheory.isSeamSurface_iff.1 hy).2

end ClarkMorrisonWalker
