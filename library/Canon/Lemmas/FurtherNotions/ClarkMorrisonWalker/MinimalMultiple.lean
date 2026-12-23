/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.MinimalSeams

/-!
# Multiples of the disorientation cylinder with minimal seams

Between two states of the two sides of a third Reidemeister move that show one picture stands one
morphism `1`, whose multiples are the morphisms `p · 1` of Corollary A.5 of Clark, Morrison and
Walker.

## Main results

* `ClarkMorrisonWalker.existsUnique_isMinimalMultiple_iff`: existence and uniqueness.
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

/-- **The multiples of the disorientation cylinder with minimal seams.** Between two states of the
sides of a third move stands one morphism `y` whose multiples `k • y` they are, if and only if the
states agree outside the hole and show one picture in it. -/
theorem existsUnique_isMinimalMultiple_iff {v w} :
    (∃! y : stateObject R ω (D.composite (withActive (moveSide h a b c false).1 T) J ν hJ) v ⟶
        stateObject R ω (D.composite (withActive (moveSide h a b c true).1 T) J' ν' hJ') w,
      ∀ k x, IsMinimalMultiple D T J ν hJ J' ν' hJ' k v w x ↔ x = k • y) ↔
      AgreesOutside (moveSide h a b c false).1 (moveSide h a b c true).1 T v w ∧
        ShowsSamePicture (moveSide h a b c false).1 (moveSide h a b c true).1 (holeState _ T v)
          (holeState _ T w) := by
  constructor
  · rintro ⟨y, hy, -⟩
    obtain ⟨y', hy', -⟩ := (hy 1 (1 • y)).2 rfl
    exact ⟨hy'.1, hy'.2.1⟩
  · intro hvw
    obtain ⟨y, hy, hu⟩ := (existsUnique_isSeamSurface_iff (R := R) (ω := ω) (J := J) (ν := ν)
      (hJ := hJ) (J' := J') (ν' := ν') (hJ' := hJ')).2 hvw
    refine ⟨y, fun k x => ⟨?_, fun hx => ⟨y, hy, hx⟩⟩, fun y' hy' => ?_⟩
    · rintro ⟨y', hy', rfl⟩
      rw [hu y' hy']
    · obtain ⟨y'', h1, h2⟩ := (hy' 1 y').2 (one_smul R y').symm
      rw [h2, hu y'' h1, one_smul]

end ClarkMorrisonWalker
