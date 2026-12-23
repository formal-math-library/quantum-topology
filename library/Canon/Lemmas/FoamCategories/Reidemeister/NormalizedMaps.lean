/-
Maps of moves that are one piece of discs between the oriented resolutions.
-/
import Canon.FoamCategories.Lasagna.MoveMaps

/-!
# Normalised maps

Between the resolutions that are oriented inside the disc, the map of a Reidemeister move or the
map back is a single piece of discs.  Which of the two it is depends, for a first move, on the sign
of the curl.

## Main definitions

* `FoamCat.IsNormalized`: a chain map that is one piece of discs there.
* `FoamCat.IsMoveKind`: the numbers of strands and crossings of the three moves.
* `FoamCat.IsPlainDirection`: the direction in which the map of a move is normalised.

## Main results

* `FoamCat.isNormalized_of_isLocalMapWith`: a piece of discs normalises a map.
-/

open GlFoam

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' : DrawnDiagram} {d : ℤ}

/-- Between the resolutions that are oriented inside the disc the map is a single piece of discs
with coefficient one and no dots. -/
def IsNormalized (U : Set (ℝ × ℝ)) (m : ℕ) (through : Prop)
    (f : GradedChainMap N D D' d) : Prop :=
  ∃ T : LocalTerm N, T.IsDiscs through ∧ ∀ (r : D.State) (r' : D'.State),
    (∀ i, innerState D m r i = 0) → (∀ i, innerState D' m r' i = 0) → SameOuter D D' m r r' →
      ∃ W : FoamBetween (D.resolution r) (D'.resolution r'),
        T.IsRealizedBy U W ∧ f.component r r' = StateSpace.foamMap N ℤ W

/-- The arcs `a` and the numbers of crossings `k`, `k'` before and after are those of one of the
three Reidemeister moves, in either direction. -/
def IsMoveKind (a k k' : ℕ) : Prop :=
  (a = 1 ∧ k = 1 ∧ k' = 0) ∨ (a = 1 ∧ k = 0 ∧ k' = 1) ∨ (a = 2 ∧ k = 2 ∧ k' = 0) ∨
    (a = 2 ∧ k = 0 ∧ k' = 2) ∨ (a = 3 ∧ k = 3 ∧ k' = 3)

/-- Going from `D` to `D'` the plain foam is the map of the move: always for a second or third
move, and for a first one when a positive curl is made or a negative one removed. -/
def IsPlainDirection (D D' : DrawnDiagram) (m a k : ℕ) : Prop :=
  a = 1 → (k = 0 ∧ ∀ c : Fin D'.numCrossings, m ≤ (c : ℕ) → D'.IsPositive c) ∨
    (k = 1 ∧ ∀ c : Fin D.numCrossings, m ≤ (c : ℕ) → ¬D.IsPositive c)

/-- A map made of pieces that is one piece of discs between the choices oriented inside is
normalised. -/
theorem isNormalized_of_isLocalMapWith {U : Set (ℝ × ℝ)} {m : ℕ} {through : Prop}
    {terms : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} {f : GradedChainMap N D D' d}
    (hf : IsLocalMapWith U m terms f) {T : LocalTerm N} (hT : T.IsDiscs through)
    (h : terms 0 0 = [T]) : IsNormalized U m through f := by
  refine ⟨T, hT, fun r r' hr hr' hs => ?_⟩
  have hf := (hf r r').2 hs
  rw [show innerState D m r = 0 from funext hr, show innerState D' m r' = 0 from funext hr', h]
    at hf
  obtain ⟨W, hW, hfW⟩ := hf
  refine ⟨W ⟨0, Nat.one_pos⟩, hW ⟨0, Nat.one_pos⟩, hfW.trans ?_⟩
  refine (Fin.sum_univ_one fun k : Fin 1 => ([T].get k).coeff •
    StateSpace.foamMap N ℤ (W k)).trans ?_
  show T.coeff • _ = _
  rw [hT.1, one_smul]
  rfl

end FoamCat
