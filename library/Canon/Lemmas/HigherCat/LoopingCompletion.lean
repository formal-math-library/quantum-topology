import Canon.HigherCat.DwyerKan
import Canon.HigherCat.LoopGamma
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.LoopingHybrid

/-!
# Loopings and completions

Looping commutes with completion: a Dwyer–Kan equivalence induces Dwyer–Kan equivalences on
iterated loopings, iterated loopings of complete fold Segal spaces are complete, and so the map
that a completion map induces on iterated loopings is again a completion map.

## Main results

* `HigherCat.IsDwyerKanEquivalence.iteratedLoopingMap`: the map induced on `k`-fold loopings by
  a Dwyer–Kan equivalence is a Dwyer–Kan equivalence.
* `HigherCat.IsCompletion.iteratedLoopingMap`: the map induced on `k`-fold loopings by a
  completion map is a completion map.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-- The map induced on `k`-fold loopings by a Dwyer–Kan equivalence is a Dwyer–Kan
equivalence. -/
theorem IsDwyerKanEquivalence.iteratedLoopingMap :
    ∀ (k : ℕ) {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + k)} {f : X ⟶ Y},
      IsDwyerKanEquivalence f → ∀ {x : X.Obj} {y : Y.Obj} (h : objMap f x = y),
        IsDwyerKanEquivalence (iteratedLoopingMap k f h)
  | 0, _, _, _, _, hf, _, _, _ => hf
  | k + 1, _, _, _, _, hf, x, _, h => by
      subst h
      exact IsDwyerKanEquivalence.iteratedLoopingMap k (hf.2 x x) _

/-- The `k`-fold looping of a complete (n+k)-fold Segal space at any object is a complete n-fold
Segal space. -/
theorem IsCompleteNFoldSegal.iteratedLooping (k : ℕ) {n : ℕ}
    {X : NUpleSimplicialSpace.{u} (n + k)} (hX : IsCompleteNFoldSegal X) (x : X.Obj) :
    IsCompleteNFoldSegal (iteratedLooping k X x) := by
  have h := IsHybrid.iteratedLooping k (m := 0)
    ⟨hX.1, hX.2.1, fun i _ => hX.2.2 i, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ x
  exact ⟨h.1, h.2.1, fun i => h.2.2.1 i (by omega)⟩

/-- Looping a completion: if `i : X ⟶ Y` exhibits `Y` as a completion of `X`, then the map that
`i` induces on `k`-fold loopings exhibits the looping of `Y` as a completion of the looping of
`X`. -/
theorem IsCompletion.iteratedLoopingMap (k : ℕ) {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + k)}
    {i : X ⟶ Y} (hi : IsCompletion i) {x : X.Obj} {y : Y.Obj} (h : objMap i x = y) :
    IsCompletion (iteratedLoopingMap k i h) :=
  ⟨IsNFoldSegal.iteratedLooping k hi.1 x, hi.2.1.iteratedLooping k y,
    hi.2.2.iteratedLoopingMap k h⟩

end HigherCat
