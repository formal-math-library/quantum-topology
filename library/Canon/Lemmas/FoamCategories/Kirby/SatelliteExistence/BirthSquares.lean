/-
The births of two turns and the saddles of each other.
-/
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SoloPairs
import Canon.Lemmas.FoamCategories.Kirby.Windows.PairBirth
import Canon.Lemmas.FoamCategories.Kirby.Windows.PairBirths

/-!
# The squares of births

The runs and saddles of two turns make the squares of births that the laws of named pairs need.

## Main results

* `FoamCat.TangleMarking.PairMoves.hasBirthSquares`: the squares hold.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T} {k : Type}
  [Field k] {i j : Fin r} {a c c' : ℕ} {m m₁ m₂ m₃ : Fin r → ℕ}
  {P : GenFamily.TurnPair i j a c c' m m₁ m₂ m₃}

/-- **The squares of births hold** for the maps of two turns. -/
theorem PairMoves.hasBirthSquares (S : M.PairMoves k P) : S.HasBirthSquares :=
  ⟨S.births, S.birth_up_left, S.birth_down_left, S.birth_up_right, S.birth_down_right⟩

/-- **Two turns have maps with the squares of births.** -/
theorem exists_pairMoves_hasBirthSquares (P : GenFamily.TurnPair i j a c c' m m₁ m₂ m₃) :
    ∃ S : M.PairMoves k P, S.HasBirthSquares :=
  (M.nonempty_pairMoves (k := k) P).elim fun S => ⟨S, S.hasBirthSquares⟩

end TangleMarking

end FoamCat

end
