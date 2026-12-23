/-
The cable of colours as a straight configuration.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OffSiteTurns

/-!
# Straight cables

## Main results

* `FoamCat.TangleMarking.colourTower_eq_config`: a cable of colours is a configuration.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T)

/-- The cable of colours is a straight configuration. -/
theorem colourTower_eq_config (t : Fin r → ℤ) (m : Fin r → ℕ) (i : Fin r) :
    M.colourTower t m = stateTower T.layers (cableBase m) (segmentBase T.layers m)
      (configPieces u T.layers (cableBase m) (segmentBase T.layers m) fun _ => [])
      (M.levelShift fun c => -t c) := by
  rw [← M.turnTower_colour (α := ⟨i, 0, 0, 0⟩) (β := ⟨i, 0, 0, 0⟩) rfl rfl, turnTower]
  have e : M.turnWords (⟨i, 0, 0, 0⟩ : Turn r) ⟨i, 0, 0, 0⟩ = fun _ => [] := by
    funext Q
    simp [turnWords, turnCap, turnCup]
  have e' : M.turnMultiplicity m (⟨i, 0, 0, 0⟩ : Turn r) ⟨i, 0, 0, 0⟩ =
      segmentBase T.layers m := by
    funext s
    simp [turnMultiplicity, turnExtra]
  rw [e, e']

end FoamCat.TangleMarking

end
