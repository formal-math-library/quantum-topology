/-
The tower of a cable with two parallels more on a part of a component.
-/
import Canon.FoamCategories.Kirby.Satellite

/-!
# Towers of turnbacks

While an annulus between two parallels grows or shrinks, the segments that it has reached carry two
parallels more, which turnbacks join where these segments end.

## Main definitions

* `FoamCat.TangleMarking.turnbackTower`: the tower of such a diagram, in the degrees of satellites.
-/

open Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}

/-- The tower while an annulus between the parallels `a` and `a + 1` of the component `i` grows
or shrinks: the segments in `J` carry two parallels more, and the shift at the marked point is
changed by `δ`. -/
def TangleMarking.turnbackTower (M : TangleMarking T) (t : Fin r → ℤ) (m : Fin r → ℕ)
    (i : Fin r) (J : List (ℕ × ℕ)) (a : ℕ) (δ : ℤ) : List TowerStage :=
  let μ := grownMultiplicity T.layers m J
  M.addShifts (fun j => -t j + if j = i then δ else 0) <| normalizedTower none <|
    blockTower (cabledLayers T.layers μ) fun j => rowWord a (levelWord u T.layers j)
      (belowMultiplicities u T.layers (cableBase m) μ j)
      (aboveMultiplicities u T.layers (cableBase m) μ j)

end FoamCat

end
