/-
The signs of the crossings in the movie of an annulus.
-/
import Canon.Bridge.Proofs.KhRTwo.SaddledDiagram
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CableComparison
import Canon.Lemmas.FoamCategories.Kirby.Normalisation.Writhe

/-!
# Signs in the movie of an annulus

The two parallels that an annulus adds to a cable run in opposite directions, so they do not change
the writhe, and saddles do not change the signs of the crossings.

## Main results

* `FoamCat.CableSetting.writhe_code`: the writhe of a drawn cable.
* `FoamCat.CableSetting.writhe_addPair`: the writhe of a cable with two parallels more.
* `FoamCat.numPositive_saddle`, `FoamCat.numNegative_saddle`: the crossings after a saddle.
-/

open Canon (LinkDiagram)
open Canon.LinkHomology FoamCat.KirbyColour

namespace FoamCat

section

variable {r : ℕ} {T : FramedTangle r [] []} (S : CableSetting T) {m : Fin r → ℕ}

/-- **The writhe of a drawn cable** does not depend on the places of the parallels. -/
theorem CableSetting.writhe_code {x : Parallel m → ℝ} (hx : ArePlaces x) :
    ((S.code hx).numPositive : ℤ) - (S.code hx).numNegative = cableWrithe T.layers m := by
  rw [S.strands.numPositive_placedCable S.isProjectionOf S.isFamilyGrid S.isRibbon S.width_le hx
      (X := S.cable hx) (Fintype.equivFin (Parallel m)).symm fun _ _ => rfl,
    S.strands.numNegative_placedCable S.isProjectionOf S.isFamilyGrid S.isRibbon S.width_le hx
      (X := S.cable hx) (Fintype.equivFin (Parallel m)).symm fun _ _ => rfl, ← crossingSum_eq_sub]
  exact crossingSum_cabledLayers fun s σ hs => by simp [segmentBase, hs]

/-- **Two parallels more**, of opposite directions, do not change the writhe of a drawn cable. -/
theorem CableSetting.writhe_addPair {i : Fin r} {x : Parallel (addPair m i) → ℝ}
    (hx : ArePlaces x) {y : Parallel m → ℝ} (hy : ArePlaces y) :
    ((S.code hx).numPositive : ℤ) - (S.code hx).numNegative =
      (S.code hy).numPositive - (S.code hy).numNegative := by
  rw [S.writhe_code hx, S.writhe_code hy]
  refine cableWrithe_congr _ fun l => ?_
  by_cases h : l = i
  · subst h
    simp [addPair, parity_simps]
  · simp [addPair, h]

end

variable {Z W : Canon.DrawnDiagram} {C : LinkDiagram} {b : C.SaddleBand}
  (pre : Z.diagram.Relabelling C) (post : (C.saddle b).Relabelling W.diagram)
include pre post

/-- A saddle keeps the number of positive crossings. -/
theorem numPositive_saddle : W.diagram.numPositive = Z.diagram.numPositive :=
  (numPositive_eq_of_relabelling post).trans
    (numPositive_eq_of_relabelling pre : C.numPositive = _)

/-- A saddle keeps the number of negative crossings. -/
theorem numNegative_saddle : W.diagram.numNegative = Z.diagram.numNegative :=
  (numNegative_eq_of_relabelling post).trans
    (numNegative_eq_of_relabelling pre : C.numNegative = _)

end FoamCat
