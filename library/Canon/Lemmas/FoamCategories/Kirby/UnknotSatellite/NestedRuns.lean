/-
Dots on the strands between nested cups and nested caps.
-/
import Canon.Lemmas.FoamCategories.Kirby.UnknotSatellite.NestedCircles
import Canon.Lemmas.FoamCategories.Kirby.UnknotSatellite.TowerRuns

/-!
# Dots on nested circles

The tower of `n` nested circles has a stage of straight strands in the middle.  Dots on strands of
different circles, at most one on each, do not vanish.

## Main definitions

* `FoamCat.nestedTower`: the tower of nested circles.

## Main results

* `FoamCat.StrandsRun.exists_comp_nestedTower_ne_zero`: the dots do not vanish.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

/-- The tower of `n` nested circles, with a shift in the middle. -/
def nestedTower (n : ℕ) (q : ℤ) : List TowerStage :=
  [(0, 0, []), (0, 0, nestedCups n), (0, q, []), (0, 0, nestedCaps n), (0, 0, [])]

variable {k : Type} [Field k]

/-- **Dots on different nested circles** do not vanish. -/
theorem StrandsRun.exists_comp_nestedTower_ne_zero {n : ℕ} {L : List (Fin (2 * n))} {q q' : ℤ}
    {G : strandsArrow k (2 * n) 0 q ⟶ strandsArrow k (2 * n) 0 q'} (h : StrandsRun L G)
    (hL : L.Pairwise fun i j : Fin (2 * n) => j ≠ i ∧ (i : ℕ) + j + 1 ≠ 2 * n)
    {S S' : List TowerStage} (eS : S = nestedTower n q) {hS : towerAfter 0 S = 0}
    {hS' : towerAfter 0 S' = 0} {g : towerArrow k 0 S hS ⟶ towerArrow k 0 S' hS'}
    (hg : IsLift (B := [(0, q, [])]) (B' := [(0, q', [])]) (hB := rfl) (hB' := rfl) 2 G g) :
    ∃ u : komArrow (summandKom 0 (ShiftedDotted.emptyShifted k (q + n))) ⟶
      towerArrow k 0 S hS, u ≫ g ≠ 0 := by
  have hpre : towerAfter 0 [(0, 0, []), (0, 0, nestedCups n)] = 2 * n := (fits_nestedCups n).2
  have hpost : towerAfter (2 * n) [(0, 0, nestedCaps n), (0, 0, [])] = 0 := (fits_nestedCaps n).2
  obtain ⟨α⟩ := nonempty_planarTowerIso (k := k) (isPlanarWord_nestedCups n) hpre
    (by simp [stagesWord, TowerStage.word]) rfl rfl
  obtain ⟨γ⟩ := nonempty_planarTowerIso (k := k) (isPlanarWord_nestedCaps n) hpost
    (by simp [stagesWord, TowerStage.word]) rfl rfl
  refine h.exists_comp_lift_ne_zero hpre hpost (Y := planarObj k (isPlanarWord_nestedCups n) 0) α γ
    (List.pairwise_map.2 (hL.imp fun hij e => ?_)) ?_ eS hg
  · exact (seamLoop_nested_eq e).elim hij.1 hij.2
  · exact congrArg₂ (· + ·) (add_zero q).symm
      (congrArg Nat.cast (loopCount_stackObj_nested (k := k) n q 0).symm)

end FoamCat

end
