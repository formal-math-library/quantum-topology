/-
The maps of an antiparallel second move read backwards.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.AntiNormal
import Canon.Lemmas.FoamCategories.Lasagna.Sheets.AntiparallelPieces
import Canon.Lemmas.FoamCategories.Reidemeister.DualMaps
import Canon.Lemmas.FoamCategories.Reidemeister.PinchMap

/-!
# The maps of an antiparallel bigon read backwards

The step from the straight strands up to both crossings thick and back down is minus the identity.
Up at one crossing and down to the strands is the same as down at the other, the circle taken out
and the saddle read backwards, which is the normal form of the step up with everything turned over.

* `FloerLinks.AntiSquare.straightDown_comp_straightUp`: up and down again.
* `FloerLinks.StandardAntiBigon.straightDown_comp_riseMap`: the normal form turned over.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.Witness FoamCat LinkPoly.FoamEvaluation

namespace FloerLinks

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- **Up to both thick edges and down again is minus one.** -/
theorem AntiSquare.straightDown_comp_straightUp {E D : DrawnDiagram} {A B : Fin D.numCrossings}
    {l : Bool} {N : ℕ} (S : BigonStraightening E D A B l) (hD : ∀ x, D.colour x = 1)
    (hstep : ∀ (r : E.State) (R : D.State), (∀ d, (R (S.crossing d).1 : ℕ) = r d) →
      (R A : ℕ) = 1 → (R B : ℕ) = 1 →
        IsCycleStep (E.resolution r) (D.resolution R) 2 (D.bigonLoop l true A B) l)
    (hN : 2 ≤ N) (o : Fin E.numCrossings → Fin 2) :
    (AntiSquare.straightDown N S hD hstep o).comp (AntiSquare.straightUp N S hD hstep o) =
      -LinearMap.id := by
  have hk := isCycleStep_straightChoice S hD hstep o
  have hA := val_choice S hD o ![1, 1] 0
  have hB := val_choice S hD o ![1, 1] 1
  have e := HasColourBlock.comp (SlabFoam.hasColourBlock_map (N := N) (hk.slab 1)
    (E.isDualWeb_resolution N _) (D.isDualWeb_resolution N _))
    (SlabFoam.hasColourBlock_map (hk.symm.slab 1) (D.isDualWeb_resolution N _)
      (E.isDualWeb_resolution N _))
  rw [pinch_eq_neg_one S.bigon hD (IsAntiBigon.rung_thick hD hA hB).1
    (IsAntiBigon.rung_thick hD hA hB).2 hk
    (fun γ hγ => (E.hasIntegralSplitting_resolution N _).isFillable hγ) hN] at e
  have e' := (HasColourBlock.id (N := N) (Γ := E.resolution (straightChoice S hD o))).smul
    (-1 : SymPoly N ℤ)
  simp only [NegMemClass.coe_neg, OneMemClass.coe_one, map_neg, map_one, neg_smul,
    one_smul] at e'
  exact e.unique e'

namespace StandardAntiBigon

variable {l : Bool} {N : ℕ}

/-- **The normal form turned over.**  Up at the lower crossing and down to the straight strands is
down at the upper one, the circle taken out and the saddle read backwards. -/
theorem straightDown_comp_riseMap (i : Surrounding l) :
    (AntiSquare.straightDown N i.straightened i.uncoloured (stepThick i) i.choices).comp
        (riseMap N (AntiSquare.choice_thick i.straightened i.uncoloured i.choices).1.1
          (AntiSquare.choice_thick i.straightened i.uncoloured i.choices).1.2) =
      (saddleBack N i).comp
        ((AntiSquare.circleCap N i.straightened i.uncoloured 0 i.choices).comp
          (fallMap N
            (AntiSquare.choice_corner i.straightened i.uncoloured IsAntiBigon.corner_positive
              i.choices).1
            (AntiSquare.choice_corner i.straightened i.uncoloured IsAntiBigon.corner_positive
              i.choices).2)) := by
  have hA := AntiSquare.val_choice i.straightened i.uncoloured i.choices
  have hB := i.straightened.bigon
  have up : IsDual (AntiSquare.straightUp N i.straightened i.uncoloured (stepThick i) i.choices)
      (AntiSquare.straightDown N i.straightened i.uncoloured (stepThick i) i.choices) := by
    have hk := AntiSquare.isCycleStep_straightChoice i.straightened i.uncoloured (stepThick i)
      i.choices
    obtain ⟨u, _, -, -, -, -, -, hflow⟩ := hB.exists_corners i.uncoloured
      (IsAntiBigon.rung_thick i.uncoloured (hA ![1, 1] 0) (hA ![1, 1] 1)).1
      (IsAntiBigon.rung_thick i.uncoloured (hA ![1, 1] 0) (hA ![1, 1] 1)).2
    have hz := hk.netFlow_side u
    rw [hflow u, if_pos (.inl rfl)] at hz
    exact isDual_step hk (hk.hasExits_of_bottom ⟨u, by push_cast at hz; omega⟩
      ⟨u, by push_cast at hz; omega⟩) _ _ 1
  have cup : IsDual (AntiSquare.circleCup N i.straightened i.uncoloured 0 i.choices)
      (AntiSquare.circleCap N i.straightened i.uncoloured 0 i.choices) := by
    have hk := AntiSquare.isCycleStep_circleWeb i.straightened i.uncoloured i.choices
    have hflow := hB.netFlow_circle i.uncoloured
      (IsAntiBigon.rung_smoothed i.uncoloured (hA ![0, 0] 0) (hA ![0, 0] 1)).1
      (IsAntiBigon.rung_smoothed i.uncoloured (hA ![0, 0] 0) (hA ![0, 0] 1)).2 0
    have hz := hk.netFlow_side 0
    rw [hflow] at hz
    exact isDual_step hk (hk.hasExits_of_bottom ⟨0, by push_cast at hz; omega⟩
      ⟨0, by push_cast at hz; omega⟩) _ _ _
  have saddle := isDual_step (N := N) (isCycleStep_saddle i.agree i.inside i.inside' i.choices)
    (hasExits_saddle i) (i.bottom.isDualWeb_resolution N _) (isDualWeb_pieceWeb _ N) 1
  have left := (isDual_riseMap (N := N)
    (AntiSquare.choice_thick i.straightened i.uncoloured i.choices).1.1
    (AntiSquare.choice_thick i.straightened i.uncoloured i.choices).1.2).symm.comp up
  have right := (isDual_riseMap (N := N)
    (AntiSquare.choice_corner i.straightened i.uncoloured IsAntiBigon.corner_positive i.choices).1
    (AntiSquare.choice_corner i.straightened i.uncoloured IsAntiBigon.corner_positive
      i.choices).2).comp (cup.comp saddle)
  have normal := fallMap_comp_straightUp_lower (N := N) i.agree i.inside i.inside' i.choices
  exact (normal ▸ left).unique right (i.bottom.hasIntegralSplitting_resolution N _)
    (i.top.isDualWeb_resolution N _)

end StandardAntiBigon

end FloerLinks
