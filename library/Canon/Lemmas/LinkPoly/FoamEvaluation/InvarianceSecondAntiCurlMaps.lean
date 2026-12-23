/-
The natural maps at an antiparallel bigon.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CircleEntries
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstCurlMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiContraction
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiMaps

/-!
# The maps at an antiparallel bigon

Over the choices at the crossings other than those of an antiparallel bigon, the webs without the
circle of the smoothed bigon have steps round the squares of these crossings.  With them putting
the circle in and taking it out, and with the differentials the membranes at either corner, are
maps as at a curl.  The steps between the bigon pulled straight and the one with both crossings
thick are natural of degree zero.

* `GlFoam.DrawnDiagram.IsAntiBigon.circleTransition`: the steps of the webs without the circle.
* `GlFoam.DrawnDiagram.IsAntiBigon.cornerMaps`: the maps at a corner, from its entries.
* `GlFoam.DrawnDiagram.IsAntiBigon.isShiftedFamily_straightUp`,
  `GlFoam.DrawnDiagram.IsAntiBigon.isShiftedFamily_straightDown`: the maps of the straight strands.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace DrawnDiagram

namespace IsAntiBigon

variable {D : DrawnDiagram} {A B : Fin D.numCrossings} {l : Bool} {N : ℕ}
  (h : D.IsAntiBigon A B l) (hD : ∀ x, D.colour x = 1)

/-- The choice that is `m` at the bigon and `o` elsewhere. -/
noncomputable abbrev localChoice (o : Fin h.straightened.numCrossings → Fin 2) (m : Fin 2 → Fin 2) :
    D.State :=
  splitState hD h.straightening.split (o, m)

/-- Its values at the bigon. -/
theorem val_localChoice (o : Fin h.straightened.numCrossings → Fin 2) (m : Fin 2 → Fin 2)
    (i : Fin 2) : (h.localChoice hD o m (h.straightening.split (.inr i)) : ℕ) = m i :=
  val_splitState hD _ (o, m) (.inr i)

/-- The crossings elsewhere are no corners. -/
theorem split_inl_ne (d : Fin h.straightened.numCrossings) :
    h.straightening.split (.inl d) ≠ A ∧ h.straightening.split (.inl d) ≠ B :=
  ⟨fun e => Sum.inl_ne_inr (h.straightening.split.injective
      (a₁ := .inl d) (a₂ := .inr 0) e),
    fun e => Sum.inl_ne_inr (h.straightening.split.injective
      (a₁ := .inl d) (a₂ := .inr 1) e)⟩

/-- The web without the circle over a choice at the other crossings. -/
noncomputable abbrev circleWeb (o : Fin h.straightened.numCrossings → Fin 2) : PlaneWeb :=
  D.pieceWeb (h.isThinning_circle hD (h.val_localChoice hD o ![0, 0] 0)
    (h.val_localChoice hD o ![0, 0] 1))

/-- The step to the resolution with both crossings smoothed. -/
theorem isCycleStep_circleWeb (o : Fin h.straightened.numCrossings → Fin 2) :
    IsCycleStep (h.circleWeb hD o) (D.resolution (h.localChoice hD o ![0, 0])) 1
      (D.bigonLoop l false A B) l :=
  h.isCycleStep_circle hD (h.val_localChoice hD o ![0, 0] 0) (h.val_localChoice hD o ![0, 0] 1)

variable (N) in
open Classical in
/-- The steps of the webs without the circle, with the signs of the differential. -/
noncomputable def circleTransition (o o' : Fin h.straightened.numCrossings → Fin 2) :
    StateSpace N ℤ (h.circleWeb hD o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (h.circleWeb hD o') :=
  if hc : ∃ c, D.IsStepAt (h.straightening.split (.inl c)) (h.localChoice hD o ![0, 0])
      (h.localChoice hD o' ![0, 0]) then
    outerSign hc.choose o •
      ((isCycleStep_squareCycle_of_steps hc.choose_spec _ _ (h.isCycleStep_circleWeb hD o)
        (h.isCycleStep_circleWeb hD o')).choose_spec.slab 1).map
        (isDualWeb_pieceWeb _ N) (isDualWeb_pieceWeb _ N)
  else 0

variable (N) in
/-- Putting the circle in, with `j` dots. -/
noncomputable def circleCup (j : ℕ) (o : Fin h.straightened.numCrossings → Fin 2) :
    StateSpace N ℤ (h.circleWeb hD o) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D.resolution (h.localChoice hD o ![0, 0])) :=
  ((h.isCycleStep_circleWeb hD o).slab (dotPower j)).map (isDualWeb_pieceWeb _ N)
    (D.isDualWeb_resolution N _)

variable (N) in
/-- Taking the circle out, with `j` dots. -/
noncomputable def circleCap (j : ℕ) (o : Fin h.straightened.numCrossings → Fin 2) :
    StateSpace N ℤ (D.resolution (h.localChoice hD o ![0, 0])) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (h.circleWeb hD o) :=
  ((h.isCycleStep_circleWeb hD o).symm.slab (dotPower j)).map (D.isDualWeb_resolution N _)
    (isDualWeb_pieceWeb _ N)

/-- **Putting the circle in is natural.** -/
theorem isShiftedFamily_circleCup (j : ℕ) :
    IsShiftedFamily (h.circleTransition N hD)
      (fun o o' => splitTransition hD h.straightening.split N ℤ (o, ![0, 0]) (o', ![0, 0]))
      (2 * (j : ℤ) - ((N : ℤ) - 1)) (h.circleCup N hD j) := by
  have hA := fun o => h.val_localChoice hD o ![0, 0] 0
  have hB := fun o => h.val_localChoice hD o ![0, 0] 1
  refine ⟨fun o i x hx => SlabFoam.map_mem_part _ _
    ((h.isCycleStep_circleWeb hD o).hasWeightDegree_plain (h.netFlow_circle hD
      (rung_smoothed hD (hA o) (hB o)).1 (rung_smoothed hD (hA o) (hB o)).2)
      (MvPolynomial.isHomogeneous_X_pow (0 : Fin 1) j)).1 hx, fun o o' x => ?_⟩
  by_cases hc : ∃ c, D.IsStepAt (h.straightening.split (.inl c)) (h.localChoice hD o ![0, 0])
      (h.localChoice hD o' ![0, 0])
  · exact (square_zsmul (φ := h.circleCup N hD j o) (ψ := h.circleCup N hD j o')
      (T := h.circleTransition N hD o o') (dif_pos hc)
      (splitTransition_outer hD h.straightening.split hc.choose_spec)
      (h.foamMap_stepFoam_circle hD (hA o) (hB o) (h.split_inl_ne _).1 (h.split_inl_ne _).2
        (h.isCycleStep_circleWeb hD o) (h.isCycleStep_circleWeb hD o') (dotPower j) _ _ _ _
        hc.choose_spec _) x).symm
  · exact (square_zero (φ := h.circleCup N hD j o) (ψ := h.circleCup N hD j o')
      (T := h.circleTransition N hD o o') (dif_neg hc)
      (splitTransition_eq_zero hD h.straightening.split (not_exists.1 hc)) x).symm

/-- **Taking the circle out is natural.** -/
theorem isShiftedFamily_circleCap (j : ℕ) :
    IsShiftedFamily
      (fun o o' => splitTransition hD h.straightening.split N ℤ (o, ![0, 0]) (o', ![0, 0]))
      (h.circleTransition N hD) (2 * (j : ℤ) - ((N : ℤ) - 1)) (h.circleCap N hD j) := by
  have hA := fun o => h.val_localChoice hD o ![0, 0] 0
  have hB := fun o => h.val_localChoice hD o ![0, 0] 1
  refine ⟨fun o i x hx => SlabFoam.map_mem_part _ _
    ((h.isCycleStep_circleWeb hD o).hasWeightDegree_plain (h.netFlow_circle hD
      (rung_smoothed hD (hA o) (hB o)).1 (rung_smoothed hD (hA o) (hB o)).2)
      (MvPolynomial.isHomogeneous_X_pow (0 : Fin 1) j)).2 hx, fun o o' x => ?_⟩
  by_cases hc : ∃ c, D.IsStepAt (h.straightening.split (.inl c)) (h.localChoice hD o ![0, 0])
      (h.localChoice hD o' ![0, 0])
  · exact (square_zsmul (φ := h.circleCap N hD j o) (ψ := h.circleCap N hD j o')
      (T' := h.circleTransition N hD o o')
      (splitTransition_outer hD h.straightening.split hc.choose_spec) (dif_pos hc)
      (h.foamMap_stepFoam_circle_symm hD (hA o) (hB o) (h.split_inl_ne _).1
        (h.split_inl_ne _).2 (h.isCycleStep_circleWeb hD o) (h.isCycleStep_circleWeb hD o')
        (dotPower j) _ _ _ _ hc.choose_spec _) x).symm
  · exact (square_zero (φ := h.circleCap N hD j o) (ψ := h.circleCap N hD j o')
      (T' := h.circleTransition N hD o o')
      (splitTransition_eq_zero hD h.straightening.split (not_exists.1 hc)) (dif_neg hc) x).symm

section Corner

variable {m : Fin 2 → Fin 2} {i : Fin 2} (hm : ∀ j, m j = if j = i then 1 else 0)
include hm

/-- The two choices differ at the corner alone, by one. -/
theorem localChoice_corner (o : Fin h.straightened.numCrossings → Fin 2) :
    (∀ d, d ≠ h.straightening.split (.inr i) →
      h.localChoice hD o m d = h.localChoice hD o ![0, 0] d) ∧
      (h.localChoice hD o m (h.straightening.split (.inr i)) : ℕ) =
        h.localChoice hD o ![0, 0] (h.straightening.split (.inr i)) + 1 := by
  have hzero : ∀ b : Fin 2, (![0, 0] : Fin 2 → Fin 2) b = 0 := by decide
  refine ⟨fun d hd => Fin.ext ?_, ?_⟩
  · obtain ⟨b | b, rfl⟩ := h.straightening.split.surjective d
    · rw [val_splitState, val_splitState]
      rfl
    · rw [h.val_localChoice, h.val_localChoice, hm, if_neg fun e => hd (by rw [e]), hzero]
  · rw [h.val_localChoice, h.val_localChoice, hm, if_pos rfl, hzero]
    rfl

open Classical in
/-- **The maps at a corner**, with given entries: as at a curl, round the circle and at the corner
alone. -/
@[simps entries up down]
noncomputable def cornerMaps
    (T : ∀ o, CurlEntries N {γ // γ ∈ (h.circleWeb hD o).colourings N}
      {γ // γ ∈ (D.resolution (h.localChoice hD o ![0, 0])).colourings N}
      {γ // γ ∈ (D.resolution (h.localChoice hD o m)).colourings N})
    (hcup : ∀ o j, (T o).cup j = colourBlock (SlabFoam.colourMatrix N
      ((h.isCycleStep_circleWeb hD o).slab (dotPower j))))
    (hcap : ∀ o j, (T o).cap j = colourBlock (SlabFoam.colourMatrix N
      ((h.isCycleStep_circleWeb hD o).symm.slab (dotPower j))))
    (hup : ∀ o, (T o).up = colourBlock (SlabFoam.colourMatrix N (FoamBetween.membrane
      (D.isSquareStep_resolution (h.localChoice_corner hD hm o).1
        (h.localChoice_corner hD hm o).2)).toSlab))
    (hdown : ∀ o, (T o).down = colourBlock (SlabFoam.colourMatrix N (FoamBetween.membrane
      (D.isSquareStep_resolution_symm (h.localChoice_corner hD hm o).1
        (h.localChoice_corner hD hm o).2)).toSlab)) :
    CurlMaps N (h.circleTransition N hD)
      (fun o o' => splitTransition hD h.straightening.split N ℤ (o, ![0, 0]) (o', ![0, 0]))
      (fun o o' => splitTransition hD h.straightening.split N ℤ (o, m) (o', m)) where
  entries := T
  cup := h.circleCup N hD
  cap := h.circleCap N hD
  up o := riseMap N (h.localChoice_corner hD hm o).1 (h.localChoice_corner hD hm o).2
  down o := fallMap N (h.localChoice_corner hD hm o).1 (h.localChoice_corner hD hm o).2
  block_cup j o := by
    rw [hcup o j]
    exact SlabFoam.hasColourBlock_map _ _ _
  block_cap j o := by
    rw [hcap o j]
    exact SlabFoam.hasColourBlock_map _ _ _
  block_up o := by
    rw [hup o, riseMap, ← SlabFoam.map_toSlab (D.isDualWeb_resolution N _)
      (D.isDualWeb_resolution N _)]
    exact SlabFoam.hasColourBlock_map _ _ _
  block_down o := by
    rw [hdown o, fallMap, ← SlabFoam.map_toSlab (D.isDualWeb_resolution N _)
      (D.isDualWeb_resolution N _)]
    exact SlabFoam.hasColourBlock_map _ _ _
  shift_cup := h.isShiftedFamily_circleCup hD
  shift_cap := h.isShiftedFamily_circleCap hD
  shift_up := ⟨fun _ _ _ hx => riseMap_mem_part _ _ hx,
    comp_splitTransition hD _ hD _ (fun _ => Iff.rfl) _ fun _ o' c u u' x =>
      foamMap_stepFoam_riseMap
        (fun e => Sum.inr_ne_inl (h.straightening.split.injective e)) _ _
        (h.localChoice_corner hD hm o').1 (h.localChoice_corner hD hm o').2 u' u x⟩
  shift_down := ⟨fun _ _ _ hx => fallMap_mem_part _ _ hx,
    comp_splitTransition hD _ hD _ (fun _ => Iff.rfl) _ fun _ o' c u u' x =>
      foamMap_stepFoam_fallMap
        (fun e => Sum.inr_ne_inl (h.straightening.split.injective e)) _ _
        (h.localChoice_corner hD hm o').1 (h.localChoice_corner hD hm o').2 u u' x⟩

end Corner

section Straight

/-- The choice at the straightened diagram. -/
noncomputable abbrev straightChoice (o : Fin h.straightened.numCrossings → Fin 2) :
    h.straightened.State :=
  splitState (h.straightening.colour_eq hD) (Equiv.sumEmpty _ (Fin 0)) (o, Fin.elim0)

/-- The step from the straightened diagram to both crossings thick. -/
theorem isCycleStep_straightChoice (o : Fin h.straightened.numCrossings → Fin 2) :
    IsCycleStep (h.straightened.resolution (h.straightChoice hD o))
      (D.resolution (h.localChoice hD o ![1, 1])) 2 (D.bigonLoop l true A B) l :=
  h.isCycleStep_straightened hD _
    (fun d => (val_splitState hD h.straightening.split (o, ![1, 1]) (.inl d)).trans
      (val_splitState (h.straightening.colour_eq hD) (Equiv.sumEmpty _ (Fin 0))
        (o, Fin.elim0) (.inl d)).symm)
    (h.val_localChoice hD o ![1, 1] 0) (h.val_localChoice hD o ![1, 1] 1)

variable (N) in
/-- From the straight strands to both crossings thick. -/
noncomputable def straightUp (o : Fin h.straightened.numCrossings → Fin 2) :
    StateSpace N ℤ (h.straightened.resolution (h.straightChoice hD o)) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D.resolution (h.localChoice hD o ![1, 1])) :=
  ((h.isCycleStep_straightChoice hD o).slab 1).map
    (h.straightened.isDualWeb_resolution N _) (D.isDualWeb_resolution N _)

variable (N) in
/-- From both crossings thick to the straight strands. -/
noncomputable def straightDown (o : Fin h.straightened.numCrossings → Fin 2) :
    StateSpace N ℤ (D.resolution (h.localChoice hD o ![1, 1])) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (h.straightened.resolution (h.straightChoice hD o)) :=
  ((h.isCycleStep_straightChoice hD o).symm.slab 1).map
    (D.isDualWeb_resolution N _) (h.straightened.isDualWeb_resolution N _)

/-- **The step to both crossings thick is natural.** -/
theorem isShiftedFamily_straightUp :
    IsShiftedFamily
      (fun o o' => splitTransition (h.straightening.colour_eq hD) (Equiv.sumEmpty _ (Fin 0)) N ℤ
        (o, Fin.elim0) (o', Fin.elim0))
      (fun o o' => splitTransition hD h.straightening.split N ℤ (o, ![1, 1]) (o', ![1, 1]))
      0 (h.straightUp N hD) := by
  have hA := fun o => h.val_localChoice hD o ![1, 1] 0
  have hB := fun o => h.val_localChoice hD o ![1, 1] 1
  exact ⟨fun o i x hx => SlabFoam.map_mem_part _ _
    (h.hasWeightDegree_straight hD (hA o) (hB o) (h.isCycleStep_straightChoice hD o)).1 hx,
    comp_splitTransition _ _ hD _ (fun d => h.straightening.positive_iff d) _ fun o o' d u u' x =>
      h.straightening.foamMap_stepFoam_straight hD (hA o) (hB o) _ _ u u' 1 _ _ _ _ x⟩

/-- **So is the step back.** -/
theorem isShiftedFamily_straightDown :
    IsShiftedFamily
      (fun o o' => splitTransition hD h.straightening.split N ℤ (o, ![1, 1]) (o', ![1, 1]))
      (fun o o' => splitTransition (h.straightening.colour_eq hD) (Equiv.sumEmpty _ (Fin 0)) N ℤ
        (o, Fin.elim0) (o', Fin.elim0))
      0 (h.straightDown N hD) := by
  have hA := fun o => h.val_localChoice hD o ![1, 1] 0
  have hB := fun o => h.val_localChoice hD o ![1, 1] 1
  exact ⟨fun o i x hx => SlabFoam.map_mem_part (D.isDualWeb_resolution N _)
      (h.straightened.isDualWeb_resolution N _)
      (W := (h.isCycleStep_straightChoice hD o).symm.slab 1)
    (h.hasWeightDegree_straight hD (hA o) (hB o) (h.isCycleStep_straightChoice hD o)).2 hx,
    comp_splitTransition hD h.straightening.split (h.straightening.colour_eq hD)
      (Equiv.sumEmpty _ (Fin 0)) (fun d => (h.straightening.positive_iff d).symm) _
      fun o o' d u u' x =>
        h.straightening.foamMap_stepFoam_straight_symm hD (hA o) (hB o)
          (h.isCycleStep_straightChoice hD o) (h.isCycleStep_straightChoice hD o') u' u 1
          _ _ _ _ x⟩

end Straight

end IsAntiBigon

end DrawnDiagram

end GlFoam
