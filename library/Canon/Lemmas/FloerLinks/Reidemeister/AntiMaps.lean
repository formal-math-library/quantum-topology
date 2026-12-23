/-
The natural maps at an antiparallel bigon and any diagram of it pulled straight.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiBigon

/-!
# The maps at an antiparallel bigon pulled straight in any way

The maps at an antiparallel bigon are built over the choices of a diagram `E` that is the given
one with the bigon pulled straight, the resolutions of `E` being two steps round the cycle below
those with both crossings thick.  `E` need not be the straightening made from the bigon itself, so
it may be a given diagram that agrees with it outside a disc.

* `FloerLinks.AntiSquare.choice`: the choices of the given diagram over those of `E`.
* `FloerLinks.AntiSquare.circleWeb`, `FloerLinks.AntiSquare.circleCup`,
  `FloerLinks.AntiSquare.circleCap`: the web without the circle and the circle put in and out.
* `FloerLinks.AntiSquare.straightUp`, `FloerLinks.AntiSquare.straightDown`: the steps to and
  from the straight strands.
* `FloerLinks.AntiSquare.exists_localSquares`: the squares, with their maps.
-/

open GlFoam GlFoam.DrawnDiagram

namespace FloerLinks.AntiSquare

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

open LinkPoly.FoamEvaluation

variable {E D : DrawnDiagram} {A B : Fin D.numCrossings} {l : Bool} {N : ℕ}
  (S : BigonStraightening E D A B l) (hD : ∀ x, D.colour x = 1)

/-- The choice that is `m` at the bigon and `o` elsewhere. -/
noncomputable abbrev choice (o : Fin E.numCrossings → Fin 2) (m : Fin 2 → Fin 2) : D.State :=
  splitState hD S.split (o, m)

/-- Its values at the bigon. -/
theorem val_choice (o : Fin E.numCrossings → Fin 2) (m : Fin 2 → Fin 2) (i : Fin 2) :
    (choice S hD o m (S.split (.inr i)) : ℕ) = m i :=
  val_splitState hD _ (o, m) (.inr i)

/-- The crossings elsewhere are no corners. -/
theorem split_inl_ne (d : Fin E.numCrossings) :
    S.split (.inl d) ≠ A ∧ S.split (.inl d) ≠ B :=
  ⟨fun e => Sum.inl_ne_inr (S.split.injective (a₁ := .inl d) (a₂ := .inr 0) e),
    fun e => Sum.inl_ne_inr (S.split.injective (a₁ := .inl d) (a₂ := .inr 1) e)⟩

/-- The web without the circle over a choice at the other crossings. -/
noncomputable abbrev circleWeb (o : Fin E.numCrossings → Fin 2) : PlaneWeb :=
  D.pieceWeb (S.bigon.isThinning_circle hD (val_choice S hD o ![0, 0] 0)
    (val_choice S hD o ![0, 0] 1))

/-- The step to the resolution with both crossings smoothed. -/
theorem isCycleStep_circleWeb (o : Fin E.numCrossings → Fin 2) :
    IsCycleStep (circleWeb S hD o) (D.resolution (choice S hD o ![0, 0])) 1
      (D.bigonLoop l false A B) l :=
  S.bigon.isCycleStep_circle hD (val_choice S hD o ![0, 0] 0) (val_choice S hD o ![0, 0] 1)

variable (N) in
open Classical in
/-- The steps of the webs without the circle, with the signs of the differential. -/
noncomputable def circleTransition (o o' : Fin E.numCrossings → Fin 2) :
    StateSpace N ℤ (circleWeb S hD o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (circleWeb S hD o') :=
  if hc : ∃ c, D.IsStepAt (S.split (.inl c)) (choice S hD o ![0, 0])
      (choice S hD o' ![0, 0]) then
    outerSign hc.choose o •
      ((isCycleStep_squareCycle_of_steps hc.choose_spec _ _ (isCycleStep_circleWeb S hD o)
        (isCycleStep_circleWeb S hD o')).choose_spec.slab 1).map
        (isDualWeb_pieceWeb _ N) (isDualWeb_pieceWeb _ N)
  else 0

variable (N) in
/-- Putting the circle in, with `j` dots. -/
noncomputable def circleCup (j : ℕ) (o : Fin E.numCrossings → Fin 2) :
    StateSpace N ℤ (circleWeb S hD o) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D.resolution (choice S hD o ![0, 0])) :=
  ((isCycleStep_circleWeb S hD o).slab (dotPower j)).map (isDualWeb_pieceWeb _ N)
    (D.isDualWeb_resolution N _)

variable (N) in
/-- Taking the circle out, with `j` dots. -/
noncomputable def circleCap (j : ℕ) (o : Fin E.numCrossings → Fin 2) :
    StateSpace N ℤ (D.resolution (choice S hD o ![0, 0])) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (circleWeb S hD o) :=
  ((isCycleStep_circleWeb S hD o).symm.slab (dotPower j)).map (D.isDualWeb_resolution N _)
    (isDualWeb_pieceWeb _ N)

/-- **Putting the circle in is natural.** -/
theorem isShiftedFamily_circleCup (j : ℕ) :
    IsShiftedFamily (circleTransition N S hD)
      (fun o o' => splitTransition hD S.split N ℤ (o, ![0, 0]) (o', ![0, 0]))
      (2 * (j : ℤ) - ((N : ℤ) - 1)) (circleCup N S hD j) := by
  have hA := fun o => val_choice S hD o ![0, 0] 0
  have hB := fun o => val_choice S hD o ![0, 0] 1
  refine ⟨fun o i x hx => SlabFoam.map_mem_part _ _
    ((isCycleStep_circleWeb S hD o).hasWeightDegree_plain (S.bigon.netFlow_circle hD
      (IsAntiBigon.rung_smoothed hD (hA o) (hB o)).1 (IsAntiBigon.rung_smoothed hD (hA o) (hB o)).2)
      (MvPolynomial.isHomogeneous_X_pow (0 : Fin 1) j)).1 hx, fun o o' x => ?_⟩
  by_cases hc : ∃ c, D.IsStepAt (S.split (.inl c)) (choice S hD o ![0, 0])
      (choice S hD o' ![0, 0])
  · exact (square_zsmul (φ := circleCup N S hD j o) (ψ := circleCup N S hD j o')
      (T := circleTransition N S hD o o') (dif_pos hc)
      (splitTransition_outer hD S.split hc.choose_spec)
      (S.bigon.foamMap_stepFoam_circle hD (hA o) (hB o) (split_inl_ne S _).1 (split_inl_ne S _).2
        (isCycleStep_circleWeb S hD o) (isCycleStep_circleWeb S hD o') (dotPower j) _ _ _ _
        hc.choose_spec _) x).symm
  · exact (square_zero (φ := circleCup N S hD j o) (ψ := circleCup N S hD j o')
      (T := circleTransition N S hD o o') (dif_neg hc)
      (splitTransition_eq_zero hD S.split (not_exists.1 hc)) x).symm

/-- **Taking the circle out is natural.** -/
theorem isShiftedFamily_circleCap (j : ℕ) :
    IsShiftedFamily
      (fun o o' => splitTransition hD S.split N ℤ (o, ![0, 0]) (o', ![0, 0]))
      (circleTransition N S hD) (2 * (j : ℤ) - ((N : ℤ) - 1)) (circleCap N S hD j) := by
  have hA := fun o => val_choice S hD o ![0, 0] 0
  have hB := fun o => val_choice S hD o ![0, 0] 1
  refine ⟨fun o i x hx => SlabFoam.map_mem_part _ _
    ((isCycleStep_circleWeb S hD o).hasWeightDegree_plain (S.bigon.netFlow_circle hD
      (IsAntiBigon.rung_smoothed hD (hA o) (hB o)).1 (IsAntiBigon.rung_smoothed hD (hA o) (hB o)).2)
      (MvPolynomial.isHomogeneous_X_pow (0 : Fin 1) j)).2 hx, fun o o' x => ?_⟩
  by_cases hc : ∃ c, D.IsStepAt (S.split (.inl c)) (choice S hD o ![0, 0])
      (choice S hD o' ![0, 0])
  · exact (square_zsmul (φ := circleCap N S hD j o) (ψ := circleCap N S hD j o')
      (T' := circleTransition N S hD o o')
      (splitTransition_outer hD S.split hc.choose_spec) (dif_pos hc)
      (S.bigon.foamMap_stepFoam_circle_symm hD (hA o) (hB o) (split_inl_ne S _).1
        (split_inl_ne S _).2 (isCycleStep_circleWeb S hD o) (isCycleStep_circleWeb S hD o')
        (dotPower j) _ _ _ _ hc.choose_spec _) x).symm
  · exact (square_zero (φ := circleCap N S hD j o) (ψ := circleCap N S hD j o')
      (T' := circleTransition N S hD o o')
      (splitTransition_eq_zero hD S.split (not_exists.1 hc)) (dif_neg hc) x).symm

section Corner

/-- The two choices differ at the corner alone, by one. -/
theorem choice_corner {m : Fin 2 → Fin 2} {i : Fin 2} (hm : ∀ j, m j = if j = i then 1 else 0)
    (o : Fin E.numCrossings → Fin 2) :
    (∀ d, d ≠ S.split (.inr i) → choice S hD o m d = choice S hD o ![0, 0] d) ∧
      (choice S hD o m (S.split (.inr i)) : ℕ) =
        choice S hD o ![0, 0] (S.split (.inr i)) + 1 := by
  have hzero : ∀ b : Fin 2, (![0, 0] : Fin 2 → Fin 2) b = 0 := by decide
  exact splitState_raise hD S.split i o (fun j hj => by rw [hm, if_neg hj, hzero])
    (by rw [hm, if_pos rfl, hzero]; rfl)

variable {m : Fin 2 → Fin 2} {i : Fin 2} (hm : ∀ j, m j = if j = i then 1 else 0)

open Classical in
/-- **The maps at a corner**, with given entries: as at a curl, round the circle and at the corner
alone. -/
@[simps entries cup cap up down]
noncomputable def cornerMaps
    (T : ∀ o, CurlEntries N {γ // γ ∈ (circleWeb S hD o).colourings N}
      {γ // γ ∈ (D.resolution (choice S hD o ![0, 0])).colourings N}
      {γ // γ ∈ (D.resolution (choice S hD o m)).colourings N})
    (hcup : ∀ o j, (T o).cup j = colourBlock (SlabFoam.colourMatrix N
      ((isCycleStep_circleWeb S hD o).slab (dotPower j))))
    (hcap : ∀ o j, (T o).cap j = colourBlock (SlabFoam.colourMatrix N
      ((isCycleStep_circleWeb S hD o).symm.slab (dotPower j))))
    (hup : ∀ o, (T o).up = colourBlock (SlabFoam.colourMatrix N (FoamBetween.membrane
      (D.isSquareStep_resolution (choice_corner S hD hm o).1
        (choice_corner S hD hm o).2)).toSlab))
    (hdown : ∀ o, (T o).down = colourBlock (SlabFoam.colourMatrix N (FoamBetween.membrane
      (D.isSquareStep_resolution_symm (choice_corner S hD hm o).1
        (choice_corner S hD hm o).2)).toSlab)) :
    CurlMaps N (circleTransition N S hD)
      (fun o o' => splitTransition hD S.split N ℤ (o, ![0, 0]) (o', ![0, 0]))
      (fun o o' => splitTransition hD S.split N ℤ (o, m) (o', m)) where
  entries := T
  cup := circleCup N S hD
  cap := circleCap N S hD
  up o := riseMap N (choice_corner S hD hm o).1 (choice_corner S hD hm o).2
  down o := fallMap N (choice_corner S hD hm o).1 (choice_corner S hD hm o).2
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
  shift_cup := isShiftedFamily_circleCup S hD
  shift_cap := isShiftedFamily_circleCap S hD
  shift_up := ⟨fun _ _ _ hx => riseMap_mem_part _ _ hx,
    comp_splitTransition hD _ hD _ (fun _ => Iff.rfl) _ fun _ o' c u u' x =>
      foamMap_stepFoam_riseMap
        (fun e => Sum.inr_ne_inl (S.split.injective e)) _ _
        (choice_corner S hD hm o').1 (choice_corner S hD hm o').2 u' u x⟩
  shift_down := ⟨fun _ _ _ hx => fallMap_mem_part _ _ hx,
    comp_splitTransition hD _ hD _ (fun _ => Iff.rfl) _ fun _ o' c u u' x =>
      foamMap_stepFoam_fallMap
        (fun e => Sum.inr_ne_inl (S.split.injective e)) _ _
        (choice_corner S hD hm o').1 (choice_corner S hD hm o').2 u u' x⟩

end Corner

section Straight

/-- The choice at the straight diagram. -/
noncomputable abbrev straightChoice (o : Fin E.numCrossings → Fin 2) : E.State :=
  splitState (S.colour_eq hD) (Equiv.sumEmpty _ (Fin 0)) (o, Fin.elim0)

/-- It agrees with the choices of the given diagram at the other crossings. -/
theorem val_choice_crossing (o : Fin E.numCrossings → Fin 2) (m : Fin 2 → Fin 2)
    (d : Fin E.numCrossings) :
    (choice S hD o m (S.crossing d).1 : ℕ) = straightChoice S hD o d :=
  (val_splitState hD S.split (o, m) (.inl d)).trans
    (val_splitState (S.colour_eq hD) (Equiv.sumEmpty _ (Fin 0)) (o, Fin.elim0) (.inl d)).symm

variable (hstep : ∀ (r : E.State) (R : D.State), (∀ d, (R (S.crossing d).1 : ℕ) = r d) →
  (R A : ℕ) = 1 → (R B : ℕ) = 1 →
    IsCycleStep (E.resolution r) (D.resolution R) 2 (D.bigonLoop l true A B) l)
include hstep

/-- The step from the straight diagram to both crossings thick. -/
theorem isCycleStep_straightChoice (o : Fin E.numCrossings → Fin 2) :
    IsCycleStep (E.resolution (straightChoice S hD o))
      (D.resolution (choice S hD o ![1, 1])) 2 (D.bigonLoop l true A B) l :=
  hstep _ _ (val_choice_crossing S hD o ![1, 1]) (val_choice S hD o ![1, 1] 0)
    (val_choice S hD o ![1, 1] 1)

variable (N) in
/-- From the straight strands to both crossings thick. -/
noncomputable def straightUp (o : Fin E.numCrossings → Fin 2) :
    StateSpace N ℤ (E.resolution (straightChoice S hD o)) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D.resolution (choice S hD o ![1, 1])) :=
  ((isCycleStep_straightChoice S hD hstep o).slab 1).map
    (E.isDualWeb_resolution N _) (D.isDualWeb_resolution N _)

variable (N) in
/-- From both crossings thick to the straight strands. -/
noncomputable def straightDown (o : Fin E.numCrossings → Fin 2) :
    StateSpace N ℤ (D.resolution (choice S hD o ![1, 1])) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (E.resolution (straightChoice S hD o)) :=
  ((isCycleStep_straightChoice S hD hstep o).symm.slab 1).map
    (D.isDualWeb_resolution N _) (E.isDualWeb_resolution N _)

/-- **The steps to and from both crossings thick are natural.** -/
theorem isShiftedFamily_straight :
    IsShiftedFamily
        (fun o o' => splitTransition (S.colour_eq hD) (Equiv.sumEmpty _ (Fin 0)) N ℤ
          (o, Fin.elim0) (o', Fin.elim0))
        (fun o o' => splitTransition hD S.split N ℤ (o, ![1, 1]) (o', ![1, 1]))
        0 (straightUp N S hD hstep) ∧
      IsShiftedFamily
        (fun o o' => splitTransition hD S.split N ℤ (o, ![1, 1]) (o', ![1, 1]))
        (fun o o' => splitTransition (S.colour_eq hD) (Equiv.sumEmpty _ (Fin 0)) N ℤ
          (o, Fin.elim0) (o', Fin.elim0))
        0 (straightDown N S hD hstep) := by
  have hA := fun o => val_choice S hD o ![1, 1] 0
  have hB := fun o => val_choice S hD o ![1, 1] 1
  have hk := isCycleStep_straightChoice S hD hstep
  refine ⟨⟨fun o i x hx => SlabFoam.map_mem_part _ _
      (S.bigon.hasWeightDegree_straight hD (hA o) (hB o) (hk o)).1 hx,
    comp_splitTransition _ _ hD _ (fun d => S.positive_iff d) _ fun o o' d u u' x =>
      S.foamMap_stepFoam_straight hD (hA o) (hB o) _ _ u u' 1 _ _ _ _ x⟩,
    ⟨fun o i x hx => SlabFoam.map_mem_part (D.isDualWeb_resolution N _)
      (E.isDualWeb_resolution N _) (W := (hk o).symm.slab 1)
      (S.bigon.hasWeightDegree_straight hD (hA o) (hB o) (hk o)).2 hx,
    comp_splitTransition hD S.split (S.colour_eq hD) (Equiv.sumEmpty _ (Fin 0))
      (fun d => (S.positive_iff d).symm) _ fun o o' d u u' x =>
        S.foamMap_stepFoam_straight_symm hD (hA o) (hB o) (hk o) (hk o') u' u 1 _ _ _ _ x⟩⟩

end Straight

/-- Up at either corner, into both thick edges. -/
theorem choice_thick (o : Fin E.numCrossings → Fin 2) :
    ((∀ d, d ≠ S.split (.inr 0) → choice S hD o ![1, 1] d = choice S hD o ![0, 1] d) ∧
      (choice S hD o ![1, 1] (S.split (.inr 0)) : ℕ) =
        choice S hD o ![0, 1] (S.split (.inr 0)) + 1) ∧
      (∀ d, d ≠ S.split (.inr 1) → choice S hD o ![1, 1] d = choice S hD o ![1, 0] d) ∧
        (choice S hD o ![1, 1] (S.split (.inr 1)) : ℕ) =
          choice S hD o ![1, 0] (S.split (.inr 1)) + 1 :=
  ⟨splitState_raise hD S.split 0 o (by decide) (by decide),
    splitState_raise hD S.split 1 o (by decide) (by decide)⟩

variable (hstep : ∀ (r : E.State) (R : D.State), (∀ d, (R (S.crossing d).1 : ℕ) = r d) →
  (R A : ℕ) = 1 → (R B : ℕ) = 1 →
    IsCycleStep (E.resolution r) (D.resolution R) 2 (D.bigonLoop l true A B) l)

-- the entries of the bigon are large terms to unify
set_option maxHeartbeats 4000000 in
open Classical in
/-- **The squares at the bigon**, with their maps: membranes, steps round the circle with dots and
the steps to and from the straight strands. -/
theorem exists_localSquares (hN : 2 ≤ N) :
    ∃ (m : CurlMaps N (circleTransition N S hD)
        (fun o o' => splitTransition hD S.split N ℤ (o, ![0, 0]) (o', ![0, 0]))
        (fun o o' => splitTransition hD S.split N ℤ (o, ![0, 1]) (o', ![0, 1])))
      (m' : CurlMaps N (circleTransition N S hD)
        (fun o o' => splitTransition hD S.split N ℤ (o, ![0, 0]) (o', ![0, 0]))
        (fun o o' => splitTransition hD S.split N ℤ (o, ![1, 0]) (o', ![1, 0])))
      (K : S.LocalSquares hD N),
      (m.cup = circleCup N S hD ∧ m.cap = circleCap N S hD ∧
        m'.cup = circleCup N S hD ∧ m'.cap = circleCap N S hD) ∧
      ((∀ o, m.up o = riseMap N (choice_corner S hD IsAntiBigon.corner_positive o).1
          (choice_corner S hD IsAntiBigon.corner_positive o).2) ∧
        (∀ o, m.down o = fallMap N (choice_corner S hD IsAntiBigon.corner_positive o).1
          (choice_corner S hD IsAntiBigon.corner_positive o).2) ∧
        (∀ o, m'.up o = riseMap N (choice_corner S hD IsAntiBigon.corner_negative o).1
          (choice_corner S hD IsAntiBigon.corner_negative o).2) ∧
        ∀ o, m'.down o = fallMap N (choice_corner S hD IsAntiBigon.corner_negative o).1
          (choice_corner S hD IsAntiBigon.corner_negative o).2) ∧
      ((∀ o, (K.corners o).first₁ = (localFamily hD S.split N ℤ).component o ![0, 1] ![0, 0]) ∧
        (∀ o, (K.corners o).first₂ = (localFamily hD S.split N ℤ).component o ![0, 1] ![1, 1]) ∧
        (∀ o, (K.corners o).last₁ = (localFamily hD S.split N ℤ).component o ![0, 0] ![1, 0]) ∧
        ∀ o, (K.corners o).last₂ = (localFamily hD S.split N ℤ).component o ![1, 1] ![1, 0]) ∧
      (∀ o, (K.corners o).back₁ = m.backLeft o) ∧ (∀ o, (K.corners o).back₂ = m'.backRight o) ∧
      (∀ o, (K.corners o).into = straightUp N S hD hstep o) ∧
      (∀ o, (K.corners o).out = straightDown N S hD hstep o) ∧
      (∀ o, (K.corners o).first₂ = riseMap N (choice_thick S hD o).1.1 (choice_thick S hD o).1.2) ∧
      ∀ o, (K.corners o).last₂ = -fallMap N (choice_thick S hD o).2.1 (choice_thick S hD o).2.2 := by
  have h := S.bigon
  have hA₀ := fun o => val_choice S hD o ![0, 0] 0
  have hB₀ := fun o => val_choice S hD o ![0, 0] 1
  have hA₁ := fun o => val_choice S hD o ![1, 1] 0
  have hB₁ := fun o => val_choice S hD o ![1, 1] 1
  have hk := isCycleStep_straightChoice S hD hstep
  choose join _ _ hT using fun o => h.exists_cornerEntries hD (by omega) (hA₀ o) (hB₀ o)
    (hasIntegralSplitting_pieceWeb _ N) (isCycleStep_circleWeb S hD o)
  choose TB _ _ cupB capB upB downB using fun o =>
    hT o (S.split (.inr 1)) (.inr rfl) _
      (choice_corner S hD IsAntiBigon.corner_positive o).1
      (choice_corner S hD IsAntiBigon.corner_positive o).2
  choose TA _ _ cupA capA upA downA using fun o =>
    hT o (S.split (.inr 0)) (.inl rfl) _
      (choice_corner S hD IsAntiBigon.corner_negative o).1
      (choice_corner S hD IsAntiBigon.corner_negative o).2
  let m := cornerMaps S hD IsAntiBigon.corner_positive TB cupB capB upB downB
  let m' := cornerMaps S hD IsAntiBigon.corner_negative TA cupA capA upA downA
  let rise := fun o => riseMap N (choice_thick S hD o).1.1 (choice_thick S hD o).1.2
  let fall := fun o => -fallMap N (choice_thick S hD o).2.1 (choice_thick S hD o).2.2
  have srise : IsShiftedFamily
      (fun o o' => splitTransition hD S.split N ℤ (o, ![0, 1]) (o', ![0, 1]))
      (fun o o' => splitTransition hD S.split N ℤ (o, ![1, 1]) (o', ![1, 1])) 1 rise :=
    ⟨fun _ _ _ hx => riseMap_mem_part _ _ hx,
      comp_splitTransition hD _ hD _ (fun _ => Iff.rfl) _ fun _ o' _ u u' x =>
        foamMap_stepFoam_riseMap (fun e => Sum.inr_ne_inl (S.split.injective e)) _ _
          (choice_thick S hD o').1.1 (choice_thick S hD o').1.2 u' u x⟩
  have sfall : IsShiftedFamily
      (fun o o' => splitTransition hD S.split N ℤ (o, ![1, 1]) (o', ![1, 1]))
      (fun o o' => splitTransition hD S.split N ℤ (o, ![1, 0]) (o', ![1, 0])) 1 fall :=
    IsShiftedFamily.neg (φ := fun o =>
        fallMap N (choice_thick S hD o).2.1 (choice_thick S hD o).2.2)
      ⟨fun _ _ _ hx => fallMap_mem_part _ _ hx,
        comp_splitTransition hD _ hD _ (fun _ => Iff.rfl) _ fun _ o' _ u u' x =>
          foamMap_stepFoam_fallMap (fun e => Sum.inr_ne_inl (S.split.injective e)) _ _
            (choice_thick S hD o').2.1 (choice_thick S hD o').2.2 u u' x⟩
  have brise : ∀ o, HasColourBlock (rise o) (colourBlock (SlabFoam.colourMatrix N
      (FoamBetween.membrane (D.isSquareStep_resolution (choice_thick S hD o).1.1
        (choice_thick S hD o).1.2)).toSlab)) := fun o => by
    simp only [rise, riseMap]
    rw [← SlabFoam.map_toSlab (D.isDualWeb_resolution N _) (D.isDualWeb_resolution N _)]
    exact SlabFoam.hasColourBlock_map _ _ _
  have bfall : ∀ o, HasColourBlock (fall o) (-colourBlock (SlabFoam.colourMatrix N
      (FoamBetween.membrane (D.isSquareStep_resolution_symm (choice_thick S hD o).2.1
        (choice_thick S hD o).2.2)).toSlab)) := fun o => by
    have e := HasColourBlock.zero.sub (SlabFoam.hasColourBlock_map (FoamBetween.membrane
      (D.isSquareStep_resolution_symm (choice_thick S hD o).2.1
        (choice_thick S hD o).2.2)).toSlab (D.isDualWeb_resolution N _)
      (D.isDualWeb_resolution N _))
    simpa only [zero_sub, fall, fallMap, SlabFoam.map_toSlab] using e
  have hwd := fun o => h.hasWeightDegree_straight (N := N) hD (hA₁ o) (hB₁ o) (hk o)
  let T : ∀ o, BigonEntries N {γ // γ ∈ (circleWeb S hD o).colourings N}
      {γ // γ ∈ (D.resolution (choice S hD o ![0, 0])).colourings N}
      {γ // γ ∈ (D.resolution (choice S hD o ![0, 1])).colourings N}
      {γ // γ ∈ (D.resolution (choice S hD o ![1, 0])).colourings N}
      {γ // γ ∈ (D.resolution (choice S hD o ![1, 1])).colourings N}
      {γ // γ ∈ (E.resolution (straightChoice S hD o)).colourings N} := fun o =>
    { left := TB o
      right := TA o
      cup_eq := fun j => (cupA o j).trans (cupB o j).symm
      rise := colourBlock (SlabFoam.colourMatrix N (FoamBetween.membrane
        (D.isSquareStep_resolution (choice_thick S hD o).1.1 (choice_thick S hD o).1.2)).toSlab)
      fall := -colourBlock (SlabFoam.colourMatrix N (FoamBetween.membrane
        (D.isSquareStep_resolution_symm (choice_thick S hD o).2.1
          (choice_thick S hD o).2.2)).toSlab)
      straightIn := colourBlock (SlabFoam.colourMatrix N ((hk o).slab 1))
      straightOut := colourBlock (SlabFoam.colourMatrix N ((hk o).symm.slab 1))
      two_le := hN
      square_zero := by
        have blockL := (m.block_down o).comp (m'.block_up o)
        simp only [m, m', cornerMaps_entries, cornerMaps_down, cornerMaps_up] at blockL
        refine (blockL.add ((brise o).comp (bfall o))).eq_matrix ?_
          (D.hasIntegralSplitting_resolution N _) (D.isDualWeb_resolution N _)
        convert HasColourBlock.zero using 1
        refine LinearMap.ext fun x => ?_
        have e := S.component_square hD N o x
        rw [(S.component_first hD N o).1, (S.component_first hD N o).2,
          (S.component_last hD N o).1, (S.component_last hD N o).2] at e
        exact e
      round_sq := h.pinch_sq hD (IsAntiBigon.rung_thick hD (hA₁ o) (hB₁ o)).1
        (IsAntiBigon.rung_thick hD (hA₁ o) (hB₁ o)).2 (hk o) hN
        (E.hasIntegralSplitting_resolution N _) (hwd o).1 (hwd o).2
      straightIn_fall_cap := fun k hlt => by
        have hflow := h.netFlow_circle hD (IsAntiBigon.rung_smoothed hD (hA₀ o) (hB₀ o)).1
          (IsAntiBigon.rung_smoothed hD (hA₀ o) (hB₀ o)).2
        have e := h.straight_fall_cap_eq_zero hD (hA₁ o) (hB₁ o)
          (fun d hd => ((choice_thick S hD o).2.1 d hd).symm)
          (val_choice S hD o ![1, 0] 1)
          (fun d hd => ((choice_corner S hD IsAntiBigon.corner_negative o).1 d hd).symm) (hA₀ o)
          (hk o) (isCycleStep_circleWeb S hD o)
          (D.isSquareStep_resolution_symm (choice_thick S hD o).2.1 (choice_thick S hD o).2.2)
          (D.isSquareStep_resolution (choice_thick S hD o).2.1 (choice_thick S hD o).2.2)
          (D.isSquareStep_resolution_symm (choice_corner S hD IsAntiBigon.corner_negative o).1
            (choice_corner S hD IsAntiBigon.corner_negative o).2)
          (D.isSquareStep_resolution (choice_corner S hD IsAntiBigon.corner_negative o).1
            (choice_corner S hD IsAntiBigon.corner_negative o).2)
          (.inr rfl) (.inl rfl) (.inr rfl) (.inl rfl) (IsThinning.isFillable _)
          (E.hasIntegralSplitting_resolution N _) (hwd o).1 (hwd o).2
          (fun j => ((isCycleStep_circleWeb S hD o).hasWeightDegree_plain hflow
            (MvPolynomial.isHomogeneous_X_pow (0 : Fin 1) j)).1)
          (fun j => ((isCycleStep_circleWeb S hD o).hasWeightDegree_plain hflow
            (MvPolynomial.isHomogeneous_X_pow (0 : Fin 1) j)).2) hlt
        rw [downA o, capA o k, Matrix.mul_neg, Matrix.neg_mul, e, neg_zero]
      card_eq := by
        simp only [Fintype.card_coe]
        have e := h.card_colourings_sum hD hN (hA₀ o) (hB₀ o)
          (choice_corner S hD IsAntiBigon.corner_positive o).1 (val_choice S hD o ![0, 1] 1)
          (choice_thick S hD o).1.1 (val_choice S hD o ![1, 1] 0)
          (isCycleStep_circleWeb S hD o) (hk o)
          (choice_corner S hD IsAntiBigon.corner_negative o).1 (val_choice S hD o ![1, 0] 0)
        omega }
  have hl : ∀ o, (T o).left = m.entries o := fun o => by simp only [T, m, cornerMaps_entries]
  have hr : ∀ o, (T o).right = m'.entries o := fun o => by simp only [T, m', cornerMaps_entries]
  refine ⟨m, m', m.bigonSquares m' T hl hr (rise := rise) (fall := fall)
    (into := straightUp N S hD hstep) (out := straightDown N S hD hstep) brise bfall
    (fun o => SlabFoam.hasColourBlock_map _ _ _) (fun o => SlabFoam.hasColourBlock_map _ _ _)
    (fun _ => D.isDualWeb_resolution N _) (fun _ => D.isDualWeb_resolution N _)
    (fun _ => E.isDualWeb_resolution N _) hN srise sfall (isShiftedFamily_straight S hD hstep).1
    (isShiftedFamily_straight S hD hstep).2,
    ⟨rfl, rfl, rfl, rfl⟩, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
    ⟨fun o => ?_, fun o => ?_, fun o => ?_, fun o => ?_⟩, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · exact (S.component_first hD N o).1.symm
  · exact (S.component_first hD N o).2.symm
  · exact (S.component_last hD N o).1.symm
  · exact (S.component_last hD N o).2.symm

end FloerLinks.AntiSquare
