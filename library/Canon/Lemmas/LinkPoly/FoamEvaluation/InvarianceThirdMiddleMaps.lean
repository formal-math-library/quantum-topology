/-
The maps that split the middle corner of a braid-like third move.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdCube
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdMiddle
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdPairs
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelNatural
import Canon.Lemmas.LinkPoly.FoamEvaluation.StepNaturality

/-!
# The maps of the middle corner

Between dual webs the matrices of the middle corner of a triangle are maps of state spaces.  The
section of the step down at the last crossing and the map `H` under all three split the middle
corner, keep the degrees and commute with the steps at the other crossings.

* `GlFoam.DrawnDiagram.IsBraidTriangle.pinchMap`,
  `GlFoam.DrawnDiagram.IsBraidTriangle.sectionMap`,
  `GlFoam.DrawnDiagram.IsBraidTriangle.retractMap`: the maps.
* `GlFoam.DrawnDiagram.IsBraidTriangle.middleSplit`: their algebra.
* `GlFoam.DrawnDiagram.IsBraidTriangle.naturalSection`: the natural sections.
* `GlFoam.DrawnDiagram.IsBraidTriangle.cubeSplitting`: the splitting of the cubes.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace DrawnDiagram

variable {D : DrawnDiagram} {N : ℕ}

/-- The map of a step at a positive crossing is the map down. -/
theorem foamMap_stepFoam_eq_fallMap {d : Fin D.numCrossings} {s s' : D.State} (hp : D.IsPositive d)
    (u : D.IsStepAt d s s') :
    StateSpace.foamMap N ℤ (D.stepFoam u) =
      fallMap N (fun x hx => (u.1 x hx).symm) ((if_pos hp).mp u.2) := by
  rw [stepFoam, dif_pos hp]
  rfl

namespace IsBraidTriangle

variable {l : Bool} {c : Fin 3 → Fin D.numCrossings} (h : D.IsBraidTriangle l c)
  {r rA rT s sA sT : D.State} (hr : IsMiddleCorner c r) (hs : IsMiddleCorner c s)
  (hD : D.IsUncoloured) (hne : ∀ x, x ≠ c 2 → r x = rA x)
  (hc : (r (c 2) : ℕ) = rA (c 2) + 1) (hneT : ∀ x, x ≠ c 1 → rT x = r x)
  (hcT : (rT (c 1) : ℕ) = r (c 1) + 1) (hne' : ∀ x, x ≠ c 2 → s x = sA x)
  (hc' : (s (c 2) : ℕ) = sA (c 2) + 1) (hneT' : ∀ x, x ≠ c 1 → sT x = s x)
  (hcT' : (sT (c 1) : ℕ) = s (c 1) + 1)

variable (N) in
/-- The map of the pinch. -/
noncomputable def pinchMap :
    StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D.resolution r) :=
  (h.pinchSlab hr hD).map (D.isDualWeb_resolution N r) (D.isDualWeb_resolution N r)

variable (N) in
/-- Up at the last crossing and through the pinch. -/
noncomputable def sectionMap :
    StateSpace N ℤ (D.resolution rA) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D.resolution r) :=
  (h.pinchMap N hr hD).comp (riseMap N hne hc)

variable (N) in
/-- Through the pinch and down at the last crossing. -/
noncomputable def retractMap :
    StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D.resolution rA) :=
  (fallMap N hne hc).comp (h.pinchMap N hr hD)

/-- The maps are those of the slab foams. -/
theorem map_sectionSlab : (h.sectionSlab hr hD hne hc).map (D.isDualWeb_resolution N rA)
      (D.isDualWeb_resolution N r) = h.sectionMap N hr hD hne hc ∧
    (h.retractSlab hr hD hne hc).map (D.isDualWeb_resolution N r)
      (D.isDualWeb_resolution N rA) = h.retractMap N hr hD hne hc := by
  constructor
  · rw [sectionSlab, SlabFoam.map_stack _ (D.isDualWeb_resolution N r), SlabFoam.map_toSlab]
    rfl
  · rw [retractSlab, SlabFoam.map_stack _ (D.isDualWeb_resolution N r), SlabFoam.map_toSlab]
    rfl

open Classical in
/-- The section followed by the step down squares to one. -/
theorem fallMap_sectionMap_sq (x : StateSpace N ℤ (D.resolution rA)) :
    fallMap N hne hc (h.sectionMap N hr hD hne hc
      (fallMap N hne hc (h.sectionMap N hr hD hne hc x))) = x := by
  have e : (fallMap N hne hc).comp (h.sectionMap N hr hD hne hc) =
      ((h.sectionSlab hr hD hne hc).stack (fallSlab hne hc)).map (D.isDualWeb_resolution N rA)
        (D.isDualWeb_resolution N rA) := by
    rw [SlabFoam.map_stack _ (D.isDualWeb_resolution N r), SlabFoam.map_toSlab,
      (h.map_sectionSlab hr hD hne hc).1]
    rfl
  have := LinearMap.congr_fun (SlabFoam.map_eq_id (D.isDualWeb_resolution N rA) (W :=
    ((h.sectionSlab hr hD hne hc).stack (fallSlab hne hc)).stack
      ((h.sectionSlab hr hD hne hc).stack (fallSlab hne hc)))
    fun γ γ' hγ _ => h.colourMatrix_section_sq hr hD hne hc hγ) x
  rw [SlabFoam.map_stack _ (D.isDualWeb_resolution N rA), ← e] at this
  exact this

/-- The section followed by the retraction is zero. -/
theorem retractMap_sectionMap (x : StateSpace N ℤ (D.resolution rA)) :
    h.retractMap N hr hD hne hc (h.sectionMap N hr hD hne hc x) = 0 := by
  obtain ⟨e₁, e₂⟩ := h.map_sectionSlab (N := N) hr hD hne hc
  rw [← e₁, ← e₂, ← LinearMap.comp_apply, ← SlabFoam.map_stack]
  obtain ⟨v, rfl⟩ := classOfVector_surjective x
  rw [SlabFoam.map_classOfVector_eq_zero_iff]
  funext δ
  refine Finset.sum_eq_zero fun γ _ => ?_
  by_cases hγ : (D.resolution rA).IsColouring γ
  · exact mul_eq_zero_of_right _ ((h.colourMatrix_retract_section hr hD hne hc hγ).1 δ)
  · exact mul_eq_zero_of_left (eq_zero_of_mem_colourLattice v.2 hγ) _

open Classical in
/-- With a detour at the middle crossing the section and the retraction square to one. -/
theorem detour_sq (x : StateSpace N ℤ (D.resolution rA)) :
    h.retractMap N hr hD hne hc (fallMap N hneT hcT (riseMap N hneT hcT
      (h.sectionMap N hr hD hne hc (h.retractMap N hr hD hne hc (fallMap N hneT hcT
        (riseMap N hneT hcT (h.sectionMap N hr hD hne hc x))))))) = x := by
  obtain ⟨e₁, e₂⟩ := h.map_sectionSlab (N := N) hr hD hne hc
  have e : (h.detourSlab hr hD hne hc hneT hcT).map (D.isDualWeb_resolution N rA)
      (D.isDualWeb_resolution N rA) = (h.retractMap N hr hD hne hc).comp
        (((fallMap N hneT hcT).comp (riseMap N hneT hcT)).comp (h.sectionMap N hr hD hne hc)) := by
    rw [detourSlab, SlabFoam.map_stack _ (D.isDualWeb_resolution N r),
      SlabFoam.map_stack _ (D.isDualWeb_resolution N r),
      SlabFoam.map_stack _ (D.isDualWeb_resolution N rT), SlabFoam.map_toSlab,
      SlabFoam.map_toSlab, e₁, e₂]
    rfl
  have := LinearMap.congr_fun (SlabFoam.map_eq_id (D.isDualWeb_resolution N rA)
    (W := (h.detourSlab hr hD hne hc hneT hcT).stack (h.detourSlab hr hD hne hc hneT hcT))
    fun γ γ' hγ _ => h.colourMatrix_detour_sq hr hD hne hc hneT hcT hγ) x
  rw [SlabFoam.map_stack _ (D.isDualWeb_resolution N rA), e] at this
  simpa only [LinearMap.comp_apply, LinearMap.id_apply] using this

/-- The step down and the retraction tell the classes apart. -/
theorem eq_zero_of_middle {x : StateSpace N ℤ (D.resolution r)} (h₁ : fallMap N hne hc x = 0)
    (h₂ : h.retractMap N hr hD hne hc x = 0) : x = 0 := by
  obtain ⟨v, rfl⟩ := classOfVector_surjective x
  rw [fallMap, ← SlabFoam.map_toSlab (D.isDualWeb_resolution N r) (D.isDualWeb_resolution N rA),
    SlabFoam.map_classOfVector_eq_zero_iff] at h₁
  rw [← (h.map_sectionSlab hr hD hne hc).2, SlabFoam.map_classOfVector_eq_zero_iff] at h₂
  rw [show v = 0 from Subtype.ext (h.eq_zero_of_vecMul_middle hr hD hne hc
    (fun _ hγ => eq_zero_of_mem_colourLattice v.2 hγ) h₁ h₂), map_zero]

/-- **The splitting at one middle corner.** -/
noncomputable def middleSplit :
    MiddleSplit (SymPoly N ℤ) (StateSpace N ℤ (D.resolution rA))
      (StateSpace N ℤ (D.resolution r)) (StateSpace N ℤ (D.resolution rT)) where
  r := fallMap N hne hc
  π := h.retractMap N hr hD hne hc
  g := (h.sectionMap N hr hD hne hc).comp
    ((fallMap N hne hc).comp (h.sectionMap N hr hD hne hc))
  ι := (riseMap N hneT hcT).comp (h.sectionMap N hr hD hne hc)
  d := fallMap N hneT hcT
  r_g a := h.fallMap_sectionMap_sq hr hD hne hc a
  π_g _ := h.retractMap_sectionMap hr hD hne hc _
  sq a := h.detour_sq hr hD hne hc hneT hcT a
  eq_zero _ h₁ h₂ := h.eq_zero_of_middle hr hD hne hc h₁ h₂

/-- The section lowers the degree by one. -/
theorem sectionMap_mem_part {j : ℤ} {x : StateSpace N ℤ (D.resolution rA)}
    (hx : x ∈ StateSpace.part N ℤ (D.resolution rA) j) :
    h.sectionMap N hr hD hne hc x ∈ StateSpace.part N ℤ (D.resolution r) (j - 1) := by
  rw [show j - 1 = j + 1 + -2 by ring]
  exact SlabFoam.map_mem_part (D.isDualWeb_resolution N r) (D.isDualWeb_resolution N r)
    (h.hasWeightDegree_pinchSlab hr hD) (riseMap_mem_part hne hc hx)

/-- So does the retraction. -/
theorem retractMap_mem_part {j : ℤ} {x : StateSpace N ℤ (D.resolution r)}
    (hx : x ∈ StateSpace.part N ℤ (D.resolution r) j) :
    h.retractMap N hr hD hne hc x ∈ StateSpace.part N ℤ (D.resolution rA) (j - 1) := by
  rw [show j - 1 = j + -2 + 1 by ring]
  exact fallMap_mem_part hne hc (SlabFoam.map_mem_part (D.isDualWeb_resolution N r)
    (D.isDualWeb_resolution N r) (h.hasWeightDegree_pinchSlab hr hD) hx)

/-- The part under all three lowers the degree by one. -/
theorem upper_mem_part {j : ℤ} {x : StateSpace N ℤ (D.resolution r)}
    (hx : x ∈ StateSpace.part N ℤ (D.resolution r) j) :
    (h.middleSplit (N := N) hr hD hne hc hneT hcT).upper x ∈
      StateSpace.part N ℤ (D.resolution rT) (j - 1) := by
  have m := riseMap_mem_part (N := N) hneT hcT (h.sectionMap_mem_part hr hD hne hc
    (h.retractMap_mem_part hr hD hne hc (fallMap_mem_part (N := N) hneT hcT
      (riseMap_mem_part (N := N) hneT hcT (h.sectionMap_mem_part hr hD hne hc
        (h.retractMap_mem_part hr hD hne hc hx))))))
  rw [show j - 1 - 1 + 1 + 1 - 1 - 1 + 1 = j - 1 by ring] at m
  simpa only [middleSplit, MiddleSplit.upper, LinearMap.comp_apply] using m

section Natural

variable {d : Fin D.numCrossings} (hd : ∀ i, c i ≠ d) (u : D.IsStepAt d r s)

include hd in
/-- **The pinch commutes with the steps at the other crossings.** -/
theorem pinchMap_stepFoam_comm (x : StateSpace N ℤ (D.resolution r)) :
    StateSpace.foamMap N ℤ (D.stepFoam u) (h.pinchMap N hr hD x) =
      h.pinchMap N hs hD (StateSpace.foamMap N ℤ (D.stepFoam u) x) := by
  have hW := h.isThinning_digon hr hD
  have hW' := h.isThinning_digon hs hD
  have hflow : ∀ x, (D.digonThickness l c s x : ℤ) - D.digonThickness l c r x =
      (D.pieceThickness s x : ℤ) - D.pieceThickness r x := fun x => by
    rw [digonThickness, digonThickness,
      shiftThickness_eq h.injective (isLocalWalk_digon l) (D.isThinning_pieceThickness s)
        (hs.pieceThickness_eq hD),
      shiftThickness_eq h.injective (isLocalWalk_digon l) (D.isThinning_pieceThickness r)
        (hr.pieceThickness_eq hD)]
    exact add_sub_add_right_eq_sub _ _ _
  rw [pinchMap, pinchMap, pinchSlab, pinchSlab,
    SlabFoam.map_stack _ (isDualWeb_pieceWeb hW N),
    SlabFoam.map_stack _ (isDualWeb_pieceWeb hW' N), LinearMap.comp_apply, LinearMap.comp_apply]
  exact foamMap_slab_stepFoam_comm₂ (hg := hW) (hg' := hW') u u u hflow
    (h.isCycleStep_digon hr hD) (h.isCycleStep_digon hs hD) (h.isCycleStep_digon hr hD).symm
    (h.isCycleStep_digon hs hD).symm 1 1 (fun i j hj => digonCycle_ne_node hd i j hj)
    (fun i j hj => digonCycle_ne_node hd i.rev j hj)
    (h.hasExits_digon hr hD (D.isThinning_pieceThickness r) hW).1
    (h.hasExits_digon hr hD hW (D.isThinning_pieceThickness r)).2 (D.isDualWeb_resolution N r)
    (D.isDualWeb_resolution N s) (isDualWeb_pieceWeb hW N) (isDualWeb_pieceWeb hW' N)
    (D.isDualWeb_resolution N r) (D.isDualWeb_resolution N s) x

include hd in
/-- The section commutes with the steps at the other crossings. -/
theorem sectionMap_stepFoam_comm (uA : D.IsStepAt d rA sA)
    (x : StateSpace N ℤ (D.resolution rA)) :
    StateSpace.foamMap N ℤ (D.stepFoam u) (h.sectionMap N hr hD hne hc x) =
      h.sectionMap N hs hD hne' hc' (StateSpace.foamMap N ℤ (D.stepFoam uA) x) := by
  simp only [sectionMap, LinearMap.comp_apply]
  rw [h.pinchMap_stepFoam_comm hr hs hD hd u, foamMap_stepFoam_riseMap (hd 2) hne hc hne' hc' u uA]

include hd in
/-- The retraction commutes with the steps at the other crossings. -/
theorem retractMap_stepFoam_comm (uA : D.IsStepAt d rA sA)
    (x : StateSpace N ℤ (D.resolution r)) :
    StateSpace.foamMap N ℤ (D.stepFoam uA) (h.retractMap N hr hD hne hc x) =
      h.retractMap N hs hD hne' hc' (StateSpace.foamMap N ℤ (D.stepFoam u) x) := by
  simp only [retractMap, LinearMap.comp_apply]
  rw [foamMap_stepFoam_fallMap (hd 2) hne hc hne' hc' u uA, h.pinchMap_stepFoam_comm hr hs hD hd u]

include hd in
/-- **The splitting is natural.** -/
theorem middleSplit_stepFoam_comm
    (uA : D.IsStepAt d rA sA) (uT : D.IsStepAt d rT sT) :
    (∀ x, StateSpace.foamMap N ℤ (D.stepFoam u)
        ((h.middleSplit (N := N) hr hD hne hc hneT hcT).g x) =
      (h.middleSplit (N := N) hs hD hne' hc' hneT' hcT').g
        (StateSpace.foamMap N ℤ (D.stepFoam uA) x)) ∧
    ∀ x, StateSpace.foamMap N ℤ (D.stepFoam uT)
        ((h.middleSplit (N := N) hr hD hne hc hneT hcT).upper x) =
      (h.middleSplit (N := N) hs hD hne' hc' hneT' hcT').upper
        (StateSpace.foamMap N ℤ (D.stepFoam u) x) := by
  have sec := h.sectionMap_stepFoam_comm (N := N) hr hs hD hne hc hne' hc' hd u uA
  have ret := h.retractMap_stepFoam_comm (N := N) hr hs hD hne hc hne' hc' hd u uA
  have down := foamMap_stepFoam_fallMap (N := N) (hd 2) hne hc hne' hc' u uA
  have down' := foamMap_stepFoam_fallMap (N := N) (hd 1) hneT hcT hneT' hcT' uT u
  have up := foamMap_stepFoam_riseMap (N := N) (hd 1) hneT hcT hneT' hcT' uT u
  refine ⟨fun x => ?_, fun x => ?_⟩
  · simp only [middleSplit, LinearMap.comp_apply]
    rw [sec, down, sec]
  · simp only [middleSplit, MiddleSplit.upper, LinearMap.comp_apply]
    rw [up, sec, ret, down', up, sec, ret]

end Natural

omit hne' hc' in
/-- The middle corner over a step at the last crossing. -/
theorem isMiddleCorner_of_step {z z' : D.State} (hD : D.IsUncoloured) (hp : D.IsPositive (c 2))
    (u : D.IsStepAt (c 2) z z') (ha : (z (c 0) : ℕ) = 1) (hb : (z (c 1) : ℕ) = 0) :
    IsMiddleCorner c z := by
  refine ⟨ha, hb, ?_⟩
  have h₁ : (z (c 2) : ℕ) = z' (c 2) + 1 := (if_pos hp).mp u.2
  have h₂ : (z (c 2) : ℕ) < min (D.leftColour (c 2)) (D.rightColour (c 2)) + 1 := (z (c 2)).isLt
  have ea : D.leftColour (c 2) = 1 := hD _
  omega

variable (N) in
/-- **The natural sections** of the step at the last crossing. -/
noncomputable def naturalSection (hD : D.IsUncoloured) (hpos : D.IsPositive (c 2)) :
    NaturalSection D N ℤ (c 0) (c 1) (c 2) where
  ne := h.ne.2.1
  G u ha hb :=
    (h.sectionMap N (isMiddleCorner_of_step hD hpos u ha hb) hD (fun x hx => (u.1 x hx).symm)
      ((if_pos hpos).mp u.2)).comp
      ((fallMap N (fun x hx => (u.1 x hx).symm) ((if_pos hpos).mp u.2)).comp
        (h.sectionMap N (isMiddleCorner_of_step hD hpos u ha hb) hD (fun x hx => (u.1 x hx).symm)
          ((if_pos hpos).mp u.2)))
  step_G u ha hb x := by
    rw [foamMap_stepFoam_eq_fallMap hpos]
    exact h.fallMap_sectionMap_sq (isMiddleCorner_of_step hD hpos u ha hb) hD _ _ x
  G_step := fun {d} h₀ h₁ h₂ {z z' w w'} hz hw ha hb ha' hb' k k' x => by
    have hd : ∀ i, c i ≠ d := by
      intro i
      fin_cases i
      exacts [h₀.symm, h₁.symm, h₂.symm]
    have hr := isMiddleCorner_of_step hD hpos hz ha hb
    have hs := isMiddleCorner_of_step hD hpos hw ha' hb'
    simp only [LinearMap.comp_apply]
    rw [h.sectionMap_stepFoam_comm hr hs hD _ _ _ _ hd k k',
      foamMap_stepFoam_fallMap (hd 2) _ _ _ _ k k',
      h.sectionMap_stepFoam_comm hr hs hD _ _ _ _ hd k k']
  G_mem_part := fun {z z'} u ha hb {j x} hx => by
    have hr := isMiddleCorner_of_step hD hpos u ha hb
    have := h.sectionMap_mem_part (N := N) hr hD (fun x hx => (u.1 x hx).symm)
      ((if_pos hpos).mp u.2) (fallMap_mem_part (fun x hx => (u.1 x hx).symm)
        ((if_pos hpos).mp u.2) (h.sectionMap_mem_part (N := N) hr hD
          (fun x hx => (u.1 x hx).symm) ((if_pos hpos).mp u.2) hx))
    rwa [D.stateShift_step N u, show j - (D.stateShift N z - 1) - 1 + 1 - 1 =
      j - D.stateShift N z by ring] at this

end IsBraidTriangle

section Cube

variable {p q : ℕ} (hD : ∀ x, D.colour x = 1) (e : Fin p ⊕ Fin q ≃ Fin D.numCrossings)
  (ι : Fin 3 ↪ Fin q) {l : Bool} (hpos : ∀ i, D.IsPositive (e (.inr (ι i))))
  (h : D.IsBraidTriangle l fun i => e (.inr (ι i))) (o : Fin p → Fin 2)

/-- The corner of the outer crossings is a middle corner. -/
theorem isMiddleCorner_choice :
    IsMiddleCorner (fun i => e (.inr (ι i))) (splitState hD e (o, BraidCorner.ac.choice ι)) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [val_splitState] <;> simp [BraidCorner.mask]

include hpos in
/-- An edge of the cube lowers one choice by one. -/
theorem fall_drop {i : Fin 3} {x y : BraidCorner} (hxy : BraidCorner.IsDrop i x y) :
    (∀ z, z ≠ e (.inr (ι i)) →
        splitState hD e (o, x.choice ι) z = splitState hD e (o, y.choice ι) z) ∧
      (splitState hD e (o, x.choice ι) (e (.inr (ι i))) : ℕ) =
        splitState hD e (o, y.choice ι) (e (.inr (ι i))) + 1 :=
  ⟨fun z hz => ((isStepAt_drop hpos hxy).1 z hz).symm,
    (if_pos (hpos i)).mp (isStepAt_drop hpos hxy).2⟩

open BraidCorner in
/-- The splitting of one cube. -/
noncomputable def cubeMiddle :
    MiddleSplit (SymPoly N ℤ) (CornerSpace hD e ι N ℤ o .a) (CornerSpace hD e ι N ℤ o .ac)
      (CornerSpace hD e ι N ℤ o .abc) :=
  h.middleSplit (isMiddleCorner_choice hD e ι o) hD
    (fall_drop hD e ι hpos o (show IsDrop 2 ac .a by decide)).1
    (fall_drop hD e ι hpos o (show IsDrop 2 ac .a by decide)).2
    (fall_drop hD e ι hpos o (show IsDrop 1 abc ac by decide)).1
    (fall_drop hD e ι hpos o (show IsDrop 1 abc ac by decide)).2

open BraidCorner in
/-- The steps of one cube are the maps of its splitting. -/
theorem cubeMap_cubeMiddle :
    cubeMap N ℤ hpos (o := o) (show IsDrop 2 ac .a by decide) =
        (cubeMiddle (N := N) hD e ι hpos h o).r ∧
      cubeMap N ℤ hpos (o := o) (show IsDrop 1 abc ac by decide) =
        (cubeMiddle (N := N) hD e ι hpos h o).d :=
  ⟨foamMap_stepFoam_eq_fallMap (hpos 2) _, foamMap_stepFoam_eq_fallMap (hpos 1) _⟩

open BraidCorner in
/-- The splittings of the cubes commute with the steps at the outer crossings. -/
theorem cubeMiddle_stepFoam_comm {c : Fin p} {o o' : Fin p → Fin 2}
    (u : D.IsStepAt (e (.inl c)) (splitState hD e (o, ac.choice ι))
      (splitState hD e (o', ac.choice ι)))
    (uA : D.IsStepAt (e (.inl c)) (splitState hD e (o, BraidCorner.a.choice ι))
      (splitState hD e (o', BraidCorner.a.choice ι)))
    (uT : D.IsStepAt (e (.inl c)) (splitState hD e (o, abc.choice ι))
      (splitState hD e (o', abc.choice ι))) :
    (∀ x, StateSpace.foamMap N ℤ (D.stepFoam u) ((cubeMiddle (N := N) hD e ι hpos h o).g x) =
        (cubeMiddle (N := N) hD e ι hpos h o').g (StateSpace.foamMap N ℤ (D.stepFoam uA) x)) ∧
      ∀ x,
        StateSpace.foamMap N ℤ (D.stepFoam uT) ((cubeMiddle (N := N) hD e ι hpos h o).upper x) =
          (cubeMiddle (N := N) hD e ι hpos h o').upper
            (StateSpace.foamMap N ℤ (D.stepFoam u) x) :=
  h.middleSplit_stepFoam_comm (isMiddleCorner_choice hD e ι o) (isMiddleCorner_choice hD e ι o')
    hD (fall_drop hD e ι hpos o (show IsDrop 2 ac .a by decide)).1
    (fall_drop hD e ι hpos o (show IsDrop 2 ac .a by decide)).2
    (fall_drop hD e ι hpos o (show IsDrop 1 abc ac by decide)).1
    (fall_drop hD e ι hpos o (show IsDrop 1 abc ac by decide)).2
    (fall_drop hD e ι hpos o' (show IsDrop 2 ac .a by decide)).1
    (fall_drop hD e ι hpos o' (show IsDrop 2 ac .a by decide)).2
    (fall_drop hD e ι hpos o' (show IsDrop 1 abc ac by decide)).1
    (fall_drop hD e ι hpos o' (show IsDrop 1 abc ac by decide)).2
    (fun i => e.injective.ne (by simp)) u uA uT

variable (N) in
open BraidCorner in
/-- **The splitting of the cubes of a triangle.** -/
noncomputable def IsBraidTriangle.cubeSplitting :
    CubeSplitting (hD := hD) (e := e) (ι := ι) N ℤ hpos where
  G o := (cubeMiddle (N := N) hD e ι hpos h o).g
  H o := (cubeMiddle (N := N) hD e ι hpos h o).upper
  acC_G o a := by
    rw [(cubeMap_cubeMiddle (N := N) hD e ι hpos h o).1]
    generalize cubeMiddle (N := N) hD e ι hpos h o = S
    exact S.r_g a
  H_G o a := by
    generalize cubeMiddle (N := N) hD e ι hpos h o = S
    exact S.upper_g a
  H_abcB_H o a := by
    rw [(cubeMap_cubeMiddle (N := N) hD e ι hpos h o).2]
    generalize cubeMiddle (N := N) hD e ι hpos h o = S
    exact S.upper_d_upper a
  complete o a := by
    rw [(cubeMap_cubeMiddle (N := N) hD e ι hpos h o).1,
      (cubeMap_cubeMiddle (N := N) hD e ι hpos h o).2]
    generalize cubeMiddle (N := N) hD e ι hpos h o = S
    exact S.complete a
  natural := by
    refine ⟨isNaturalPart_of_steps hD e ι N ℤ _ (fun o j a ha => ?_) fun c o o' hs hs' a => ?_,
      isNaturalPart_of_steps hD e ι N ℤ _ (fun o j a ha => ?_) fun c o o' hs hs' a => ?_⟩
    · have u := isStepAt_drop (hD := hD) (o := o) hpos (show IsDrop 2 ac .a by decide)
      exact (h.naturalSection N hD (hpos 2)).G_mem_part u
        ((isMiddleCorner_choice hD e ι o).first) ((isMiddleCorner_choice hD e ι o).second) ha
    · exact ((cubeMiddle_stepFoam_comm hD e ι hpos h hs' hs
        ((isStepAt_outer_iff hD e).2 ((isStepAt_outer_iff hD e).1 hs))).1 a).symm
    · obtain ⟨hne, hc⟩ := fall_drop hD e ι hpos o (show IsDrop 2 ac .a by decide)
      obtain ⟨hneT, hcT⟩ := fall_drop hD e ι hpos o (show IsDrop 1 abc ac by decide)
      have m : (cubeMiddle (N := N) hD e ι hpos h o).upper a ∈ _ :=
        h.upper_mem_part (isMiddleCorner_choice hD e ι o) hD hne hc hneT hcT ha
      rw [D.stateShift_step N (isStepAt_drop (hD := hD) (o := o) hpos
        (show IsDrop 1 abc ac by decide))] at m
      show _ ∈ StateSpace.part N ℤ _ (j - D.stateShift N _)
      rwa [sub_sub, sub_add_cancel] at m
    · exact ((cubeMiddle_stepFoam_comm hD e ι hpos h hs
        ((isStepAt_outer_iff hD e).2 ((isStepAt_outer_iff hD e).1 hs)) hs').2 a).symm

end Cube

end DrawnDiagram

end GlFoam
