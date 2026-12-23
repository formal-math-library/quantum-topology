/-
The foam complexes of diagrams moved by affine maps.
-/
import Canon.FoamCategories.Lasagna.LinkHomology
import Canon.Lemmas.FloerLinks.Moved.Plane
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneRenamed
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceWebSplitting

/-!
# The complex of a moved diagram

An oriented affine map of the plane gives an isomorphism of the foam complexes of a diagram and of
the moved diagram that keeps both degrees, so chain maps and homotopies are carried along.

* `FloerLinks.OrientedAffine.stateSpaceEquiv`: the isomorphisms of state spaces.
* `FloerLinks.OrientedAffine.chainEquiv`: the isomorphism of the chains.
* `FloerLinks.OrientedAffine.chainMap`: the carried chain map.
* `FloerLinks.OrientedAffine.isHomotopyInverse_chainMap`: homotopy inverses stay so.
-/

open GlFoam FoamCat

noncomputable section

namespace FloerLinks

namespace OrientedAffine

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable (A : OrientedAffine) (N : ℕ) (D : DrawnDiagram)

/-- The isomorphism of the state spaces of corresponding resolutions. -/
def stateSpaceEquiv (r : D.State) :
    StateSpace N ℤ (D.resolution r) ≃ₗ[SymPoly N ℤ]
      StateSpace N ℤ ((A.diagram D).resolution (A.stateEquiv D r)) :=
  renameEquiv (DrawnDiagram.isDualWeb_resolution D N r)
    (DrawnDiagram.isDualWeb_resolution (A.diagram D) N _) (A.isRenaming_resolution D r)

/-- The isomorphism keeps the degrees. -/
theorem stateSpaceEquiv_mem_part (r : D.State) (j : ℤ) (x : StateSpace N ℤ (D.resolution r)) :
    A.stateSpaceEquiv N D r x ∈
        StateSpace.part N ℤ ((A.diagram D).resolution (A.stateEquiv D r)) j ↔
      x ∈ StateSpace.part N ℤ (D.resolution r) j := by
  rw [← map_part_renameEquiv (DrawnDiagram.isDualWeb_resolution D N r)
    (DrawnDiagram.isDualWeb_resolution (A.diagram D) N _) (A.isRenaming_resolution D r) j]
  exact ⟨fun ⟨y, hy, e⟩ => (A.stateSpaceEquiv N D r).injective e ▸ hy, fun h => ⟨x, h, rfl⟩⟩

/-- Corresponding states have one homological degree. -/
theorem stateDegree_stateEquiv (r : D.State) :
    (A.diagram D).stateDegree (A.stateEquiv D r) = D.stateDegree r := by
  refine congrArg Neg.neg (Finset.sum_congr rfl fun c _ => ?_)
  classical
  exact congrArg (· * ((r c : ℕ) : ℤ)) (if_congr (A.isPositive_diagram D c) rfl rfl)

/-- Corresponding states have one power of `q`. -/
theorem stateShift_stateEquiv (r : D.State) :
    (A.diagram D).stateShift N (A.stateEquiv D r) = D.stateShift N r := by
  refine Finset.sum_congr rfl fun c _ => ?_
  classical
  refine congrArg₂ (· * ·) (if_congr (A.isPositive_diagram D c) rfl rfl)
    (congrArg (· + ((r c : ℕ) : ℤ)) ?_)
  show DrawnDiagram.baseShift _ N c = _
  unfold DrawnDiagram.baseShift
  rw [A.leftColour_diagram, A.rightColour_diagram]

/-- Corresponding steps. -/
theorem isStepAt_iff (c : Fin D.numCrossings) (r r' : D.State) :
    (A.diagram D).IsStepAt c (A.stateEquiv D r) (A.stateEquiv D r') ↔ D.IsStepAt c r r' := by
  classical
  refine and_congr (forall₂_congr fun d _ => ?_) ?_
  · rw [Fin.ext_iff, Fin.ext_iff, A.val_stateEquiv, A.val_stateEquiv]
  · refine Iff.of_eq ?_
    exact if_congr (A.isPositive_diagram D c) rfl rfl

/-- Moving commutes with the middles of quadrilaterals. -/
theorem map_quadCentre (P : Fin 4 → ℝ × ℝ) :
    A.map (quadCentre P) = quadCentre fun j => A.map (P j) := by
  have h : ∀ a b c d : ℝ × ℝ, (1 / 4 : ℝ) • (a + b + c + d) =
      (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (a + b) + (1 / 2 : ℝ) • (c + d)) := fun a b c d => by module
  simp only [quadCentre, h, A.map_half]

/-- Membranes round corresponding quadrilaterals have corresponding maps. -/
theorem foamMap_membrane {r r' : D.State} {P Q : Fin 4 → ℝ × ℝ}
    (h : IsSquareStep (D.resolution r) (D.resolution r') P)
    (h' : IsSquareStep ((A.diagram D).resolution (A.stateEquiv D r))
      ((A.diagram D).resolution (A.stateEquiv D r')) Q) (hQ : ∀ j, A.map (P j) = Q j)
    (x : StateSpace N ℤ (D.resolution r)) :
    StateSpace.foamMap N ℤ (FoamBetween.membrane h') (A.stateSpaceEquiv N D r x) =
      A.stateSpaceEquiv N D r' (StateSpace.foamMap N ℤ (FoamBetween.membrane h) x) := by
  have hC : A.map (quadCentre P) = quadCentre Q := by
    rw [A.map_quadCentre, funext hQ]
  refine LinearMap.congr_fun (foamMap_comp_renameEquiv
    (DrawnDiagram.isDualWeb_resolution D N r) (DrawnDiagram.isDualWeb_resolution D N r')
    (DrawnDiagram.isDualWeb_resolution (A.diagram D) N _)
    (DrawnDiagram.isDualWeb_resolution (A.diagram D) N _)
    (A.isRenaming_resolution D r) (A.isRenaming_resolution D r') _ _
    (isRenamed_membrane h h' (A.isRenaming_resolution D r) (A.isRenaming_resolution D r') hQ hC
      fun j => ?_)) x
  rw [← hQ, ← hQ, ← hC, A.det2_map_diff, mul_pos_iff_of_pos_left A.scale_pos]

/-- The maps of corresponding steps correspond. -/
theorem foamMap_stepFoam {c : Fin D.numCrossings} {r r' : D.State} (h : D.IsStepAt c r r')
    (h' : (A.diagram D).IsStepAt c (A.stateEquiv D r) (A.stateEquiv D r'))
    (x : StateSpace N ℤ (D.resolution r)) :
    StateSpace.foamMap N ℤ ((A.diagram D).stepFoam h') (A.stateSpaceEquiv N D r x) =
      A.stateSpaceEquiv N D r' (StateSpace.foamMap N ℤ (D.stepFoam h) x) := by
  classical
  unfold DrawnDiagram.stepFoam
  by_cases hp : D.IsPositive c
  · rw [dif_pos hp, dif_pos ((A.isPositive_diagram D c).2 hp)]
    refine A.foamMap_membrane N D _ _ (fun j => ?_) x
    fin_cases j <;> simp [A.node_diagram]
  · rw [dif_neg hp, dif_neg (mt (A.isPositive_diagram D c).1 hp)]
    refine A.foamMap_membrane N D _ _ (fun j => ?_) x
    fin_cases j <;> simp [A.node_diagram]

/-- Corresponding parts of the differentials. -/
theorem transition_stateEquiv (r r' : D.State) (x : StateSpace N ℤ (D.resolution r)) :
    (A.diagram D).transition N ℤ (A.stateEquiv D r) (A.stateEquiv D r')
        (A.stateSpaceEquiv N D r x) =
      A.stateSpaceEquiv N D r' (D.transition N ℤ r r' x) := by
  classical
  simp only [DrawnDiagram.transition, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : D.IsStepAt c r r'
  · rw [dif_pos h, dif_pos ((A.isStepAt_iff D c r r').2 h)]
    simp only [LinearMap.smul_apply, map_zsmul]
    rw [A.foamMap_stepFoam N D h ((A.isStepAt_iff D c r r').2 h)]
    rfl
  · rw [dif_neg h, dif_neg (mt (A.isStepAt_iff D c r r').1 h)]
    simp

/-- The corresponding states of one degree. -/
def degreeEquiv (i : ℤ) :
    {r : D.State // D.stateDegree r = i} ≃
      {r : (A.diagram D).State // (A.diagram D).stateDegree r = i} :=
  (A.stateEquiv D).subtypeEquiv fun r => by rw [A.stateDegree_stateEquiv]

/-- The isomorphism of the chains. -/
def chainEquiv (i : ℤ) : D.Chain N ℤ i ≃ₗ[SymPoly N ℤ] (A.diagram D).Chain N ℤ i :=
  (LinearEquiv.piCongrRight fun r : {r : D.State // D.stateDegree r = i} =>
      A.stateSpaceEquiv N D r.1) ≪≫ₗ
    LinearEquiv.piCongrLeft (SymPoly N ℤ)
      (fun r : {r : (A.diagram D).State // (A.diagram D).stateDegree r = i} =>
        StateSpace N ℤ ((A.diagram D).resolution r.1))
      (A.degreeEquiv D i)

/-- The isomorphism at corresponding states. -/
theorem chainEquiv_apply (i : ℤ) (x : D.Chain N ℤ i)
    (r : {r : D.State // D.stateDegree r = i}) :
    A.chainEquiv N D i x (A.degreeEquiv D i r) = A.stateSpaceEquiv N D r.1 (x r) :=
  Equiv.piCongrLeft_apply_apply
    (fun r : {r : (A.diagram D).State // (A.diagram D).stateDegree r = i} =>
      StateSpace N ℤ ((A.diagram D).resolution r.1)) (A.degreeEquiv D i)
    (fun r => A.stateSpaceEquiv N D r.1 (x r)) r

/-- The isomorphism commutes with the differentials. -/
theorem differential_chainEquiv (i i' : ℤ) (x : D.Chain N ℤ i) :
    (A.diagram D).differential N ℤ i i' (A.chainEquiv N D i x) =
      A.chainEquiv N D i' (D.differential N ℤ i i' x) := by
  funext r'
  obtain ⟨r', rfl⟩ := (A.degreeEquiv D i').surjective r'
  rw [chainEquiv_apply]
  simp only [DrawnDiagram.differential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
  rw [← (A.degreeEquiv D i).sum_comp]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [chainEquiv_apply]
  exact A.transition_stateEquiv N D r.1 r'.1 (x r)

/-- The isomorphism keeps the pieces of each degree. -/
theorem chainEquiv_mem_chainPart (i j : ℤ) (x : D.Chain N ℤ i) :
    A.chainEquiv N D i x ∈ (A.diagram D).chainPart N ℤ i j ↔ x ∈ D.chainPart N ℤ i j := by
  simp only [DrawnDiagram.chainPart, Submodule.mem_pi, Set.mem_univ, true_implies]
  rw [(A.degreeEquiv D i).surjective.forall]
  refine forall_congr' fun r => ?_
  rw [chainEquiv_apply]
  rw [← A.stateSpaceEquiv_mem_part N D r.1, ← A.stateShift_stateEquiv N D r.1]
  rfl

/-- The inverse isomorphism commutes with the differentials. -/
theorem differential_chainEquiv_symm (i i' : ℤ) (y : (A.diagram D).Chain N ℤ i) :
    D.differential N ℤ i i' ((A.chainEquiv N D i).symm y) =
      (A.chainEquiv N D i').symm ((A.diagram D).differential N ℤ i i' y) := by
  rw [LinearEquiv.eq_symm_apply, ← differential_chainEquiv, LinearEquiv.apply_symm_apply]

variable {N D} {D' : DrawnDiagram} {d : ℤ}

/-- The chain map carried to the moved diagrams. -/
def chainMap (f : GradedChainMap N D D' d) :
    GradedChainMap N (A.diagram D) (A.diagram D') d where
  toFun i := (A.chainEquiv N D' i).toLinearMap ∘ₗ f.toFun i ∘ₗ
    (A.chainEquiv N D i).symm.toLinearMap
  comm i i' := LinearMap.ext fun y => by
    have h := LinearMap.congr_fun (f.comm i i') ((A.chainEquiv N D i).symm y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h ⊢
    rw [differential_chainEquiv, h, differential_chainEquiv_symm]
  shifts i j y hy := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [chainEquiv_mem_chainPart]
    refine f.shifts i j _ ?_
    rw [← A.chainEquiv_mem_chainPart N D i j, LinearEquiv.apply_symm_apply]
    exact hy

/-- **Homotopy inverses stay so.** -/
theorem isHomotopyInverse_chainMap {f : GradedChainMap N D D' 0}
    {g : GradedChainMap N D' D 0} (h : f.IsHomotopyInverse g) :
    (A.chainMap f).IsHomotopyInverse (A.chainMap g) := by
  have key : ∀ {E E' : DrawnDiagram} (u : GradedChainMap N E E' 0) (v : GradedChainMap N E' E 0),
      (∃ h : ∀ i i', E.Chain N ℤ i →ₗ[SymPoly N ℤ] E.Chain N ℤ i',
        (∀ i i', i' + 1 ≠ i → h i i' = 0) ∧
        (∀ i i' j, ∀ x ∈ E.chainPart N ℤ i j, h i i' x ∈ E.chainPart N ℤ i' j) ∧
        ∀ i, (v.toFun i).comp (u.toFun i) - LinearMap.id =
          (E.differential N ℤ (i - 1) i).comp (h i (i - 1)) +
            (h (i + 1) i).comp (E.differential N ℤ i (i + 1))) →
      ∃ h : ∀ i i', (A.diagram E).Chain N ℤ i →ₗ[SymPoly N ℤ] (A.diagram E).Chain N ℤ i',
        (∀ i i', i' + 1 ≠ i → h i i' = 0) ∧
        (∀ i i' j, ∀ x ∈ (A.diagram E).chainPart N ℤ i j,
          h i i' x ∈ (A.diagram E).chainPart N ℤ i' j) ∧
        ∀ i, ((A.chainMap v).toFun i).comp ((A.chainMap u).toFun i) - LinearMap.id =
          ((A.diagram E).differential N ℤ (i - 1) i).comp (h i (i - 1)) +
            (h (i + 1) i).comp ((A.diagram E).differential N ℤ i (i + 1)) := by
    rintro E E' u v ⟨k, h0, hpart, heq⟩
    refine ⟨fun i i' => (A.chainEquiv N E i').toLinearMap ∘ₗ k i i' ∘ₗ
        (A.chainEquiv N E i).symm.toLinearMap, fun i i' hne => by simp [h0 i i' hne],
      fun i i' j x hx => ?_, fun i => LinearMap.ext fun y => ?_⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [chainEquiv_mem_chainPart]
      refine hpart i i' j _ ?_
      rw [← A.chainEquiv_mem_chainPart N E i j, LinearEquiv.apply_symm_apply]
      exact hx
    · have e := congrArg (A.chainEquiv N E i)
        (LinearMap.congr_fun (heq i) ((A.chainEquiv N E i).symm y))
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.id_apply, map_sub, map_add, LinearEquiv.apply_symm_apply] at e
      simp only [chainMap, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.id_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      rw [e, differential_chainEquiv, ← differential_chainEquiv_symm]
  exact ⟨key f g h.1, key g f h.2⟩

end OrientedAffine

end FloerLinks

end
