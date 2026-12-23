/-
The maps of state spaces at a parallel bigon.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelMatrices
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceWebSplitting
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamMap

/-!
# Maps at a parallel bigon

The membrane at a crossing gives maps between its two resolutions in both directions, and the
pinch an endomorphism of degree minus two of the resolution with both thick webs.  Up, through the
pinch and down at one crossing is an involution, the two ways from one crossing to the other
compose to zero, and the maps down tell the classes apart.

* `GlFoam.DrawnDiagram.IsParallelBigon.roundMap_involutive`: the involutions.
* `GlFoam.DrawnDiagram.IsParallelBigon.crossMap_eq_zero`: the composite from one crossing to the
  other.
* `GlFoam.DrawnDiagram.IsParallelBigon.eq_zero_of_fallMap`: the classes told apart.
-/

namespace GlFoam

open FoamBetween

set_option maxSynthPendingDepth 3

namespace DrawnDiagram

variable {D : DrawnDiagram} {N : ℕ} {A B c c' : Fin D.numCrossings} {r r' r'' : D.State}

variable (N) in
/-- The map of the membrane from a resolution to the one a step above it at a crossing. -/
noncomputable def riseMap (hne : ∀ d, d ≠ c → r' d = r d) (hc : (r' c : ℕ) = r c + 1) :
    StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D.resolution r') :=
  StateSpace.foamMap N ℤ (FoamBetween.membrane (D.isSquareStep_resolution hne hc))

variable (N) in
/-- The map of the membrane from a resolution to the one a step below it at a crossing. -/
noncomputable def fallMap (hne : ∀ d, d ≠ c → r' d = r d) (hc : (r' c : ℕ) = r c + 1) :
    StateSpace N ℤ (D.resolution r') →ₗ[SymPoly N ℤ] StateSpace N ℤ (D.resolution r) :=
  StateSpace.foamMap N ℤ (FoamBetween.membrane (D.isSquareStep_resolution_symm hne hc))

/-- The map up has degree one. -/
theorem riseMap_mem_part (hne : ∀ d, d ≠ c → r' d = r d) (hc : (r' c : ℕ) = r c + 1) {j : ℤ}
    {x : StateSpace N ℤ (D.resolution r)} (hx : x ∈ StateSpace.part N ℤ (D.resolution r) j) :
    riseMap N hne hc x ∈ StateSpace.part N ℤ (D.resolution r') (j + 1) := by
  rw [riseMap, ← SlabFoam.map_toSlab (D.isDualWeb_resolution N r) (D.isDualWeb_resolution N r')]
  exact SlabFoam.map_mem_part _ _ (hasWeightDegree_membrane _ (.inl rfl) (.inl hc)) hx

/-- The map down has degree one. -/
theorem fallMap_mem_part (hne : ∀ d, d ≠ c → r' d = r d) (hc : (r' c : ℕ) = r c + 1) {j : ℤ}
    {x : StateSpace N ℤ (D.resolution r')} (hx : x ∈ StateSpace.part N ℤ (D.resolution r') j) :
    fallMap N hne hc x ∈ StateSpace.part N ℤ (D.resolution r) (j + 1) := by
  rw [fallMap, ← SlabFoam.map_toSlab (D.isDualWeb_resolution N r') (D.isDualWeb_resolution N r)]
  exact SlabFoam.map_mem_part _ _ (hasWeightDegree_membrane _ (.inr rfl) (.inr hc)) hx

namespace IsParallelBigon

variable (h : D.IsParallelBigon A B) (hD : ∀ e, D.colour e = 1) (hA : (r A : ℕ) = 1)
  (hB : (r B : ℕ) = 1)

variable (N) in
/-- The map of the pinch. -/
noncomputable def bigonPinchMap :
    StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D.resolution r) :=
  (h.pinch hD hA hB).map (D.isDualWeb_resolution N r) (D.isDualWeb_resolution N r)

/-- The pinch has degree minus two. -/
theorem bigonPinchMap_mem_part {j : ℤ} {x : StateSpace N ℤ (D.resolution r)}
    (hx : x ∈ StateSpace.part N ℤ (D.resolution r) j) :
    h.bigonPinchMap N hD hA hB x ∈ StateSpace.part N ℤ (D.resolution r) (j + -2) :=
  SlabFoam.map_mem_part _ _ (h.hasWeightDegree_pinch hD hA hB) hx

section Step

variable (hcc : c = A ∨ c = B) (hne : ∀ d, d ≠ c → r d = r' d) (hc : (r c : ℕ) = r' c + 1)

variable (N) in
/-- Up at a crossing, through the pinch and down again. -/
noncomputable def roundMap :
    StateSpace N ℤ (D.resolution r') →ₗ[SymPoly N ℤ] StateSpace N ℤ (D.resolution r') :=
  ((fallMap N hne hc).comp (h.bigonPinchMap N hD hA hB)).comp (riseMap N hne hc)

include hcc

open Classical in
/-- **The round trips are involutions.** -/
theorem roundMap_involutive :
    (h.roundMap N hD hA hB hne hc).comp (h.roundMap N hD hA hB hne hc) = LinearMap.id := by
  have hc' : (r' c : ℕ) = 0 := by
    have : (r c : ℕ) = 1 := by rcases hcc with rfl | rfl <;> assumption
    omega
  have fill := fun s : D.State => (D.isDualWeb_resolution N s).isFillable
  set up := (FoamBetween.membrane (D.isSquareStep_resolution hne hc)).toSlab
  set down := (FoamBetween.membrane (D.isSquareStep_resolution_symm hne hc)).toSlab
  set W := up.stack ((h.pinch hD hA hB).stack down)
  have e : h.roundMap N hD hA hB hne hc =
      W.map (D.isDualWeb_resolution N r') (D.isDualWeb_resolution N r') := by
    rw [SlabFoam.map_stack _ (D.isDualWeb_resolution N r) _ up ((h.pinch hD hA hB).stack down),
      SlabFoam.map_stack _ (D.isDualWeb_resolution N r) _ (h.pinch hD hA hB) down,
      SlabFoam.map_toSlab, SlabFoam.map_toSlab]
    rfl
  rw [e, ← SlabFoam.map_stack]
  refine SlabFoam.map_eq_id _ fun γ γ' hγ hγ' => ?_
  have hsq := h.roundTrip_sq (N := N) hD hA hB hcc (fun d hd => (hne d hd).symm) hc'
    (D.isSquareStep_resolution hne hc) (D.isSquareStep_resolution_symm hne hc) (.inl rfl)
    (.inr rfl) (D.hasIntegralSplitting_resolution N r')
  rw [← colourBlock_mul (fun _ _ _ hh => Matrix.mul_apply.trans (Finset.sum_eq_zero fun m _ => by
      rw [show (SlabFoam.colourMatrix N (h.pinch hD hA hB) *
          SlabFoam.colourMatrix N down) m _ = 0 from Matrix.mul_apply.trans
        (Finset.sum_eq_zero fun k _ => by
          rw [SlabFoam.colourMatrix_eq_zero down fun k' => hh k'.2, mul_zero]), mul_zero]))]
    at hsq
  rw [SlabFoam.colourMatrix_stack W W (fill r'),
    SlabFoam.colourMatrix_stack up _ (fill r),
    SlabFoam.colourMatrix_stack (h.pinch hD hA hB) down (fill r)]
  exact (congrFun (congrFun hsq ⟨γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩)
    ⟨γ', Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ'⟩⟩).trans (by
      simp only [Matrix.one_apply]
      exact ite_congr (propext Subtype.mk_eq_mk) (fun _ => rfl) fun _ => rfl)

end Step

section Cross

variable (hcc : c = A ∨ c = B) (hne : ∀ d, d ≠ c → r d = r' d) (hc : (r c : ℕ) = r' c + 1)
  (hcc' : c' = A ∨ c' = B) (hne' : ∀ d, d ≠ c' → r d = r'' d) (hc' : (r c' : ℕ) = r'' c' + 1)
include hcc hcc'

/-- **From one smoothed crossing to the other** by the pinch twice is zero. -/
theorem crossMap_eq_zero :
    ((fallMap N hne' hc').comp (h.bigonPinchMap N hD hA hB)).comp
      ((h.bigonPinchMap N hD hA hB).comp (riseMap N hne hc)) = 0 := by
  have hz : (r' c : ℕ) = 0 := by
    have : (r c : ℕ) = 1 := by rcases hcc with rfl | rfl <;> assumption
    omega
  have hz' : (r'' c' : ℕ) = 0 := by
    have : (r c' : ℕ) = 1 := by rcases hcc' with rfl | rfl <;> assumption
    omega
  set up := (FoamBetween.membrane (D.isSquareStep_resolution hne hc)).toSlab
  set down := (FoamBetween.membrane (D.isSquareStep_resolution_symm hne' hc')).toSlab
  rw [fallMap, riseMap, ← SlabFoam.map_toSlab (D.isDualWeb_resolution N r) (D.isDualWeb_resolution N r''),
    ← SlabFoam.map_toSlab (D.isDualWeb_resolution N r') (D.isDualWeb_resolution N r), bigonPinchMap,
    ← SlabFoam.map_stack, ← SlabFoam.map_stack, ← SlabFoam.map_stack]
  refine LinearMap.ext fun x => ?_
  obtain ⟨v, rfl⟩ := classOfVector_surjective x
  rw [LinearMap.zero_apply, SlabFoam.map_classOfVector_eq_zero_iff,
    SlabFoam.colourMatrix_stack _ _ (isFillable_resolution r),
    SlabFoam.colourMatrix_stack _ _ (isFillable_resolution r),
    SlabFoam.colourMatrix_stack _ _ (isFillable_resolution r),
    h.crossing_eq_zero hD hA hB hcc hcc' (fun d hd => (hne d hd).symm) hz
      (fun d hd => (hne' d hd).symm) hz' _ _ (D.isSquareStep_resolution hne' hc')
      (D.isSquareStep_resolution_symm hne hc) (.inl rfl) (.inr rfl) (.inl rfl) (.inr rfl)
      (D.hasIntegralSplitting_resolution N r'), Matrix.vecMul_zero]

/-- **The maps down tell the classes apart.** -/
theorem eq_zero_of_fallMap {x : StateSpace N ℤ (D.resolution r)} (h₁ : fallMap N hne hc x = 0)
    (h₂ : fallMap N hne' hc' (h.bigonPinchMap N hD hA hB x) = 0) : x = 0 := by
  have hz : (r' c : ℕ) = 0 := by
    have : (r c : ℕ) = 1 := by rcases hcc with rfl | rfl <;> assumption
    omega
  have hz' : (r'' c' : ℕ) = 0 := by
    have : (r c' : ℕ) = 1 := by rcases hcc' with rfl | rfl <;> assumption
    omega
  obtain ⟨v, rfl⟩ := classOfVector_surjective x
  rw [fallMap, ← SlabFoam.map_toSlab (D.isDualWeb_resolution N r) (D.isDualWeb_resolution N r'),
    SlabFoam.map_classOfVector_eq_zero_iff] at h₁
  rw [fallMap, ← SlabFoam.map_toSlab (D.isDualWeb_resolution N r) (D.isDualWeb_resolution N r''),
    bigonPinchMap, ← LinearMap.comp_apply, ← SlabFoam.map_stack,
    SlabFoam.map_classOfVector_eq_zero_iff,
    SlabFoam.colourMatrix_stack _ _ (isFillable_resolution r)] at h₂
  rw [show v = 0 from Subtype.ext (h.eq_zero_of_vecMul hD hA hB hcc hcc'
    (fun d hd => (hne d hd).symm) hz (fun d hd => (hne' d hd).symm) hz' _ _
    (fun _ hγ => eq_zero_of_mem_colourLattice v.2 hγ) h₁ h₂), map_zero]

end Cross

end IsParallelBigon

end DrawnDiagram

end GlFoam
