/-
The turn at a middle corner of a braid-like third move is invertible.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdMiddleMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdTurn

/-!
# The way back from a turn

Up at the first crossing and down by the retraction leads back from a turn.  It keeps the degrees,
is injective and with the turn squares to one on both sides, so the turns of the natural sections
of a triangle have maps back.

* `GlFoam.DrawnDiagram.IsBraidTriangle.turnBackMap`: the way back.
* `GlFoam.DrawnDiagram.IsBraidTriangle.turnBackMap_sq`: both round trips square to one.
* `GlFoam.DrawnDiagram.IsBraidTriangle.turnBack`: the maps back of the natural sections.
-/

namespace GlFoam

open FoamBetween

set_option maxSynthPendingDepth 3

namespace DrawnDiagram

variable {D : DrawnDiagram} {N : ℕ} {l : Bool} {c : Fin 3 → Fin D.numCrossings}
  {r rA rC : D.State}

namespace IsBraidTriangle

variable (h : D.IsBraidTriangle l c) (hr : IsMiddleCorner c r) (hD : D.IsUncoloured)
  (hne : ∀ x, x ≠ c 2 → r x = rA x) (hc : (r (c 2) : ℕ) = rA (c 2) + 1)
  (hneC : ∀ x, x ≠ c 0 → r x = rC x) (hcC : (r (c 0) : ℕ) = rC (c 0) + 1)

variable (N) in
/-- Up at the first crossing and down by the retraction. -/
noncomputable def turnBackMap :
    StateSpace N ℤ (D.resolution rC) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D.resolution rA) :=
  (h.retractMap N hr hD hne hc).comp (riseMap N hneC hcC)

/-- The way back keeps the degrees. -/
theorem turnBackMap_mem_part {j : ℤ} {x : StateSpace N ℤ (D.resolution rC)}
    (hx : x ∈ StateSpace.part N ℤ (D.resolution rC) j) :
    h.turnBackMap N hr hD hne hc hneC hcC x ∈ StateSpace.part N ℤ (D.resolution rA) j := by
  have e := h.retractMap_mem_part (N := N) hr hD hne hc (riseMap_mem_part hneC hcC hx)
  rwa [add_sub_cancel_right] at e

/-- The way back is injective. -/
theorem turnBackMap_injective : Function.Injective (h.turnBackMap N hr hD hne hc hneC hcC) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨v, rfl⟩ := classOfVector_surjective x
  rw [LinearMap.mem_ker, turnBackMap, riseMap,
    ← SlabFoam.map_toSlab (D.isDualWeb_resolution N rC) (D.isDualWeb_resolution N r),
    ← (h.map_sectionSlab hr hD hne hc).2,
    ← SlabFoam.map_stack, SlabFoam.map_classOfVector_eq_zero_iff] at hx
  rw [show v = 0 from Subtype.ext (h.eq_zero_of_vecMul_turn hr hD hne hc hneC hcC
    (fun _ hν => eq_zero_of_mem_colourLattice v.2 hν) hx), map_zero]

variable (N) in
/-- The turn: the section made exact and down at the first crossing. -/
noncomputable abbrev turnMap :
    StateSpace N ℤ (D.resolution rA) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D.resolution rC) :=
  (fallMap N hneC hcC).comp ((h.sectionMap N hr hD hne hc).comp
    ((fallMap N hne hc).comp (h.sectionMap N hr hD hne hc)))

open Classical in
/-- **Both round trips square to one.** -/
theorem turnBackMap_sq :
    (∀ x, h.turnBackMap N hr hD hne hc hneC hcC (h.turnMap N hr hD hne hc hneC hcC
      (h.turnBackMap N hr hD hne hc hneC hcC (h.turnMap N hr hD hne hc hneC hcC x))) = x) ∧
    ∀ y, h.turnMap N hr hD hne hc hneC hcC (h.turnBackMap N hr hD hne hc hneC hcC
      (h.turnMap N hr hD hne hc hneC hcC (h.turnBackMap N hr hD hne hc hneC hcC y))) = y := by
  set dA := D.isDualWeb_resolution N rA
  set T := ((h.sectionSlab hr hD hne hc).stack (fallSlab hne hc)).stack
    (h.turnSlab hr hD hne hc hneC hcC)
  obtain ⟨e₁, e₂⟩ := h.map_sectionSlab (N := N) hr hD hne hc
  have e : ∀ x, h.turnBackMap N hr hD hne hc hneC hcC (h.turnMap N hr hD hne hc hneC hcC x) =
      T.map dA dA x := fun x => by
    simp only [T, turnSlab, SlabFoam.map_stack _ (D.isDualWeb_resolution N r) _,
      SlabFoam.map_stack _ dA _, SlabFoam.map_stack _ (D.isDualWeb_resolution N rC) _,
      SlabFoam.map_toSlab, e₁, e₂, LinearMap.comp_apply, turnBackMap, turnMap, fallMap, riseMap]
  have hsq : ∀ x, T.map dA dA (T.map dA dA x) = x := fun x => by
    rw [← LinearMap.comp_apply, ← SlabFoam.map_stack,
      SlabFoam.map_eq_id dA fun γ γ' hγ _ => h.colourMatrix_turn_sq hr hD hne hc hneC hcC hγ]
    rfl
  refine ⟨fun x => by rw [e, e, hsq], fun y => h.turnBackMap_injective hr hD hne hc hneC hcC ?_⟩
  rw [e, e, hsq]

variable (hpos : ∀ i, D.IsPositive (c i))

variable (N) in
include h hD hpos in
set_option maxRecDepth 4000 in
/-- **The turn has maps back.** -/
noncomputable def turnBack : (h.naturalSection N hD (hpos 2)).TurnBack where
  back hz hz' ha hb :=
    h.turnBackMap N (isMiddleCorner_of_step hD (hpos 2) hz ha hb) hD
      (fun x hx => (hz.1 x hx).symm) ((if_pos (hpos 2)).mp hz.2)
      (fun x hx => (hz'.1 x hx).symm) ((if_pos (hpos 0)).mp hz'.2)
  sq hz hz' ha hb x := by
    simp only [NaturalSection.turn, foamMap_stepFoam_eq_fallMap (hpos 0) hz']
    exact (h.turnBackMap_sq (isMiddleCorner_of_step hD (hpos 2) hz ha hb) hD _ _ _ _).1 x
  sq' hz hz' ha hb y := by
    simp only [NaturalSection.turn, foamMap_stepFoam_eq_fallMap (hpos 0) hz']
    exact (h.turnBackMap_sq (isMiddleCorner_of_step hD (hpos 2) hz ha hb) hD _ _ _ _).2 y
  back_mem_part {z z' z''} hz hz' ha hb {j y} hy := by
    rw [D.stateShift_step N hz, ← D.stateShift_step N hz']
    exact h.turnBackMap_mem_part _ hD _ _ _ _ hy

end IsBraidTriangle

end DrawnDiagram

end GlFoam
