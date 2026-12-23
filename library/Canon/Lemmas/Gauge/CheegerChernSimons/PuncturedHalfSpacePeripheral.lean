/-
The peripheral subgroup of the punctured half-space.
-/
import Canon.FundamentalGroup.Peripheral
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.Gauge.CheegerChernSimons.PuncturedHalfSpace

/-!
# The peripheral subgroup of the punctured half-space

The boundary of the half-space without its axis is a punctured plane: one component, whose
subgroup contains the class of the loop around the axis and is not trivial.

## Main results

* `Gauge.PuncturedHalfSpace.point_mem_boundary`: the loop lies in the boundary.
* `Gauge.PuncturedHalfSpace.loop_mem_peripheralSubgroupB`: its class is peripheral.
* `Gauge.PuncturedHalfSpace.loop_class_ne_one`: it is not trivial.
* `Gauge.PuncturedHalfSpace.shearRep`: the representation sending it to a unipotent shear.
-/

open scoped Manifold ContDiff
open Set Matrix

noncomputable section

namespace Gauge.PuncturedHalfSpace

/-- Every point of the loop is a boundary point. -/
theorem point_mem_boundary (t : ℝ) : point t ∈ (𝓡∂ 3).boundary PuncturedHalfSpace := by
  rw [ModelWithCorners.boundary, Set.mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
    frontier_range_modelWithCornersEuclideanHalfSpace]
  change (0 : ℝ) = vec t 0
  simp [vec]

/-- The class of the loop around the axis lies in the subgroup of the boundary. -/
theorem loop_mem_peripheralSubgroupB :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk loop) ∈
      FundamentalGroup.peripheralSubgroupB ((𝓡∂ 3).boundary PuncturedHalfSpace)
        ⟨point 0, point_mem_boundary 0⟩ (Path.refl (point 0)) := by
  let p : Path (⟨point 0, point_mem_boundary 0⟩ : (𝓡∂ 3).boundary PuncturedHalfSpace)
      ⟨point 0, point_mem_boundary 0⟩ :=
    { toFun := fun t => ⟨point t, point_mem_boundary t⟩
      continuous_toFun := (continuous_point.comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext loop.source
      target' := Subtype.ext loop.target }
  refine ⟨_, ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p), rfl⟩, ?_⟩
  show FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl (point 0))
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk loop)) = _
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_mk]
  refine congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 ?_)
  have h1 : ((Path.refl (point 0)).symm.trans (loop.trans (Path.refl _))).Homotopic
      (loop.trans (Path.refl _)) := by
    rw [Path.refl_symm]
    exact ⟨Path.Homotopy.reflTrans _⟩
  exact h1.trans ⟨Path.Homotopy.transRefl loop⟩

/-- The class of the loop is not trivial. -/
theorem loop_class_ne_one :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk loop) ≠ 1 := by
  intro h
  have h1 := stretchRep_loop
  rw [h, map_one] at h1
  have h2 := congrArg (fun A : SpecialLinearGroup (Fin 2) ℂ =>
    (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h1
  simp [stretch] at h2

/-- The shear `[[1, 1], [0, 1]]`. -/
def unipotentShear : SpecialLinearGroup (Fin 2) ℂ := ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩

/-- The representation sending the class of a loop that winds `k` times around the axis to the
`k`-th power of the shear. -/
def shearRep : FundamentalGroup PuncturedHalfSpace (point 0) →* SpecialLinearGroup (Fin 2) ℂ :=
  ((zpowersHom _ unipotentShear).comp (Circle.fundamentalGroupEquiv _).toMonoidHom).comp
    (FundamentalGroup.mapOfEq angle
      (show angle (point 0) = Circle.exp 0 by rw [angle_point, zero_mul]))

/-- The value of `shearRep` on every class is a power of the shear. -/
theorem shearRep_mem_zpowers (z : FundamentalGroup PuncturedHalfSpace (point 0)) :
    shearRep z ∈ Subgroup.zpowers unipotentShear :=
  ⟨_, rfl⟩

end Gauge.PuncturedHalfSpace

end
