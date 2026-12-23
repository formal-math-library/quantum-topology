/-
Constant gauge transformations of the linearised equations on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Operators
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Orbits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TurnedFramings

/-!
# Phases and the linearised equations

Complex numbers of norm one act on the spinors.  They carry the operators along a path of constant
data to those along the image.

## Main results

* `TorusCube.pathOperator_gaugePath`: **the operators**.
* `TorusCube.isFraming_gaugePath`: the framings that orient a critical point.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten
open FurtherProofs.MonopoleKnot
open SingularInstanton (Border)

noncomputable section

namespace FurtherTheory.TorusCube

variable {z : ℂ}

/-- The phases commute with `i`. -/
theorem phase_mul_unitI (z : ℂ) : phase z * unitI = unitI * phase z := by
  simp [phase, sub_mul, mul_sub, Quaternion.coe_commutes]

/-- The phases are isometries. -/
theorem inner_mul_phase (hz : ‖z‖ = 1) (x y : ℍ[ℝ]) : ⟪x * phase z, y * phase z⟫ = ⟪x, y⟫ := by
  have h (x : ℍ[ℝ]) : ‖x * phase z‖ = ‖x‖ := by rw [norm_mul, norm_phase, hz, mul_one]
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← add_mul]
  simp only [h]
  exact (real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two x y).symm

/-- The action of a complex number on triples. -/
private def turnExtended (z : ℂ) : Extended (FlatTorus 3) →ₗ[ℝ] Extended (FlatTorus 3) where
  toFun x := (x.1, x.2.1, fun y => x.2.2 y * phase z)
  map_add' _ _ := Prod.ext rfl (Prod.ext rfl (funext fun _ => add_mul _ _ _))
  map_smul' c x := Prod.ext rfl (Prod.ext rfl (funext fun y =>
    smul_mul_assoc c (x.2.2 y) (phase z)))

private theorem extendedI_turnExtended (z : ℂ) (x : Extended (FlatTorus 3)) :
    extendedI isLocalFrameOn_torus (torusFrame 0) (turnExtended z x) =
      turnExtended z (extendedI isLocalFrameOn_torus (torusFrame 0) x) := by
  refine Prod.ext (funext fun y => rfl) (Prod.ext (funext fun y => rfl) (funext fun y => ?_))
  simp only [extendedI, turnExtended, LinearMap.coe_mk, AddHom.coe_mk, spinorSMul_I_torus]
  rw [neg_mul, mul_assoc, mul_assoc, phase_mul_unitI]

/-- The action on paths is the gauge action. -/
private theorem gaugePath_eq (z : ℂ) (v : ExtendedPath (FlatTorus 3)) :
    gaugePath (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0) (fun _ => z) v =
      fun t => turnExtended z (v t) := by
  refine funext fun t => Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
  simp [gaugePath, turnExtended, spinorSMul, direction_torus, phase, unitI]

variable {ν m : Fin 3 → ℝ} {β : ℝ} {p : ℍ[ℝ]} {w : Extended (FlatTorus 3)}

private theorem isSmoothExtended_turnExtended (hw : IsSmoothExtended w) :
    IsSmoothExtended (turnExtended z w) :=
  ⟨hw.1, hw.2.1, ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (phase z)).contMDiff.comp hw.2.2⟩

/-- The complex structure keeps smooth triples. -/
theorem isSmoothExtended_extendedI (hw : IsSmoothExtended w) :
    IsSmoothExtended (extendedI isLocalFrameOn_torus (torusFrame 0) w) := by
  have h (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => w.2.1 y k :=
    contMDiff_pi_space.1 hw.2.1 k
  refine ⟨(h 0).div_const 2, contMDiff_pi_space.2 fun k => ?_, ?_⟩
  · fin_cases k
    exacts [contMDiff_const.mul hw.1, h 2, (h 1).neg]
  · refine (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (-unitI)).contMDiff.comp hw.2.2).congr
      fun y => ?_
    simp [extendedI, spinorSMul_I_torus]

/-- The extended Hessian is carried along. -/
private theorem extendedHessian_turnExtended (hp : ‖p‖ = 1) (hz : ‖z‖ = 1)
    (hw : IsSmoothExtended w) :
    extendedHessian isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (cubePoint m 0 (p * phase z)) (turnExtended z w) =
      turnExtended z (extendedHessian isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (cubePoint m 0 p) w) := by
  have hm : ∫ y, w.2.2 y * phase z ∂haar 3 = (∫ y, w.2.2 y ∂haar 3) * phase z :=
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (phase z)).integral_comp_comm
      (integrable_of_continuous_torus hw.2.2.continuous)
  rw [extendedHessian_cube (by rw [norm_mul, hp, norm_phase, hz, one_mul])
    (isSmoothExtended_turnExtended hw), extendedHessian_cube hp hw]
  refine Prod.ext (funext fun y => ?_) (Prod.ext rfl (funext fun y => ?_))
  · simp only [turnExtended, LinearMap.coe_mk, AddHom.coe_mk, hm]
    rw [mul_assoc, phase_mul_unitI, ← mul_assoc, inner_mul_phase hz]
  · simp only [turnExtended, LinearMap.coe_mk, AddHom.coe_mk, turnedDirac, hm, unitI_mul_mul_phase,
      inner_mul_phase hz, flatDirac_mul_const hw.2.2, mul_assoc p, phase_mul_unitI]
    simp only [mul_assoc, phase_mul_unitI, sub_mul, add_mul, smul_mul_assoc]

private theorem deformedHessian_turnExtended (hp : ‖p‖ = 1) (hz : ‖z‖ = 1)
    (hw : IsSmoothExtended w) (s : ℝ) :
    deformedHessian isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) s
        (cubePoint m 0 (p * phase z)) (turnExtended z w) =
      turnExtended z (deformedHessian isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) s
        (cubePoint m 0 p) w) := by
  rw [deformedHessian, extendedHessian_turnExtended hp hz hw, extendedI_turnExtended,
    extendedHessian_turnExtended hp hz (isSmoothExtended_extendedI hw), extendedI_turnExtended]
  simp only [← map_smul, ← map_add, ← map_sub, deformedHessian]

/-- **Phases carry the operators along a path** to those along the image. -/
theorem pathOperator_gaugePath {m : ℝ → Fin 3 → ℝ} {p : ℝ → ℍ[ℝ]} (hp : ∀ t, ‖p t‖ = 1)
    (hz : ‖z‖ = 1) (s : ℝ → ℝ) {v : ExtendedPath (FlatTorus 3)}
    (hv : v ∈ weightedPaths (FlatTorus 3)) :
    pathOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (fun t => cubePoint (m t) 0 (p t * phase z)) s (gaugePath (e := torusFrame (d := 3))
          isLocalFrameOn_torus (torusFrame 0) (fun _ => z) v) =
      gaugePath (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0) (fun _ => z)
        (pathOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
          (fun t => cubePoint (m t) 0 (p t)) s v) := by
  simp only [gaugePath_eq]
  funext t
  have ht : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : FlatTorus 3 => (t, y) :=
    contMDiff_const.prodMk contMDiff_id
  have hw : IsSmoothExtended (v t) := ⟨hv.1.comp ht, hv.2.1.1.comp ht, hv.2.1.2.comp ht⟩
  rw [pathOperator, pathOperator, map_add, deformedHessian_turnExtended (hp t) hz hw]
  congr 1
  refine Prod.ext rfl (Prod.ext rfl (funext fun y => deriv_mul_const ?_ _))
  exact (hv.2.1.2.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp) t

/-- **Phases carry the framings** that orient a critical point along. -/
theorem isFraming_gaugePath (hp : ‖p‖ = 1) (hz : ‖z‖ = 1)
    {b : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))}
    (hb : b.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (cubePoint m 0 p)) (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3))
        (evalForms (FlatTorus 3))) :
    letI G := gaugePath (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0)
    (b.transport (G fun _ => z) (G fun _ => z⁻¹)).IsFraming (endOperator isLocalFrameOn_torus
      (torusFrame 0) (cubePerturbation ν β) (cubePoint m 0 (p * phase z)))
        (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3)) := by
  obtain ⟨φ, h1, -⟩ := exists_linearEquiv_gaugePath (e := torusFrame (d := 3))
    (he := isLocalFrameOn_torus) (torusFrame_ne_zero 0) (const_mem_gaugeGroup hz)
  refine isFraming_gaugePath_of_iff (contMDiff_direction _ _ (contMDiff_torusFrame 0)
    (torusFrame_ne_zero 0)) (torusFrame_ne_zero 0) (const_mem_gaugeGroup hz) (fun v w => ?_) hb
  rw [endOperator, pathOperator_gaugePath (fun _ => hp) hz _ v.2, ← h1]
  exact φ.injective.eq_iff

end FurtherTheory.TorusCube
