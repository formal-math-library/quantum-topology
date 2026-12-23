/-
The action of complex numbers on constant data on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Scalar

/-!
# Gauge transformations of constant data on the flat three-torus

## Main definition

* `TorusCube.phase`: the action of complex numbers on the spinors.

## Main result

* `TorusCube.exists_phase_of_gauge`: gauge transformations between constant data are constant.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter

noncomputable section

namespace FurtherTheory.TorusCube

/-- The quaternion by which a complex number acts on the spinors from the right. -/
def phase (z : ℂ) : ℍ[ℝ] := (z.re : ℍ[ℝ]) - z.im • unitI

/-- The gauge action of a constant. -/
theorem gauge_cubePoint (m : Fin 3 → ℝ) (r : ℝ) (p : ℍ[ℝ]) (z : ℂ) :
    (cubePoint m r p).gauge (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0)
      (fun _ => z) = cubePoint m r (p * phase z) := by
  refine BlownUp.ext (funext fun y => funext fun k => ?_) rfl (funext fun y => ?_)
  · simp [BlownUp.gauge, gaugeField, frameDeriv_fun_const, cubePoint]
  · simp [BlownUp.gauge, gaugeField, spinorSMul, direction_torus, phase, unitI, cubePoint]

/-- The complex number is determined by its action. -/
theorem phase_injective : Function.Injective phase := fun z w h => by
  have h1 := congrArg (fun q : ℍ[ℝ] => q.re) h
  have h2 := congrArg (fun q : ℍ[ℝ] => q.imI) h
  simp [phase, unitI, imQ_re, imQ_imI] at h1 h2
  exact Complex.ext h1 h2

/-- Complex numbers of norm one act by isometries. -/
theorem norm_phase (z : ℂ) : ‖phase z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def', ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [phase, unitI, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- The action commutes with the conjugation by `i`. -/
theorem unitI_mul_mul_phase (p : ℍ[ℝ]) (z : ℂ) :
    unitI * (p * phase z) * unitI = unitI * p * unitI * phase z := by
  have h : phase z * unitI = unitI * phase z := by
    simp [phase, sub_mul, mul_sub, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul]
  simp only [mul_assoc, h]

/-- A gauge transformation between constant data is constant. -/
theorem exists_phase_of_gauge {m m' : Fin 3 → ℝ} {r r' : ℝ} {p p' : ℍ[ℝ]} (hp : ‖p‖ = 1)
    {g : FlatTorus 3 → ℂ} (hg : g ∈ gaugeGroup (FlatTorus 3))
    (h : cubePoint m' r' p' = (cubePoint m r p).gauge (e := torusFrame (d := 3))
      isLocalFrameOn_torus (torusFrame 0) g) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ g = (fun _ => z) ∧ m' = m ∧ r' = r ∧ p' = p * phase z := by
  have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (hp ▸ one_ne_zero)
  have h1 (y : FlatTorus 3) : p' = p * phase (g y) := by
    have h2 := congrFun (congrArg BlownUp.spinor h) y
    refine h2.trans ?_
    simp [BlownUp.gauge, gaugeField, spinorSMul, direction_torus, phase, unitI, cubePoint]
  have h2 : g = fun _ => g 0 := funext fun y =>
    phase_injective (mul_left_cancel₀ hp0 ((h1 y).symm.trans (h1 0)))
  rw [h2, gauge_cubePoint] at h
  refine ⟨g 0, hg.2 0, h2, ?_, congrArg BlownUp.radius h, h1 0⟩
  simpa [cubePoint] using congrFun (congrArg BlownUp.form h) 0

end FurtherTheory.TorusCube
