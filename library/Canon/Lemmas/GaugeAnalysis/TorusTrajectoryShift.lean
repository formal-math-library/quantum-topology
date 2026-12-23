/-
The shift of the axis perturbation of the torus.
-/
import Canon.InstantonFloer.Closed.Grading
import Canon.Lemmas.GaugeAnalysis.TorusTrajectory.Constants

/-!
# A shift bounds the eigenvalues of the perturbation itself

At the critical diagonal connection with `s = 1/16` the Hessian of the axis perturbation has the
eigenvalue `1/16`, so every shift of that perturbation is below it, far below the gap `2π` of the
flat torus.

* `GaugeAnalysis.TorusTrajectory.lt_of_isShift`: the bound.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set InstantonFloer.Closed FarTopology.InstantonClosed FarTopology.InstantonClosed.Cylinder
open Manifold (FlatTorus)

noncomputable section

namespace GaugeAnalysis.TorusTrajectory

variable {P : PerturbationFamily torusModel} {π : P.Element}

/-- **A shift of the axis perturbation is less than `1/16`.** -/
theorem lt_of_isShift (h : IsAxisPerturbation P π) {δ : ℝ} (hδ : IsShift P π δ) :
    δ < 1 / 16 := by
  have hs : (1 / 16 : ℝ) ∈ Icc (1 / 16 : ℝ) (1 / 8) := by norm_num
  have he := congrArg toPair (hessianEnd_traceVec h hs)
  rw [toPair_hessianEnd, toPair_constField, toPair_constField] at he
  have hb : (3 / 16 - 2 * (1 / 16) : ℝ) = 1 / 16 := by norm_num
  rw [hb] at he
  refine (hδ.2 (diagForm (1 / 16)) (1 / 16)
    (Or.inr ⟨diagForm_mem_criticalSet h (Or.inl rfl), isIrreducible_diagForm
      (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])).ne'⟩)
    ⟨(fun _ => traceVec.1 0, fun a _ => traceVec.1 a.succ), ⟨contMDiff_const, fun _ => traceVec.2 0,
      fun a => ⟨contMDiff_const, fun _ => traceVec.2 a.succ⟩⟩, fun h0 => ?_, ?_⟩).trans_eq
    (abs_of_pos (by norm_num))
  · have h1 := congrArg QuaternionAlgebra.imI
      (congrFun (congrFun (congrArg Prod.snd h0) 0) (0 : FlatTorus 3))
    simp [traceVec, unitAt, Fin.sum_univ_three, imUnit_imI] at h1
  · refine he.trans ?_
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;> simp

end GaugeAnalysis.TorusTrajectory

end
