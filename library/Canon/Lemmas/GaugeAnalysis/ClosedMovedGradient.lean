/-
Interpolating data between one perturbation and itself read in a sheared frame.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MovedFamily
import Canon.Lemmas.GaugeAnalysis.ClosedShearHomotopy
import Canon.Lemmas.GaugeAnalysis.TorusTrajectory.DiagonalPath

/-!
# The gradient of interpolating data in a moving frame

The axis perturbation of the torus, read in the sheared frame, is a family of that frame with the
same functions.  Data from the one to the other in the sheared frames have at all times the
gradient of the one, in the components of the first frame; in those of the moving frame it is
moved by the cofactors, which tells them from transposed matrices and forgotten determinants.

* `GaugeAnalysis.ClosedShear.exists_moved_gradient`: the data and their values.
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set InstantonFloer.Closed FarTopology.InstantonClosed
open SingularInstanton (imUnit re_imUnit norm_imUnit)

noncomputable section

namespace GaugeAnalysis.ClosedShear

open GaugeAnalysis.TorusTrajectory in
/-- **One perturbation in two frames**: some data from it to itself have its gradient at all times
in the first frame, and at a connection some non-zero value in the components of the frame of the
time, moved by the cofactors. -/
theorem exists_moved_gradient :
    ∃ (P : PerturbationFamily torusModel) (π : P.Element)
      (P' : PerturbationFamily shearedFrame) (π' : P'.Element) (H : Homotopy P π P' π')
      (A : Form (Manifold.FlatTorus 3)) (c : ℝ), c ≠ 0 ∧ IsConnection A ∧
        (∀ t, H.baseGradient t A = P.gradient π A) ∧
        ∀ t x, H.matrix t x = shearMatrix (Real.smoothTransition t) ∧
          H.gradient t (matForm (H.matrix t) A) 1 x =
            c • ((-(Real.smoothTransition t) ^ 2) • imUnit 0 +
              (1 + Real.smoothTransition t) • imUnit 1) := by
  obtain ⟨P, π, hπ⟩ : ∃ (P : PerturbationFamily torusModel) (π : P.Element),
      IsAxisPerturbation P π :=
    have ⟨P₀, π₀, h₀⟩ := exists_isAxisPerturbation
    ⟨P₀.toPerturbationFamily, π₀, h₀⟩
  let H : Homotopy P π (movedFamily shearedFrame P) (movedElement shearedFrame π) :=
    { frame := shearHomotopy.frame
      coeff := fun _ _ => 0
      frame_left := shearHomotopy.frame_left
      frame_right := shearHomotopy.frame_right
      smooth_frame := shearHomotopy.smooth_frame
      smooth_coeff := fun _ => contDiff_const
      coeff_support := fun _ _ => rfl
      coeff_bound := fun k => ⟨0, fun t => by simp [summable_zero]⟩ }
  have hs : (1 / 16 : ℝ) ∈ Icc (1 / 16 : ℝ) (1 / 8) := by norm_num
  set A : Form (Manifold.FlatTorus 3) := diagForm (1 / 16)
  have hA : IsConnection A := isConnection_diagForm _
  have hback : matForm (shearedFrame.transition torusModel)
      (matForm (torusModel.transition shearedFrame) A) = A := by
    rw [matForm_matForm, ← inv_transition torusModel shearedFrame]
    funext a x
    simp only [matForm]
    rw [Matrix.nonsing_inv_mul _ (det_transition_pos torusModel shearedFrame x).ne'.isUnit]
    simp [Matrix.one_apply, ite_smul]
  have hbase : ∀ t, H.baseGradient t A = P.gradient π A := fun t => by
    have hmov : matForm (fun x => ((torusModel.transition shearedFrame x).det)⁻¹ •
        (torusModel.transition shearedFrame x)ᵀ)
        ((movedFamily shearedFrame P).gradient (movedElement shearedFrame π)
          (matForm (torusModel.transition shearedFrame) A)) = P.gradient π A := by
      rw [gradient_movedElement shearedFrame π (isConnection_matForm torusModel shearedFrame hA),
        hback, ← funext (cofactorField_symm_eq torusModel shearedFrame), matForm_matForm]
      funext a x
      simp only [matForm, cofactorField_mul]
      simp [Matrix.one_apply, ite_smul]
    funext a x
    simp only [Homotopy.baseGradient, hmov, H, zero_smul, tsum_zero]
    simp [sub_smul]
  have hgrad : ∀ b x, P.gradient π A b x = TorusTrajectory.slope (1 / 16) • imUnit b :=
    fun b x => by
    rw [gradient_eq hπ hA]
    exact traceField_axisHolonomy_const hA b (re_imUnit b) (norm_imUnit b) hs (fun _ => rfl) x
  refine ⟨P, π, _, _, H, A, TorusTrajectory.slope (1 / 16),
    by norm_num [TorusTrajectory.slope, rate], hA, hbase, fun t x => ?_⟩
  have hm : H.matrix t x = shearMatrix (Real.smoothTransition t) := matrix_shearHomotopy t x
  refine ⟨hm, ?_⟩
  have hne : ∀ y, (H.matrix t y).det ≠ 0 := fun y =>
    (det_transition_pos torusModel (H.frame t) y).ne'
  have hinv : matForm (fun y => (H.matrix t y)⁻¹) (matForm (H.matrix t) A) = A := by
    rw [matForm_matForm]
    funext a y
    simp only [matForm]
    rw [Matrix.nonsing_inv_mul _ (hne y).isUnit]
    simp [Matrix.one_apply, ite_smul]
  simp only [Homotopy.gradient, hinv, hbase]
  show (∑ b, ((H.matrix t x).det • (H.matrix t x)ᵀ⁻¹) 1 b • P.gradient π A b x) = _
  rw [Fin.sum_univ_three, det_smul_inv_transpose_apply (hne x),
    det_smul_inv_transpose_apply (hne x), det_smul_inv_transpose_apply (hne x), hgrad, hgrad,
    hgrad, hm]
  simp [shearMatrix, smul_smul, mul_comm (TorusTrajectory.slope 16⁻¹)]

end GaugeAnalysis.ClosedShear

end
