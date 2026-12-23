/-
Constant frames of the flat torus given by a matrix, and a path of sheared ones.
-/
import Canon.Lemmas.InstantonFloer.ScaledTorus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A path of sheared frames of the flat torus

A matrix of positive determinant gives a constant oriented frame of the flat torus, with that
matrix in the coordinate frame.  Along the matrices with first row `(1 + s, s², 0)` and the other
rows of the identity, `s` the smooth step in time, the velocity does not commute with the matrix
and has non-zero trace, so every convention on the matrices of a moving frame can be seen there.

* `GaugeAnalysis.ClosedShear.matrixFrame`: the frame of a matrix.
* `GaugeAnalysis.ClosedShear.exists_deriv_step_ne_zero`: a time at which the step moves.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace GaugeAnalysis.ClosedShear

open Manifold.FlatTorus (torusFrame isLocalFrameOn_torusFrame)
open InstantonFloer.Closed

variable (T : Matrix (Fin 3) (Fin 3) ℝ)

/-- The constant fields `∑ b, T a b • ∂ b` of the torus. -/
def matrixField (a : Fin 3) (x : Manifold.FlatTorus 3) : TangentSpace (𝓡 3) x :=
  ∑ b, T a b • torusFrame b x

/-- In the coordinate basis the fields of a matrix have its determinant. -/
theorem det_matrixField (x : Manifold.FlatTorus 3) :
    (isLocalFrameOn_torusFrame.toBasisAt (mem_univ x)).det (fun a => matrixField T a x) =
      T.det := by
  rw [Basis.det_apply, ← T.det_transpose]
  congr 1
  ext i a
  simp only [Basis.toMatrix_apply, matrixField, map_sum, map_smul, Matrix.transpose_apply]
  simp only [← IsLocalFrameOn.toBasisAt_coe isLocalFrameOn_torusFrame (mem_univ x),
    Basis.repr_self]
  simp [Finsupp.single_apply]

/-- A matrix with non-zero determinant gives a frame. -/
theorem isLocalFrameOn_matrixField (hT : T.det ≠ 0) :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (matrixField T) univ where
  linearIndependent {x} _ :=
    ((isLocalFrameOn_torusFrame.toBasisAt (mem_univ x)).is_basis_iff_det.2
      ((det_matrixField T x).symm ▸ isUnit_iff_ne_zero.2 hT)).1
  generating {x} _ :=
    ((isLocalFrameOn_torusFrame.toBasisAt (mem_univ x)).is_basis_iff_det.2
      ((det_matrixField T x).symm ▸ isUnit_iff_ne_zero.2 hT)).2.ge
  contMDiffOn a := ContMDiffOn.sum_section fun b _ =>
    (contMDiffOn_const (c := T a b)).smul_section (isLocalFrameOn_torusFrame.contMDiffOn b)

/-- The oriented frame of a matrix of positive determinant. -/
def matrixFrame (hT : 0 < T.det) : OrientedFrame (Manifold.FlatTorus.orientation 3) where
  toFun := matrixField T
  isFrame := isLocalFrameOn_matrixField T hT.ne'
  positive x := by
    rw [← Manifold.FlatTorus.orientation_torusFrame 3 x]
    simp only [Basis.orientation_reindex]
    refine congrArg _ ((Basis.orientation_eq_iff_det_pos _ _).2 ?_).symm
    rw [show ⇑((isLocalFrameOn_matrixField T hT.ne').toBasisAt (mem_univ x)) =
      fun a => matrixField T a x from funext fun a => by simp [IsLocalFrameOn.toBasisAt_coe]]
    exact (det_matrixField T x).symm ▸ hT

/-- In the coordinate frame the frame of a matrix has that matrix. -/
theorem coeff_matrixFrame (hT : 0 < T.det) (x : Manifold.FlatTorus 3) (a b : Fin 3) :
    torusModel.isFrame.coeff b x ((matrixFrame T hT).toFun a x) = T a b := by
  show torusModel.isFrame.coeff b x (∑ c, T a c • torusModel.toFun c x) = T a b
  rw [map_sum]
  rw [Finset.sum_eq_single b]
  · rw [map_smul, torusModel.isFrame.coeff_apply_of_mem (mem_univ x)]
    rw [← IsLocalFrameOn.toBasisAt_coe torusModel.isFrame (mem_univ x), Basis.repr_self]
    simp
  · intro c _ hc
    rw [map_smul, torusModel.isFrame.coeff_apply_of_mem (mem_univ x),
      ← IsLocalFrameOn.toBasisAt_coe torusModel.isFrame (mem_univ x), Basis.repr_self]
    simp [Finsupp.single_apply, hc]
  · simp

/-- The sheared matrices. -/
def shearMatrix (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 + s, s ^ 2, 0; 0, 1, 0; 0, 0, 1]

/-- Their determinant is `1 + s`. -/
theorem det_shearMatrix (s : ℝ) : (shearMatrix s).det = 1 + s := by
  simp [shearMatrix, Matrix.det_fin_three]

/-- Along the smooth step the determinant is positive. -/
theorem det_shearMatrix_step_pos (t : ℝ) : 0 < (shearMatrix (Real.smoothTransition t)).det := by
  rw [det_shearMatrix]
  linarith [Real.smoothTransition.nonneg t]

/-- At some time between `0` and `1` the step moves, and has left both its ends. -/
theorem exists_deriv_step_ne_zero :
    ∃ t ∈ Ioo (0 : ℝ) 1, deriv Real.smoothTransition t ≠ 0 := by
  obtain ⟨t, ht, hd⟩ := exists_deriv_eq_slope Real.smoothTransition zero_lt_one
    Real.smoothTransition.continuous.continuousOn
    (Real.smoothTransition.contDiff (n := 1).differentiable one_ne_zero).differentiableOn
  exact ⟨t, ht, by rw [hd]; norm_num⟩

end GaugeAnalysis.ClosedShear
