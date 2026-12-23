/-
Interpolating data whose frames are sheared.
-/
import Canon.InstantonFloer.Closed.Continuation
import Canon.Lemmas.GaugeAnalysis.ClosedShearFrame
import Canon.Lemmas.InstantonFloer.Closed.HessianLinear

/-!
# Data with a moving, sheared frame

Between the coordinate frame of the torus and the sheared one there are data whose velocity of
the frame has non-zero trace and does not commute with the matrix of the frame.  On a constant
function the linearised operator of any data multiplies by that trace, so at the time of such a
velocity it is not the operator of data at rest.

* `GaugeAnalysis.ClosedShear.frameVelocity_shearHomotopy`: the velocity of the frame.
* `GaugeAnalysis.ClosedShear.exists_moving_homotopy`: the example.
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set
open InstantonFloer.Closed

noncomputable section

namespace GaugeAnalysis.ClosedShear

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {e e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}
  {π' : P'.Element}

/-- At the trivial connection the operator of a moving frame multiplies a constant function by
the trace of the velocity. -/
theorem operatorAt_constant (H : Homotopy P π P' π') (t : ℝ) (q : ℍ[ℝ]) :
    H.operatorAt t 0 ((fun _ => q), 0) = ((fun x => (H.frameVelocity t x).trace • q), 0) := by
  have hd : ∀ (a : Fin 3) (p : ℍ[ℝ]), (H.frame t).deriv a (fun _ => p) = 0 := fun a p => by
    funext x
    simp [OrientedFrame.deriv, Manifold.frameDeriv, mfderiv_const]
    rfl
  simp only [Homotopy.operatorAt, smul_zero, add_zero, _root_.deriv_const]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
    simp [extendedHessian, covAdjoint, covDeriv, starCovCurl, matForm, hd, Ring.lie_def,
      Pi.zero_def]

end General

/-- The frame of the sheared matrix at the end of the step. -/
def shearedFrame : OrientedFrame (Manifold.FlatTorus.orientation 3) :=
  matrixFrame (shearMatrix 1) (by rw [det_shearMatrix]; norm_num)

/-- The frames sheared in time, without perturbation. -/
def shearHomotopy : Homotopy constantFamily constantFamily.zero (loopFreeFamily shearedFrame)
    (loopFreeFamily shearedFrame).zero where
  frame t := matrixFrame (shearMatrix (Real.smoothTransition t)) (det_shearMatrix_step_pos t)
  coeff _ _ := 0
  frame_left t ht := by
    have h : matrixField (shearMatrix (Real.smoothTransition t)) = torusModel.toFun := by
      funext a x
      rw [Real.smoothTransition.zero_of_nonpos ht]
      fin_cases a <;> simp [matrixField, shearMatrix, Fin.sum_univ_three, torusModel]
    generalize torusModel = f at h ⊢
    obtain ⟨g, hg, hp⟩ := f
    subst h
    rfl
  frame_right t ht := by
    have h : matrixField (shearMatrix (Real.smoothTransition t)) = shearedFrame.toFun := by
      rw [Real.smoothTransition.one_of_one_le ht]
      rfl
    generalize shearedFrame = f at h ⊢
    obtain ⟨g, hg, hp⟩ := f
    subst h
    rfl
  smooth_frame a b := by
    have h : (fun p : ℝ × Manifold.FlatTorus 3 => torusModel.transition
        (matrixFrame (shearMatrix (Real.smoothTransition p.1)) (det_shearMatrix_step_pos p.1))
          p.2 a b) = fun p => shearMatrix (Real.smoothTransition p.1) a b :=
      funext fun p => coeff_matrixFrame _ (det_shearMatrix_step_pos p.1) p.2 a b
    rw [h]
    have hs : ContDiff ℝ ∞ fun t => shearMatrix (Real.smoothTransition t) a b := by
      have h1 := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
      fin_cases a <;> fin_cases b <;> simp [shearMatrix] <;>
        first
        | exact contDiff_const
        | exact contDiff_const.add h1
        | exact h1.pow 2
    exact hs.contMDiff.comp contMDiff_fst
  smooth_coeff _ := contDiff_const
  coeff_support _ _ := rfl
  coeff_bound k := ⟨0, fun t => by simp [summable_zero]⟩

/-- The matrix of the moving frame. -/
theorem matrix_shearHomotopy (t : ℝ) (x : Manifold.FlatTorus 3) :
    shearHomotopy.matrix t x = shearMatrix (Real.smoothTransition t) :=
  Matrix.ext fun a b => coeff_matrixFrame _ (det_shearMatrix_step_pos t) x a b

/-- The velocity `Ṫ T⁻¹` of the sheared frames. -/
theorem frameVelocity_shearHomotopy (t : ℝ) (x : Manifold.FlatTorus 3) :
    shearHomotopy.frameVelocity t x = (deriv Real.smoothTransition t /
      (1 + Real.smoothTransition t)) •
        !![1, Real.smoothTransition t * (2 + Real.smoothTransition t), 0; 0, 0, 0; 0, 0, 0] := by
  set s := Real.smoothTransition t with hs
  set s' := deriv Real.smoothTransition t
  have hpos : (1 + s) ≠ 0 := by
    have := Real.smoothTransition.nonneg t
    positivity
  have hd : HasDerivAt Real.smoothTransition s' t :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt
  have hD : Matrix.of (fun a b => deriv (fun r => shearHomotopy.matrix r x a b) t) =
      !![s', 2 * s * s', 0; 0, 0, 0; 0, 0, 0] := by
    simp only [matrix_shearHomotopy]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [shearMatrix] <;>
      first
      | exact (hd.fun_pow 2).deriv.trans (by simp [hs])
      | rfl
  have hi : (shearMatrix s)⁻¹ = !![1 / (1 + s), -(s ^ 2) / (1 + s), 0; 0, 1, 0; 0, 0, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [shearMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp
    all_goals ring
  rw [Homotopy.frameVelocity, hD, matrix_shearHomotopy, hi]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp
  all_goals ring

/-- **Data whose frame moves**: at some time the trace of the velocity is not zero, the velocity
does not commute with the matrix of the frame, and the linearised operator at the trivial
connection does not kill the constants. -/
theorem exists_moving_homotopy :
    ∃ (e' : OrientedFrame (Manifold.FlatTorus.orientation 3))
      (H : Homotopy constantFamily constantFamily.zero (loopFreeFamily e')
        (loopFreeFamily e').zero) (t : ℝ) (x : Manifold.FlatTorus 3),
      (H.frameVelocity t x).trace ≠ 0 ∧
        H.frameVelocity t x * H.matrix t x ≠ H.matrix t x * H.frameVelocity t x ∧
          (H.operatorAt t 0 ((fun _ => 1), 0)).1 x ≠ 0 := by
  obtain ⟨t, ht01, ht⟩ := exists_deriv_step_ne_zero
  let x : Manifold.FlatTorus 3 := 0
  set s := Real.smoothTransition t
  have hpos : 0 < 1 + s := by linarith [Real.smoothTransition.nonneg t]
  have htr : (shearHomotopy.frameVelocity t x).trace = deriv Real.smoothTransition t / (1 + s) := by
    simp [frameVelocity_shearHomotopy, Matrix.trace, Fin.sum_univ_three, s]
  have hne : deriv Real.smoothTransition t / (1 + s) ≠ 0 := div_ne_zero ht hpos.ne'
  refine ⟨_, shearHomotopy, t, x, by rwa [htr], fun h => hne ?_, ?_⟩
  · have h01 := congrFun (congrFun h 0) 1
    rw [frameVelocity_shearHomotopy, matrix_shearHomotopy, Matrix.smul_mul,
      Matrix.mul_smul] at h01
    simp [shearMatrix] at h01
    change (deriv Real.smoothTransition t / (1 + s)) = 0
    have hs : 0 < s := Real.smoothTransition.pos_of_pos ht01.1
    rcases h01 with h01 | h01 | h01
    · have h2 : s ^ 2 * (1 + s) = 0 := by linear_combination -h01
      exact absurd h2 (by positivity)
    · exact absurd h01 ht
    · exact absurd h01 hpos.ne'
  · rw [operatorAt_constant]
    show (shearHomotopy.frameVelocity t x).trace • (1 : ℍ[ℝ]) ≠ 0
    rw [htr]
    exact smul_ne_zero hne one_ne_zero

end GaugeAnalysis.ClosedShear
