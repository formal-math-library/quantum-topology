/-
Solutions and kernel elements at rest for data with a moving frame.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedShearHomotopy
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.GaugeRow
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ContinuationEnergy
import Canon.Lemmas.InstantonFloer.PhaseForm

/-!
# Forms at rest, seen from a moving frame

Without perturbation a flat connection at rest, written in the components of the moving frame,
solves the equation of the interpolating data from itself to its components in the last frame.
For the sheared frames of the torus this is a solution which moves.  There the constants are
carried along too: a function times the determinant of the matrix of the frame and a constant form
at rest are killed by the linearised operator at the trivial connection, so the trace of the
velocity and its action on 1-forms enter with these signs.

* `GaugeAnalysis.isExpSmall_of_eventually_zero`: a path that stops is exponentially small.
* `GaugeAnalysis.isFlowLine_matForm_of_flat`: a flat connection at rest is a solution.
* `GaugeAnalysis.ClosedShear.isFlowLine_rest`: one on the torus that moves.
* `GaugeAnalysis.ClosedShear.linearizedOperator_rest`: the constants in the kernel.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter
open InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace GaugeAnalysis

section General

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}

/-- A smooth path of pairs that is zero near every time of `S` outside a bounded interval is
exponentially small on `S`. -/
theorem isExpSmall_of_eventually_zero (e : OrientedFrame o) {u : PairPath M}
    (hu : IsSmoothPairPath u) {S : Set ℝ} {R : ℝ}
    (h0 : ∀ t ∈ S, R < |t| → ∀ᶠ s in 𝓝 t, u s = 0) : IsExpSmall e S u := by
  have hz : ∀ j, ∀ t ∈ S, R < |t| → ∀ᶠ s in 𝓝 t, timeDeriv^[j] u s = 0 := fun j => by
    induction j with
    | zero => exact h0
    | succ j ih =>
      intro t hS ht
      filter_upwards [(ih t hS ht).eventually_nhds] with s hs
      rw [Function.iterate_succ_apply']
      refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
      · exact ((hasDerivAt_const s (0 : ℍ[ℝ])).congr_of_eventuallyEq
          (hs.mono fun r hr => by simp [hr])).deriv
      · exact ((hasDerivAt_const s (0 : ℍ[ℝ])).congr_of_eventuallyEq
          (hs.mono fun r hr => by simp [hr])).deriv
  have hw : ∀ (w : List (Fin 3)) x, e.iteratedDeriv w (0 : M → ℍ[ℝ]) x = 0 := fun w => by
    induction w with
    | nil => exact fun x => rfl
    | cons i v ih =>
      intro x
      rw [OrientedFrame.iteratedDeriv, List.foldr_cons, ← OrientedFrame.iteratedDeriv, funext ih]
      simp [OrientedFrame.deriv, Manifold.frameDeriv]
      rfl
  refine ⟨1, one_pos, fun j w => ?_⟩
  obtain ⟨C, hC⟩ := exists_bound_timeDeriv e hu j w (isCompact_Icc (a := -R) (b := R))
  refine ⟨|C| * Real.exp R, fun t hS x => ?_⟩
  rcases le_or_gt |t| R with ht | ht
  · have hle : C ≤ |C| * Real.exp R * Real.exp (-1 * |t|) := by
      rw [mul_assoc, ← Real.exp_add]
      exact (le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg C)
        (Real.one_le_exp (by linarith)))
    have h := hC t (abs_le.1 ht) x
    exact ⟨h.1.trans hle, fun a => (h.2 a).trans hle⟩
  · have hpos : (0 : ℝ) ≤ |C| * Real.exp R * Real.exp (-1 * |t|) := by positivity
    simp only [(hz j t hS ht).self_of_nhds, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, hw,
      norm_zero]
    exact ⟨hpos, fun _ => hpos⟩

variable [MeasurableSpace M] [BorelSpace M] {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

omit [CompactSpace M] in
/-- A form at rest moves by the velocity of the frame. -/
theorem hasDerivAt_matForm_matrix (B : Form M) (t : ℝ) (a : Fin 3) (x : M) :
    HasDerivAt (fun s => matForm (H.matrix s) B a x)
      (matForm (H.frameVelocity t) (matForm (H.matrix t) B) a x) t := by
  have hd : ∀ b, DifferentiableAt ℝ (fun s => H.matrix s x a b) t := fun b =>
    ((((H.smooth_frame a b).comp (contMDiff_id.prodMk contMDiff_const)).contDiff).differentiable
      (by simp)).differentiableAt
  have h : HasDerivAt (fun s => matForm (H.matrix s) B a x)
      (∑ b, deriv (fun s => H.matrix s x a b) t • B b x) t :=
    HasDerivAt.fun_sum fun b _ => (hd b).hasDerivAt.smul_const _
  convert h using 1
  have hu : IsUnit (H.matrix t x).det := (det_transition_pos e (H.frame t) x).ne'.isUnit
  have hmul : ∀ b, ∑ c, H.frameVelocity t x a c * H.matrix t x c b =
      deriv (fun s => H.matrix s x a b) t := fun b => by
    rw [← Matrix.mul_apply, Homotopy.frameVelocity, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    rfl
  simp only [matForm, Finset.smul_sum, smul_smul, ← hmul, Finset.sum_smul]
  exact Finset.sum_comm

/-- **Without perturbation a flat connection at rest is a solution**, from itself to its
components in the frame of the second choice. -/
theorem isFlowLine_matForm_of_flat (hg : ∀ t A, H.gradient t A = 0) {A₀ : Form M}
    (hA : IsConnection A₀) (hF : starCurvature e A₀ = 0) :
    H.IsFlowLine A₀ (matForm (e.transition e') A₀) fun t => matForm (H.matrix t) A₀ := by
  have hsm : ∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × M => matForm (H.matrix p.1) A₀ a p.2 := fun a =>
    contMDiff_finsetSum fun b _ => (H.smooth_frame a b).smul ((hA b).1.comp contMDiff_snd)
  have hc : ∀ t, IsConnection (matForm (H.matrix t) A₀) := fun t =>
    isConnection_matForm e (H.frame t) hA
  have hpath : ∀ (α : Form M), IsConnection α →
      IsSmoothPairPath fun t => ((0 : M → ℍ[ℝ]), matForm (H.matrix t) A₀ - α) := fun α hα =>
    ⟨contMDiff_const, fun a => (hsm a).sub ((hα a).1.comp contMDiff_snd)⟩
  have hone : matForm (e.transition e) A₀ = A₀ := by
    funext a x
    simp only [matForm, show e.transition e x = 1 from congrFun (transition_self_eq_one e) x]
    simp [Matrix.one_apply, ite_smul]
  refine ⟨hc, hsm, fun t a x => ?_, ?_, ?_⟩
  · have hFt : starCurvature (H.frame t) (matForm (H.matrix t) A₀) = 0 := by
      rw [Homotopy.matrix, starCurvature_matForm_transition e (H.frame t) hA, hF]
      funext a x
      simp [matForm]
    rw [(hasDerivAt_matForm_matrix H A₀ t a x).deriv, hFt, hg]
    simp
  · refine isExpSmall_of_eventually_zero e (hpath A₀ hA) (R := 0) fun t ht h => ?_
    have htneg : t < 0 := lt_of_le_of_ne ht fun h0 => by simp [h0] at h
    filter_upwards [eventually_lt_nhds htneg] with s hs
    simp [Homotopy.matrix, H.frame_left s hs.le, hone]
  · refine isExpSmall_of_eventually_zero e (hpath _ (isConnection_matForm e e' hA)) (R := 1)
      fun t ht h => ?_
    rw [abs_of_nonneg (mem_Ici.1 ht)] at h
    filter_upwards [eventually_gt_nhds h] with s hs
    simp [Homotopy.matrix, H.frame_right s hs.le]

end General

namespace ClosedShear

/-- The abelian form `(0, f i, 0)` for the cosine `f` of the second coordinate. -/
def waveForm : Form (Manifold.FlatTorus 3) :=
  ![0, fun q => Complex.reCLM.smulRight (SingularInstanton.imUnit 0)
    (Manifold.FlatTorus.torusPhase ![0, 1, 0] q), 0]

/-- It is a connection. -/
theorem isConnection_waveForm : IsConnection waveForm := fun a => by
  fin_cases a
  · exact ⟨contMDiff_const, fun _ => rfl⟩
  · exact ⟨(Manifold.FlatTorus.contMDiff_iff_contDiff_comp_proj _).2
      ((ContinuousLinearMap.contDiff _).comp (Manifold.FlatTorus.contDiff_torusPhase _)),
      fun q => by simp [waveForm, show (SingularInstanton.imUnit 0).re = 0 from rfl]⟩
  · exact ⟨contMDiff_const, fun _ => rfl⟩

/-- The derivatives of its second component. -/
theorem deriv_waveForm (a : Fin 3) (q : Manifold.FlatTorus 3) :
    torusModel.deriv a (waveForm 1) q = if a = 1 then
      (-(2 * Real.pi) * (Manifold.FlatTorus.torusPhase ![0, 1, 0] q).im) •
        SingularInstanton.imUnit 0 else 0 := by
  change Manifold.frameDeriv Manifold.FlatTorus.torusFrame a
    (fun x => (Complex.reCLM.smulRight (SingularInstanton.imUnit 0) : ℂ →L[ℝ] ℍ[ℝ])
      (Manifold.FlatTorus.torusPhase ![0, 1, 0] x)) q = _
  rw [Manifold.FlatTorus.frameDeriv_torusFrame_clm_comp _
    ((Manifold.FlatTorus.contDiff_torusPhase _).of_le (by simp)),
    Manifold.FlatTorus.frameDeriv_torusPhase]
  fin_cases a <;> simp [mul_assoc]

/-- It is flat in the coordinate frame. -/
theorem starCurvature_waveForm : starCurvature torusModel waveForm = 0 := by
  funext a q
  have h0 : waveForm 0 = fun _ => 0 := rfl
  have h2 : waveForm 2 = fun _ => 0 := rfl
  fin_cases a <;>
    simp [starCurvature, torusModel_structureFunction, torusModel_deriv_const, deriv_waveForm,
      Ring.lie_def, h0, h2]

/-- The data with sheared frames have no gradient. -/
theorem gradient_shearHomotopy (t : ℝ) (A : Form (Manifold.FlatTorus 3)) :
    shearHomotopy.gradient t A = 0 := by
  funext a x
  simp [Homotopy.gradient, Homotopy.baseGradient, PerturbationFamily.gradient, constantFamily,
    loopFreeFamily, PerturbationFamily.ofConstant, matForm]

/-- Their first and last frames differ by the sheared matrix. -/
theorem transition_shearedFrame :
    torusModel.transition shearedFrame = fun _ => shearMatrix 1 :=
  funext fun x => Matrix.ext fun a b => coeff_matrixFrame _ _ x a b

/-- **A solution that moves**: the flat wave at rest, in the components of the sheared frames,
whose end is not flat when read in the first frame. -/
theorem isFlowLine_rest :
    shearHomotopy.IsFlowLine waveForm (matForm (fun _ => shearMatrix 1) waveForm)
        (fun t => matForm (shearHomotopy.matrix t) waveForm) ∧
      starCurvature torusModel (matForm (fun _ => shearMatrix 1) waveForm) ≠ 0 := by
  refine ⟨transition_shearedFrame ▸ isFlowLine_matForm_of_flat shearHomotopy
    gradient_shearHomotopy isConnection_waveForm starCurvature_waveForm, fun h => ?_⟩
  have hcomp : ∀ a, matForm (fun _ => shearMatrix 1) waveForm a =
      if a = 2 then fun _ => 0 else waveForm 1 := fun a => by
    funext q
    fin_cases a <;> simp [matForm, shearMatrix, waveForm, Fin.sum_univ_three]
  have hq := congrArg QuaternionAlgebra.imI
    (congrFun (congrFun h 2) (Manifold.FlatTorus.proj (WithLp.toLp 2 ![(0 : ℝ), 1 / 4, 0])))
  simp [starCurvature, torusModel_structureFunction, hcomp, deriv_waveForm, Ring.lie_def,
    Manifold.FlatTorus.torusPhase_proj, show (SingularInstanton.imUnit 0).imI = 1 from rfl,
    Fin.sum_univ_three] at hq
  norm_num [Complex.exp_im, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring] at hq

/-- **The constants in the kernel at the trivial connection**: a constant times the determinant
of the matrix of the moving frame, and a constant 1-form at rest. -/
theorem linearizedOperator_rest (q : ℍ[ℝ]) (B : Fin 3 → ℍ[ℝ]) (t : ℝ) :
    shearHomotopy.linearizedOperator (fun _ => 0)
      (fun s => ((fun _ => (1 + Real.smoothTransition s) • q),
        matForm (shearHomotopy.matrix s) (fun a _ => B a))) t = 0 := by
  set X : Form (Manifold.FlatTorus 3) := fun a _ => B a
  set T := shearMatrix (Real.smoothTransition t)
  have hT := det_shearMatrix_step_pos t
  have hfr : shearHomotopy.frame t = matrixFrame T hT := rfl
  have hstr : ∀ i j k x,
      Manifold.structureFunction (matrixFrame T hT).isFrame i j k x = 0 := fun i j k x => by
    change Manifold.structureFunction (isLocalFrameOn_matrixField T hT.ne') i j k x = 0
    exact (Manifold.structureFunction_matrix_smul
      Manifold.FlatTorus.isLocalFrameOn_torusFrame hT.ne'.isUnit i j k x).trans
      (by simp [Manifold.FlatTorus.structureFunction_torusFrame])
  have hd : ∀ (a : Fin 3) (p : ℍ[ℝ]), (matrixFrame T hT).deriv a (fun _ => p) = 0 := fun a p => by
    funext x
    simp [OrientedFrame.deriv, Manifold.frameDeriv, mfderiv_const]
    rfl
  have hX : ∀ a, matForm (shearHomotopy.matrix t) X a = fun _ => ∑ b, T a b • B b := fun a => by
    funext x
    simp [matForm, matrix_shearHomotopy, X, T]
  have hs : HasDerivAt (fun s => 1 + Real.smoothTransition s)
      (deriv Real.smoothTransition t) t :=
    (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt).const_add
      1
  have htr : ∀ x, (shearHomotopy.frameVelocity t x).trace * (1 + Real.smoothTransition t) =
      deriv Real.smoothTransition t := fun x => by
    have := Real.smoothTransition.nonneg t
    rw [frameVelocity_shearHomotopy, Matrix.trace_smul]
    simp [Matrix.trace, Fin.sum_univ_three]
    field_simp
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp only [Homotopy.linearizedOperator, timeDeriv, Homotopy.operatorAt, hfr, Prod.fst_sub,
      Prod.fst_add, Pi.sub_apply, Pi.add_apply, smul_smul, htr,
      (hs.smul_const q).deriv]
    simp [extendedHessian, covAdjoint, hX, hd, Manifold.frameDivergence, hstr, Ring.lie_def,
      Pi.zero_def]
  · simp only [Homotopy.linearizedOperator, timeDeriv, Homotopy.operatorAt, hfr, Prod.snd_sub,
      Prod.snd_add, Pi.sub_apply, Pi.add_apply, gradient_shearHomotopy, Pi.zero_apply,
      _root_.deriv_const, (hasDerivAt_matForm_matrix shearHomotopy X t a x).deriv]
    simp [extendedHessian, covDeriv, starCovCurl, hX, hd, hstr, Ring.lie_def, Pi.zero_def]

end ClosedShear

end GaugeAnalysis
