/-
The linearised operator of interpolating data as an equation with a moving Hessian on the fields of
the first frame.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FrameContinuity
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PointwisePath
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SectionTransfer
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.HomotopyDerivative
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.PathGaugeRow
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.FrameBounds

/-!
# The operator of interpolating data on the fields of one frame

Multiplied by the root of the ratio of the volumes, a path of pairs in the moving frame becomes a
path of fields of the first frame.  It carries the linearised operator of interpolating data to
the equation of the moving Hessian of the trivial connection, plus a term without derivatives in
the time: the connection, the derivative of the gradient and the velocity of the frame.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.operatorEnd H t hA`: the operator at a time on fields.
* `FarTopology.InstantonClosed.Cylinder.homotopyTerm H t hA`: the term beside the moving Hessian.
* `FarTopology.InstantonClosed.Cylinder.movingField H u`: the path of fields of a path of pairs.

## Main results

* `FarTopology.InstantonClosed.Cylinder.hasDerivAt_movingField`: the equation point by point.
* `FarTopology.InstantonClosed.Cylinder.isWeakPath_movingField`: the equation in the completion.
-/

open Set Module MeasureTheory UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

omit [MeasurableSpace M] [BorelSpace M] in
/-- The values of the fields of a smooth path, jointly smooth in time and point, do not depend on
the frame. -/
theorem isSmoothFamily_smoothField (F : ℝ → OrientedFrame o) (u : smoothPaths M) :
    IsSmoothFamily fun t => ⇑(smoothField (F t) u t) := by
  have hu := u.2
  have h : IsSmoothFamily fun t x => pairVec ((u : PairPath M) t) x :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm :
      (Fin 4 → ℍ[ℝ]) →L[ℝ] PairValue).contMDiff.comp (contMDiff_pi_space.2 fun k => by
        fin_cases k
        · exact hu.1.1
        · exact hu.1.2 0
        · exact hu.1.2 1
        · exact hu.1.2 2)
  refine (imaginaryValues.orthogonalProjectionOnto.contMDiff.comp h).congr fun p => ?_
  dsimp only [Function.comp_apply]
  rw [← toPair_smoothField (e := F p.1) u p.1, pairVec_toPair]
  exact (imaginaryValues.orthogonalProjectionOnto_mem_subspace_eq_self _).symm

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

/-- The entries of the velocity of the frame are smooth in time and point. -/
theorem isSmoothFamily_frameVelocity (a b : Fin 3) :
    IsSmoothFamily fun t x => H.frameVelocity t x a b := by
  have hs : ∀ a b, IsSmoothFamily fun t x => e.transition (H.frame t) x a b := H.smooth_frame
  have hd := isSmoothFamily_matrixVelocity hs
  have hi : ∀ a b, IsSmoothFamily fun t x => (H.frame t).transition e x a b := fun a b =>
    contMDiff_transition_from_frame H a b
  have h : IsSmoothFamily fun t x => ∑ c,
      matrixVelocity (fun t => e.transition (H.frame t)) t x a c *
        (H.frame t).transition e x c b :=
    contMDiff_finsetSum fun c _ => (hd a c).mul (hi c b)
  refine h.congr fun p => ?_
  change ((Matrix.of fun a b => deriv (fun s => H.matrix s p.2 a b) p.1) *
    (H.matrix p.1 p.2)⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) a b = _
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
  exact congrFun (congrFun (congrFun (inv_transition e (H.frame p.1)) p.2) c) b

/-- Half the trace of the velocity of the frame is smooth. -/
theorem contMDiff_half_trace (t : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => (H.frameVelocity t x).trace / 2 := by
  simp only [Matrix.trace_fin_three, div_eq_mul_inv]
  exact ((((contMDiff_slice (isSmoothFamily_frameVelocity H 0 0) t).add
    (contMDiff_slice (isSmoothFamily_frameVelocity H 1 1) t)).add
    (contMDiff_slice (isSmoothFamily_frameVelocity H 2 2) t))).mul contMDiff_const

/-- The components are moved to components by the velocity of the frame. -/
theorem isConnection_matForm_frameVelocity (t : ℝ) {b : Form M} (hb : IsConnection b) :
    IsConnection (matForm (H.frameVelocity t) b) := fun a =>
  ⟨contMDiff_finsetSum fun c _ =>
      (contMDiff_slice (isSmoothFamily_frameVelocity H a c) t).smul (hb c).1,
    fun x => by simp [matForm, Fin.sum_univ_three, (hb 0).2 x, (hb 1).2 x, (hb 2).2 x]⟩

variable [CompactSpace M]

/-- At a connection the operator at a time is the extended Hessian of the frame of the time plus
the terms of the gradient and of the velocity of the frame. -/
theorem operatorAt_eq (t : ℝ) {A : Form M} (hA : IsConnection A) {u : Pair M}
    (hu : IsConnection u.2) : H.operatorAt t A u = extendedHessian (H.frame t) A u +
      (fun x => (H.frameVelocity t x).trace • u.1 x,
        homotopyGradientDeriv H t A u.2 + matForm (H.frameVelocity t) u.2) :=
  congrArg (extendedHessian (H.frame t) A u + ·) (Prod.ext rfl
    (congrArg (· + _) (funext fun a => funext fun x => deriv_homotopyGradient_line H t hA hu a x)))

/-- The operator at a time on smooth pairs gives smooth pairs. -/
theorem isSmoothPair_operatorAt (t : ℝ) {A : Form M} (hA : IsConnection A) {u : Pair M}
    (hu : IsSmoothPair u) : IsSmoothPair (H.operatorAt t A u) := by
  rw [operatorAt_eq H t hA hu.2.2]
  refine (isSmoothPair_extendedHessian (H.frame t) hA hu).add ⟨?_, fun x => ?_,
    (isConnection_homotopyGradientDeriv H t hA hu.2.2).add
      (isConnection_matForm_frameVelocity H t hu.2.2)⟩
  · simp only [Matrix.trace_fin_three]
    exact (((contMDiff_slice (isSmoothFamily_frameVelocity H 0 0) t).add
      (contMDiff_slice (isSmoothFamily_frameVelocity H 1 1) t)).add
      (contMDiff_slice (isSmoothFamily_frameVelocity H 2 2) t)).smul hu.1
  · simp [hu.2.1 x]

/-- **The operator at a time on the fields of its frame.** -/
def operatorEnd (t : ℝ) {A : Form M} (hA : IsConnection A) : End ℝ (PairFields (H.frame t)) :=
  liftPairMap (H.operatorAt t A) (fun _ hu => isSmoothPair_operatorAt H t hA hu)
    (fun u v hu hv => by
      rw [operatorAt_eq H t hA (hu.add hv).2.2, operatorAt_eq H t hA hu.2.2,
        operatorAt_eq H t hA hv.2.2, extendedHessian_add _ _ hu hv, Prod.snd_add, Prod.fst_add,
        homotopyGradientDeriv_add H t hA hu.2.2 hv.2.2, matForm_add,
        add_add_add_comm (extendedHessian (H.frame t) A u) (_, _)]
      congr 1
      refine Prod.ext (funext fun x => ?_) ?_
      · simp
      · simp only [Prod.snd_add]
        abel)
    fun u c hu => by
      rw [operatorAt_eq H t hA (hu.smul c).2.2, operatorAt_eq H t hA hu.2.2,
        extendedHessian_smul _ _ hu c, Prod.smul_snd, Prod.smul_fst,
        homotopyGradientDeriv_smul H t c hA hu.2.2, matForm_smul, smul_add]
      congr 1
      refine Prod.ext (funext fun x => ?_) ?_
      · simp [smul_comm c]
      · simp [smul_add]

/-- The operator on fields is the operator. -/
@[simp]
theorem toPair_operatorEnd (t : ℝ) {A : Form M} (hA : IsConnection A)
    (u : PairFields (H.frame t)) :
    toPair (operatorEnd H t hA u) = H.operatorAt t A (toPair u) :=
  toPair_liftPairMap ..

/-- **The term beside the moving Hessian**, on the fields of the first frame. -/
def homotopyTerm (t : ℝ) {A : Form M} (hA : IsConnection A) : End ℝ (PairFields e) :=
  mulField
      (fun x => ((H.frameVelocity t x).trace / 2) • ContinuousLinearMap.id ℝ imaginaryValues)
      ((contMDiff_half_trace H t).smul contMDiff_const) -
    (frameFields e (H.frame t)).toLinearEquiv.conj
      (operatorEnd H t hA - extendedHessianEnd isConnection_trivial)

/-- The moving Hessian less the term is the operator, less the rate of the density. -/
theorem frameHessian_sub_homotopyTerm (t : ℝ) {A : Form M} (hA : IsConnection A)
    (u : PairFields (H.frame t)) (x : M) :
    (frameHessian e (H.frame t) (frameFields e (H.frame t) u) -
      homotopyTerm H t hA (frameFields e (H.frame t) u)) x =
      rootDensity e (H.frame t) x • operatorEnd H t hA u x -
        ((H.frameVelocity t x).trace / 2) • rootDensity e (H.frame t) x • u x := by
  simp only [homotopyTerm, frameHessian_apply, LinearMap.sub_apply, LinearEquiv.conj_apply_apply,
    LinearIsometryEquiv.coe_toLinearEquiv, ← LinearIsometryEquiv.toLinearEquiv_symm,
    LinearIsometryEquiv.symm_apply_apply, FrameFields.coe_sub, Pi.sub_apply,
    mulField_apply, smul_apply, ContinuousLinearMap.id_apply, frameFields_apply,
    smul_sub]
  abel

omit [CompactSpace M] in
/-- **The rate of the root of the ratio of the volumes** is minus half the trace of the velocity
of the frame. -/
theorem hasDerivAt_rootDensity (t : ℝ) (x : M) :
    HasDerivAt (fun s => rootDensity e (H.frame s) x)
      (-((H.frameVelocity t x).trace / 2) * rootDensity e (H.frame t) x) t := by
  have hd := hasDerivAt_det_transition (e := e) (F := H.frame) H.smooth_frame t x
  have hpos : ∀ s, 0 < (e.transition (H.frame s) x).det := fun s => det_transition_pos e _ x
  have heq : ∀ s, rootDensity e (H.frame s) x = √(e.transition (H.frame s) x).det⁻¹ := fun s => by
    rw [rootDensity_eq_sqrt, abs_of_pos (hpos s)]
  simp only [heq]
  refine ((hd.inv (hpos t).ne').sqrt (inv_ne_zero (hpos t).ne')).congr_deriv ?_
  rw [show H.frameVelocity t x = pathVelocity e H.frame t x from rfl]
  set d := (e.transition (H.frame t) x).det
  have hd0 : d ≠ 0 := (hpos t).ne'
  have hs : √d⁻¹ ≠ 0 := (Real.sqrt_pos.2 (inv_pos.2 (hpos t))).ne'
  have hsq : √d⁻¹ * √d⁻¹ * d = 1 := by
    rw [Real.mul_self_sqrt (inv_pos.2 (hpos t)).le, inv_mul_cancel₀ hd0]
  rw [Pi.inv_apply]
  set r := √d⁻¹
  field_simp
  linear_combination (pathVelocity e H.frame t x).trace * hsq

/-- The path of fields of the first frame of a path of pairs in the moving frame. -/
def movingField (u : smoothPaths M) (t : ℝ) : PairFields e :=
  frameFields e (H.frame t) (smoothField (H.frame t) u t)

/-- The path of fields is smooth in time and point. -/
theorem isSmoothFamily_movingField (u : smoothPaths M) :
    IsSmoothFamily fun t => ⇑(movingField H u t) :=
  (isSmoothFamily_rootDensity (e := e) H.frame H.smooth_frame).smul
    (isSmoothFamily_smoothField H.frame u)

variable {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))

/-- **The equation point by point.**  The linearised operator of a path of pairs is the derivative
in time of its fields less the moving Hessian, plus the term. -/
theorem hasDerivAt_movingField {u w : smoothPaths M}
    (hw : ∀ t, H.linearizedOperator A (u : PairPath M) t = (w : PairPath M) t) (t : ℝ) (x : M) :
    HasDerivAt (fun s => movingField H u s x)
      ((movingField H w t + (frameHessian e (H.frame t) (movingField H u t) -
        homotopyTerm H t (hA t) (movingField H u t))) x) t := by
  have hf := isSmoothFamily_smoothField H.frame u
  have hd : HasDerivAt (fun s => smoothField (H.frame s) u s x)
      (deriv (fun s => smoothField (H.frame s) u s x) t) t :=
    ((contDiff_time hf x).differentiable (by simp) t).hasDerivAt
  refine ((hasDerivAt_rootDensity H t x).fun_smul hd).congr_deriv ?_
  rw [FrameFields.coe_add, Pi.add_apply, movingField, movingField,
    frameHessian_sub_homotopyTerm H t (hA t), frameFields_apply, smul_smul]
  have hdv : deriv (fun s => smoothField (H.frame s) u s x) t =
      smoothField (H.frame t) w t x + operatorEnd H t (hA t) (smoothField (H.frame t) u t) x := by
    have hwt := hw t
    rw [Homotopy.linearizedOperator, sub_eq_iff_eq_add] at hwt
    refine Subtype.ext (PiLp.ext fun k => ?_)
    let L : imaginaryValues →L[ℝ] ℍ[ℝ] :=
      (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) k).comp imaginaryValues.subtypeL
    have hk : HasDerivAt (fun s => pairVec ((u : PairPath M) s) x k)
        (pairVec (timeDeriv (u : PairPath M) t) x k) t := by
      fin_cases k
      · exact ((contDiff_time (F := fun t => ((u : PairPath M) t).1) u.2.1.1 x).differentiable
          (by simp) t).hasDerivAt
      all_goals exact ((contDiff_time (F := fun t => ((u : PairPath M) t).2 _) (u.2.1.2 _)
        x).differentiable (by simp) t).hasDerivAt
    have hL : HasDerivAt (fun s => pairVec ((u : PairPath M) s) x k)
        (L (deriv (fun s => smoothField (H.frame s) u s x) t)) t := by
      refine (L.hasFDerivAt.comp_hasDerivAt t hd).congr_of_eventuallyEq (.of_forall fun s => ?_)
      show _ = ((smoothField (H.frame s) u s x : imaginaryValues) : PairValue) k
      rw [← pairVec_toPair, toPair_smoothField]
    refine (hL.unique hk).trans ?_
    rw [Submodule.coe_add, ← pairVec_toPair, ← pairVec_toPair, toPair_operatorEnd,
      toPair_smoothField, toPair_smoothField, hwt]
    fin_cases k <;> simp [pairVec]
  rw [hdv]
  simp only [smul_add, neg_mul, neg_smul]
  abel

variable [T2Space M]

/-- **The equation in the completion.**  If a path of operators of the completion extends the
term, the fields of a path of pairs solve weakly the equation of the moving Hessian with the
fields of its linearised operator as right hand side. -/
theorem isWeakPath_movingField
    {B : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hB : ∀ t (v : PairFields e), B t (v : Completion (PairFields e)) =
      (homotopyTerm H t (hA t) v : Completion (PairFields e)))
    {u w : smoothPaths M}
    (hw : ∀ t, H.linearizedOperator A (u : PairPath M) t = (w : PairPath M) t) :
    IsWeakPath toCompletion (movingHessian e H.frame) B
      (fun t => (movingField H w t : Completion (PairFields e)))
      fun t => (movingField H u t : Completion (PairFields e)) := fun φ t => by
  have hf : IsSmoothFamily fun s x => ⟪movingField H u s x, φ x⟫ :=
    (contDiff_inner (𝕜 := ℝ)).comp_contMDiff
      ((isSmoothFamily_movingField H u).prodMk_space (φ.contMDiff.comp contMDiff_snd))
  have h := hasDerivAt_integral_family (e := e)
    (fun s => (contMDiff_slice hf s).continuous) (contMDiff_timeDeriv hf).continuous
    (fun s x => ((contDiff_time hf x).differentiable (by simp) s).hasDerivAt) t
  simp only [((hasDerivAt_movingField H hA hw _ _).inner ℝ (hasDerivAt_const _ (φ _))).deriv,
    inner_zero_right, zero_add, ← FrameFields.inner_def] at h
  simp only [hB, movingHessian, LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply,
    inner_neg_right, Completion.inner_coe, sub_neg_eq_add]
  refine h.congr_deriv ?_
  rw [inner_add_left, inner_sub_left, inner_frameHessian]
  ring

end FarTopology.InstantonClosed.Cylinder
