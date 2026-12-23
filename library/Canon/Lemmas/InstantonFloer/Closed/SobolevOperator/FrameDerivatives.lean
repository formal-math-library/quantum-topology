/-
The norm of class `L²_1` of a pair on a closed 3-manifold with a frame.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FieldPathExists

/-!
# Derivatives along the frame in square mean

The extended Hessian of a connection is elliptic.  So the derivatives of a pair along the frame are
bounded in square mean by the pair and its image, and conversely.

## Main definition

* `FarTopology.InstantonClosed.derivEnd e i`: the derivative along a field of the frame.

## Main results

* `FarTopology.InstantonClosed.exists_norm_derivEnd_sq_le`,
  `FarTopology.InstantonClosed.exists_norm_extendedHessianEnd_sq_le`: **the two bounds.**
-/

open Set Module MeasureTheory UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {A : Form M} (hA : IsConnection A)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
variable (e) in
/-- The derivative along the frame as an operator on fields. -/
def derivEnd (i : Fin 3) : End ℝ (PairFields e) where
  toFun U := FrameFields.mk e.isFrame (Manifold.frameDeriv e.toFun i ⇑U)
    (contMDiff_frameDeriv' e.isFrame i U.contMDiff)
  map_add' U V := FrameFields.ext' (frameDeriv_add' i U.contMDiff V.contMDiff)
  map_smul' c U := FrameFields.ext' <| funext fun x =>
    Manifold.frameDeriv_clm_apply e.toFun i (c • ContinuousLinearMap.id ℝ imaginaryValues)
      (U.contMDiff.mdifferentiableAt (by simp))

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The pair of the derivative of a field. -/
theorem toPair_derivEnd (U : PairFields e) (i : Fin 3) :
    toPair (derivEnd e i U) = (e.deriv i (toPair U).1, fun k => e.deriv i ((toPair U).2 k)) := by
  obtain ⟨h1, -, h2⟩ := isSmoothPair_toPair U
  have h (x : M) (k : Fin 4) := congrArg (fun p : PairValue => p k)
    ((coe_frameDeriv_field U i x).trans (frameDeriv_pairVec e h1 (fun a => (h2 a).1) i x))
  refine Prod.ext (funext fun x => h x 0) (funext fun k => funext fun x => ?_)
  fin_cases k
  · exact h x 1
  · exact h x 2
  · exact h x 3

omit [T2Space M] in
/-- The norm of first order. -/
theorem jetNorm_one (U : PairFields e) :
    jetNorm e.toFun 1 ⇑U = ‖U‖ + ∑ i, ‖derivEnd e i U‖ := by
  simp only [jetNorm, FrameFields.norm_eq]
  rfl

/-- **The derivatives are bounded** by the extended Hessian. -/
theorem exists_norm_derivEnd_sq_le : ∃ C, 0 ≤ C ∧ ∀ (U : PairFields e) (i : Fin 3),
    ‖derivEnd e i U‖ ^ 2 ≤ C * (‖U‖ ^ 2 + ‖extendedHessianEnd hA U‖ ^ 2) := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) hA
  set hT := solvableOperator_extendedHessianEnd (e := e) hA
  obtain ⟨C, hC, h⟩ := exists_jetNorm_le_norm_shiftEquiv_pow inner_imaginarySymbol
    imaginarySymbol_clifford hY hD hT 1
  refine ⟨C ^ 2 * (2 * (1 + hT.shiftConst ^ 2)), by positivity, fun U i => ?_⟩
  have h1 := h U
  rw [jetNorm_one, pow_one, SpectralFlow.SolvableOperator.shiftEquiv_apply] at h1
  have h2 : ‖extendedHessianEnd hA U - hT.shiftConst • U‖ ≤
      ‖extendedHessianEnd hA U‖ + |hT.shiftConst| * ‖U‖ :=
    (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
  have h3 : ‖derivEnd e i U‖ ≤ ‖U‖ + ∑ i, ‖derivEnd e i U‖ :=
    (Finset.single_le_sum (f := fun i => ‖derivEnd e i U‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left (norm_nonneg _))
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (h3.trans (h1.trans (mul_le_mul_of_nonneg_left h2 hC))) 2).trans ?_
  rw [mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
  have h5 := sq_abs hT.shiftConst
  nlinarith [sq_nonneg (‖extendedHessianEnd hA U‖ - |hT.shiftConst| * ‖U‖), sq_nonneg ‖U‖,
    mul_nonneg (sq_nonneg hT.shiftConst) (sq_nonneg ‖extendedHessianEnd hA U‖)]

/-- **The extended Hessian is bounded** by the derivatives. -/
theorem exists_norm_extendedHessianEnd_sq_le : ∃ C, 0 ≤ C ∧ ∀ U : PairFields e,
    ‖extendedHessianEnd hA U‖ ^ 2 ≤ C * (‖U‖ ^ 2 + ∑ i, ‖derivEnd e i U‖ ^ 2) := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) hA
  set hT := solvableOperator_extendedHessianEnd (e := e) hA
  obtain ⟨C, hC, h⟩ := exists_norm_shiftEquiv_pow_le_jetNorm hY hD hT 1
  refine ⟨5 * (C + |hT.shiftConst|) ^ 2, by positivity, fun U => ?_⟩
  have h1 := h U
  rw [jetNorm_one, pow_one, SpectralFlow.SolvableOperator.shiftEquiv_apply] at h1
  have h2 := (norm_le_norm_sub_add (extendedHessianEnd hA U) (hT.shiftConst • U)).trans
    (add_le_add h1 (norm_smul_le _ _))
  have h3 : ‖extendedHessianEnd hA U‖ ≤ (C + |hT.shiftConst|) * (‖U‖ + ∑ i, ‖derivEnd e i U‖) := by
    refine h2.trans ?_
    rw [add_mul, Real.norm_eq_abs]
    have h4 : 0 ≤ ∑ i, ‖derivEnd e i U‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h4) (abs_nonneg _))
  refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
  rw [mul_pow, mul_comm 5, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simp only [Fin.sum_univ_three]
  set x := ‖U‖
  set a := ‖derivEnd e 0 U‖
  set b := ‖derivEnd e 1 U‖
  set c := ‖derivEnd e 2 U‖
  nlinarith [sq_nonneg (x - a), sq_nonneg (x - b), sq_nonneg (x - c), sq_nonneg (a - b),
    sq_nonneg (a - c), sq_nonneg (b - c), sq_nonneg x, sq_nonneg a, sq_nonneg b, sq_nonneg c]

/-- The derivatives along the frame of a bounded path are continuous in square mean. -/
theorem Cylinder.IsBddPairPath.continuous_derivEnd {u : PairPath M}
    (hu : Cylinder.IsBddPairPath e u) (i : Fin 3) :
    Continuous fun t => (derivEnd e i (hu.fieldPath t) : Completion (PairFields e)) := by
  have hA : IsConnection (0 : Form M) := fun a => ⟨contMDiff_const, fun x => rfl⟩
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) hA
  set hT := solvableOperator_extendedHessianEnd (e := e) hA
  obtain ⟨C, hC, h⟩ := exists_jetNorm_le_norm_shiftEquiv_pow inner_imaginarySymbol
    imaginarySymbol_clifford hY hD hT 1
  have h1 (U : PairFields e) : ‖derivEnd e i U‖ ≤ C * ‖hT.embed 1 U‖ := by
    rw [SpectralFlow.SolvableOperator.norm_embed]
    refine le_trans ?_ (h U)
    rw [jetNorm_one]
    exact (Finset.single_le_sum (f := fun i => ‖derivEnd e i U‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left (norm_nonneg _))
  have hc := hu.continuous_embed_fieldPath hA 1
  refine continuous_iff_continuousAt.2 fun t => tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_)
      (by simpa using ((hc.tendsto t).sub_const (hT.embed 1 (hu.fieldPath t))).norm.const_mul C)
  rw [← Completion.coe_sub, ← map_sub, Completion.norm_coe, ← map_sub]
  exact h1 _

end FarTopology.InstantonClosed
