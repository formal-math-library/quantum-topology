/-
The linearised operator of interpolating data and its complex linear companion as moving equations.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ComplexEnd
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ComplexPathFraming
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.HomotopyOperator
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.MovingSectionTransfer
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PathOperatorTerm

/-!
# The two operators along a solution of interpolating data

Along a path of connections the linearised operator of interpolating data is carried by the fields
of the first frame to the equation of the moving Hessian with the term `homotopyTerm`.  The complex
linear operator of orientations is carried to it with the complex linear part of that term, the
complex structure, and the part of the moving Hessian that is not complex linear, which is a
multiplication; so this term is a path of order zero where `homotopyTerm` is one.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.complexTerm H hA t`: the term of the complex operator.

## Main results

* `FarTopology.InstantonClosed.Cylinder.isMovingOperator_linearizedOperator`,
  `FarTopology.InstantonClosed.Cylinder.isMovingOperator_complexOperator`: the equations.
* `FarTopology.InstantonClosed.Cylinder.exists_isZeroOrderPath_complexTerm`: the order zero.
* `FarTopology.InstantonClosed.Cylinder.isLinearMap_homotopyOperator`,
  `FarTopology.InstantonClosed.Cylinder.isLinearMap_complexOperator`,
  `FarTopology.InstantonClosed.Cylinder.complexOperator_pairI`: linearity.
-/

open Set Module MeasureTheory UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The derivative in time of a smooth path is one. -/
theorem timeDeriv_mem_smoothPaths {u : PairPath M} (hu : u ∈ smoothPaths M) :
    timeDeriv u ∈ smoothPaths M := by
  have h0 : IsSmoothFamily fun t x => (u t).1 x := hu.1.1
  have h1 : ∀ a, IsSmoothFamily fun t x => (u t).2 a x := fun a => hu.1.2 a
  have hre : ∀ {v : ℝ → M → ℍ[ℝ]}, IsSmoothFamily v → (∀ t x, (v t x).re = 0) →
      ∀ t x, (deriv (fun s => v s x) t).re = 0 := fun {v} hv h t x => by
    let L : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun q => q.re
        map_add' := fun a b => rfl
        map_smul' := fun c a => rfl }
    have hd := L.hasFDerivAt.comp_hasDerivAt t
      (((contDiff_time hv x).differentiable (by simp)) t).hasDerivAt
    have hz : (L ∘ fun s => v s x) = fun _ => 0 := funext fun s => h s x
    rw [hz] at hd
    exact hd.unique (hasDerivAt_const t (0 : ℝ))
  exact ⟨⟨contMDiff_timeDeriv h0, fun a => contMDiff_timeDeriv (h1 a)⟩, fun t x =>
    ⟨hre h0 (fun t x => (hu.2 t x).1) t x, fun a => hre (h1 a) (fun t x => (hu.2 t x).2 a) t x⟩⟩

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {e e' : OrientedFrame o}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- The derivative in time of the values of the fields of a path. -/
theorem hasDerivAt_smoothField (f : OrientedFrame o) (u : smoothPaths M) (t : ℝ) (x : M) :
    HasDerivAt (fun s => smoothField f u s x)
      (smoothField f ⟨timeDeriv (u : PairPath M), timeDeriv_mem_smoothPaths u.2⟩ t x) t := by
  have hd : HasDerivAt (fun s => smoothField f u s x)
      (deriv (fun s => smoothField f u s x) t) t :=
    ((contDiff_time (isSmoothFamily_smoothField (fun _ => f) u) x).differentiable (by simp)
      t).hasDerivAt
  refine hd.congr_deriv (Subtype.ext (PiLp.ext fun k => ?_))
  let L : imaginaryValues →L[ℝ] ℍ[ℝ] :=
    (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) k).comp imaginaryValues.subtypeL
  have hL : HasDerivAt (fun s => pairVec ((u : PairPath M) s) x k)
      (L (deriv (fun s => smoothField f u s x) t)) t := by
    refine (L.hasFDerivAt.comp_hasDerivAt t hd).congr_of_eventuallyEq (.of_forall fun s => ?_)
    show _ = ((smoothField f u s x : imaginaryValues) : PairValue) k
    rw [← pairVec_toPair, toPair_smoothField]
  have hk : HasDerivAt (fun s => pairVec ((u : PairPath M) s) x k)
      (pairVec (timeDeriv (u : PairPath M) t) x k) t := by
    fin_cases k
    · exact ((contDiff_time (F := fun t => ((u : PairPath M) t).1) u.2.1.1 x).differentiable
        (by simp) t).hasDerivAt
    all_goals exact ((contDiff_time (F := fun t => ((u : PairPath M) t).2 _) (u.2.1.2 _)
      x).differentiable (by simp) t).hasDerivAt
  refine (hL.unique hk).trans ?_
  rw [← pairVec_toPair, toPair_smoothField]

variable [T2Space M] {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}
  {π' : P'.Element} (H : Homotopy P π P' π')

/-- **The fields of a path in the moving frame have weak derivatives**: those of its derivative
in time, less the rate of the density. -/
theorem hasDerivAt_inner_pathPairFields (u : smoothPaths M) (t : ℝ) (φ : PairFields e) :
    HasDerivAt (fun s => ⟪pathPairFields e H.frame u s, φ⟫)
      ⟪frameFields e (H.frame t) (smoothField (H.frame t)
          ⟨timeDeriv (u : PairPath M), timeDeriv_mem_smoothPaths u.2⟩ t) -
        mulField
          (fun x => ((H.frameVelocity t x).trace / 2) • ContinuousLinearMap.id ℝ imaginaryValues)
          ((contMDiff_half_trace H t).smul contMDiff_const)
          (pathPairFields e H.frame u t), φ⟫ t := by
  set du : smoothPaths M := ⟨timeDeriv (u : PairPath M), timeDeriv_mem_smoothPaths u.2⟩
  have hval : ∀ (v : smoothPaths M) s r x,
      smoothField (H.frame r) v s x = smoothField e v s x := fun v s r x => Subtype.ext (by
    rw [← pairVec_toPair, ← pairVec_toPair, toPair_smoothField, toPair_smoothField])
  set q : ℝ → M → imaginaryValues := fun s x =>
    rootDensity e (H.frame s) x • smoothField (H.frame s) du s x -
      ((H.frameVelocity s x).trace / 2) • pathPairFields e H.frame u s x
  have hd : ∀ s x, HasDerivAt (fun r => pathPairFields e H.frame u r x) (q s x) s := fun s x => by
    have h := (hasDerivAt_rootDensity H s x).fun_smul (hasDerivAt_smoothField e u s x)
    have heq : ∀ r, pathPairFields e H.frame u r x =
        rootDensity e (H.frame r) x • smoothField e u r x := fun r => pathPairFields_apply u r x
    simp only [← heq] at h
    refine h.congr_deriv ?_
    simp only [q, heq, hval, du, neg_mul, neg_smul, smul_smul]
    abel
  have hf : IsSmoothFamily fun s x => ⟪pathPairFields e H.frame u s x, φ x⟫ :=
    (contDiff_inner (𝕜 := ℝ)).comp_contMDiff
      ((isSmoothFamily_movingField H u).prodMk_space (φ.contMDiff.comp contMDiff_snd))
  have h := hasDerivAt_integral_family (e := e)
    (fun s => (contMDiff_slice hf s).continuous) (contMDiff_timeDeriv hf).continuous
    (fun s x => ((contDiff_time hf x).differentiable (by simp) s).hasDerivAt) t
  simp only [((hd _ _).inner ℝ (hasDerivAt_const _ (φ _))).deriv, inner_zero_right, zero_add,
    ← FrameFields.inner_def] at h
  refine h.congr_deriv ?_
  simp only [FrameFields.inner_def, FrameFields.coe_sub, Pi.sub_apply, frameFields_apply,
    mulField_apply, smul_apply, ContinuousLinearMap.id_apply, q]

variable {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))

omit [T2Space M] in
include hA in
/-- The operator at a time on a smooth path, through fields. -/
theorem operatorAt_smoothField (u : smoothPaths M) (t : ℝ) :
    H.operatorAt t (A t) ((u : PairPath M) t) =
      toPair (operatorEnd H t (hA t) (smoothField (H.frame t) u t)) := by
  rw [toPair_operatorEnd, toPair_smoothField]

omit [T2Space M] in
/-- The operator at a time through the isometry. -/
theorem frameFields_operatorEnd (t : ℝ) (v : PairFields (H.frame t)) :
    frameFields e (H.frame t) (operatorEnd H t (hA t) v) =
      frameHessian e (H.frame t) (frameFields e (H.frame t) v) -
        homotopyTerm H t (hA t) (frameFields e (H.frame t) v) +
      mulField
        (fun x => ((H.frameVelocity t x).trace / 2) • ContinuousLinearMap.id ℝ imaginaryValues)
        ((contMDiff_half_trace H t).smul contMDiff_const) (frameFields e (H.frame t) v) :=
  FrameFields.ext' (funext fun x => by
    rw [FrameFields.coe_add, Pi.add_apply, frameHessian_sub_homotopyTerm H t (hA t)]
    simp only [mulField_apply, smul_apply, ContinuousLinearMap.id_apply, frameFields_apply,
      sub_add_cancel])

/-- **The linearised operator is a moving equation.** -/
theorem isMovingOperator_linearizedOperator :
    IsMovingOperator e H.frame (fun t => homotopyTerm H t (hA t)) (H.linearizedOperator A) :=
  fun u t => by
  set du : smoothPaths M := ⟨timeDeriv (u : PairPath M), timeDeriv_mem_smoothPaths u.2⟩
  refine ⟨smoothField (H.frame t) du t - operatorEnd H t (hA t) (smoothField (H.frame t) u t),
    ?_, fun φ => (hasDerivAt_inner_pathPairFields H u t φ).congr_deriv (congrArg (⟪·, φ⟫) ?_)⟩
  · rw [Homotopy.linearizedOperator, map_sub, toPair_smoothField, operatorAt_smoothField H hA]
  · rw [show pathPairFields e H.frame u t =
      frameFields e (H.frame t) (smoothField (H.frame t) u t) from rfl, map_sub,
      frameFields_operatorEnd]
    abel

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The isometry of the fields commutes with the complex structure. -/
theorem frameFields_pairIEnd [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    (f : OrientedFrame o) (v : PairFields f) :
    frameFields e f (pairIEnd f v) = pairIEnd e (frameFields e f v) :=
  FrameFields.ext' (funext fun x => by simp)

/-- The term beside the moving Hessian of the complex linear operator. -/
def complexTerm (t : ℝ) : End ℝ (PairFields e) :=
  (frameHessian e (H.frame t) - complexPart (pairIEnd e) (frameHessian e (H.frame t))) +
    complexPart (pairIEnd e) (homotopyTerm H t (hA t)) + pairIEnd e

omit [T2Space M] in
include hA in
/-- The complex linear operator on a smooth path, through fields. -/
theorem complexOperator_apply (u : smoothPaths M) (t : ℝ) :
    pathOperator (fun t => H.operatorAt t (A t)) (fun _ => 1) u t =
      timeDeriv (u : PairPath M) t +
        toPair (pairIEnd (H.frame t) (smoothField (H.frame t) u t) -
          complexPart (pairIEnd (H.frame t)) (operatorEnd H t (hA t))
            (smoothField (H.frame t) u t)) := by
  rw [pathOperator, ← toPair_smoothField (e := H.frame t) u t]
  simp only [deformedOperator, complexPart_apply, map_sub, map_smul, toPair_pairIEnd,
    toPair_operatorEnd, toPair_smoothField]
  module

/-- **The complex linear operator is a moving equation.** -/
theorem isMovingOperator_complexOperator :
    IsMovingOperator e H.frame (complexTerm H hA)
      (pathOperator (fun t => H.operatorAt t (A t)) fun _ => 1) := fun u t => by
  set du : smoothPaths M := ⟨timeDeriv (u : PairPath M), timeDeriv_mem_smoothPaths u.2⟩
  set v := smoothField (H.frame t) u t
  set T := operatorEnd H t (hA t)
  refine ⟨smoothField (H.frame t) du t - complexPart (pairIEnd (H.frame t)) T v +
    pairIEnd (H.frame t) v,
    ?_, fun φ => (hasDerivAt_inner_pathPairFields H u t φ).congr_deriv (congrArg (⟪·, φ⟫) ?_)⟩
  · rw [complexOperator_apply H hA, map_add, map_sub, map_sub, toPair_smoothField]
    abel
  · have hp : pathPairFields e H.frame u t = frameFields e (H.frame t) v := rfl
    set m := mulField (e := e)
      (fun x => ((H.frameVelocity t x).trace / 2) • ContinuousLinearMap.id ℝ imaginaryValues)
      ((contMDiff_half_trace H t).smul contMDiff_const)
    have hm : ∀ w, m (pairIEnd e w) = pairIEnd e (m w) := fun w =>
      FrameFields.ext' (funext fun x => by simp [m])
    rw [hp, map_add, map_sub, complexPart_apply, map_smul, map_sub, frameFields_pairIEnd,
      frameFields_operatorEnd, frameFields_operatorEnd, frameFields_pairIEnd]
    simp only [complexTerm, LinearMap.add_apply, LinearMap.sub_apply, complexPart_apply, map_add,
      map_sub]
    simp only [m] at hm ⊢
    simp only [hm, pairIEnd_pairIEnd]
    module

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The complex linear part through the isometry. -/
theorem frameFields_complexPart [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    (f : OrientedFrame o) (T : End ℝ (PairFields f)) (v : PairFields e) :
    complexPart (pairIEnd e) ((frameFields e f).toLinearEquiv.conj T) v =
      frameFields e f (complexPart (pairIEnd f) T ((frameFields e f).symm v)) := by
  have hJ : (frameFields e f).symm (pairIEnd e v) = pairIEnd f ((frameFields e f).symm v) :=
    (frameFields e f).injective (by
      rw [frameFields_pairIEnd, LinearIsometryEquiv.apply_symm_apply,
        LinearIsometryEquiv.apply_symm_apply])
  simp only [complexPart_apply, LinearEquiv.conj_apply_apply,
    LinearIsometryEquiv.coe_toLinearEquiv, ← LinearIsometryEquiv.toLinearEquiv_symm, hJ, map_smul,
    map_sub, frameFields_pairIEnd]

omit [T2Space M] in
/-- **The moving Hessian is complex linear up to a multiplication**, smooth in the parameter of
the frames and the point. -/
theorem exists_mulField_eq_frameHessian_sub_complexPart {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] (F : Q → OrientedFrame o)
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, Q).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun q : Q × M => e.transition (F q.1) q.2 a b) :
    ∃ (D : Q → M → imaginaryValues →L[ℝ] imaginaryValues)
      (hD : ContMDiff (𝓘(ℝ, Q).prod (𝓡 3)) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
        fun q : Q × M => D q.1 q.2),
      (∀ t, mulField (D t) (hD.comp (contMDiff_const.prodMk contMDiff_id)) =
        frameHessian e (F t) - complexPart (pairIEnd e) (frameHessian e (F t))) ∧
      ∀ s t, F s = F t → D s = D t := by
  choose Y _ hE using fun t =>
    exists_extendedHessianEnd_eq_systemApply (e := F t) (isConnection_trivial (M := M))
  choose Y' _ hC using fun t =>
    exists_complexPart_eq_systemApply (e := F t) (isConnection_trivial (M := M))
  set D : Q → M → imaginaryValues →L[ℝ] imaginaryValues := fun t x => Y t x - Y' t x with hDdef
  have hG : ∀ t (v : PairFields e) x,
      (frameHessian e (F t) - complexPart (pairIEnd e) (frameHessian e (F t))) v x =
        D t x (v x) := fun t v x => by
    rw [LinearMap.sub_apply, frameHessian_apply, frameHessian, frameFields_complexPart, ← map_sub,
      frameFields_apply, FrameFields.coe_sub, Pi.sub_apply, hE, hC]
    simp only [systemApply, add_sub_add_left_eq_sub, ← sub_apply, hDdef]
    rw [frameFields_symm_apply, map_smul, smul_smul,
      mul_inv_cancel₀ (rootDensity_pos e (F t) x).ne', one_smul]
  let c : imaginaryValues → PairFields e := fun p =>
    FrameFields.mk e.isFrame (fun _ => p) contMDiff_const
  have hc : ∀ t p x, D t x p =
      (frameHessian e (F t) - complexPart (pairIEnd e) (frameHessian e (F t))) (c p) x :=
    fun t p x => (hG t (c p) x).symm
  obtain ⟨Z, W, -, hW, hH⟩ := exists_frameHessian_eq F hF
  have hD : ContMDiff (𝓘(ℝ, Q).prod (𝓡 3)) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
      fun q : Q × M => D q.1 q.2 := Manifold.contMDiff_clm_of_apply fun p => by
    have h1 : ContMDiff (𝓘(ℝ, Q).prod (𝓡 3)) 𝓘(ℝ, imaginaryValues) ∞
        fun q : Q × M => W q.1 q.2 p := hW.clm_apply contMDiff_const
    have h2 : ContMDiff (𝓘(ℝ, Q).prod (𝓡 3)) 𝓘(ℝ, imaginaryValues) ∞
        fun q : Q × M => valueI (W q.1 q.2 (valueI p)) :=
      valueI.contMDiff.comp (hW.clm_apply contMDiff_const)
    have h : ContMDiff (𝓘(ℝ, Q).prod (𝓡 3)) 𝓘(ℝ, imaginaryValues) ∞
        fun q : Q × M => (1 / 2 : ℝ) • (W q.1 q.2 p + valueI (W q.1 q.2 (valueI p))) :=
      (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ imaginaryValues).contMDiff).comp (h1.add h2)
    refine h.congr fun q => ?_
    rw [hc]
    simp only [LinearMap.sub_apply, complexPart_apply, FrameFields.coe_sub, Pi.sub_apply,
      FrameFields.coe_smul, Pi.smul_apply, pairIEnd_apply, hH]
    simp only [c, FrameFields.coe_mk, show ∀ v, ⇑(pairIEnd e (FrameFields.mk e.isFrame
      (fun _ => v) contMDiff_const)) = fun _ => valueI v from fun v => rfl,
      Manifold.frameDeriv_fun_const, map_zero, Finset.sum_const_zero, zero_add]
    module
  refine ⟨D, hD, fun t => LinearMap.ext fun v => FrameFields.ext' (funext fun x => ?_),
    fun s t h => funext fun x => ContinuousLinearMap.ext fun p => by rw [hc, hc, h]⟩
  rw [hG, mulField_apply]

/-- **The complex linear term is a path of order zero** where the term is one, along frames which
rest outside a bounded interval. -/
theorem exists_isZeroOrderPath_complexLinearTerm [ConnectedSpace M] {F : ℝ → OrientedFrame o}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {a : ℝ}
    (hFl : ∀ t, t ≤ -a → F t = F (-a)) (hFr : ∀ t, a ≤ t → F t = F a)
    {K : ℝ → End ℝ (PairFields e)}
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : IsZeroOrderPath isConnection_trivial K B) :
    ∃ B', IsZeroOrderPath isConnection_trivial
      (fun t => (frameHessian e (F t) - complexPart (pairIEnd e) (frameHessian e (F t))) +
        complexPart (pairIEnd e) (K t) + pairIEnd e) B' := by
  obtain ⟨D, hD, hDG, hDend⟩ := exists_mulField_eq_frameHessian_sub_complexPart (e := e) F hF
  obtain ⟨_, hM⟩ := exists_isZeroOrderPath_mulField (e := e) isConnection_trivial hD (R := a)
    (fun t ht => hDend _ _ (hFl t ht)) fun t ht => hDend _ _ (hFr t ht)
  have hJ := isJetBounded_pairIEnd (e := e)
  obtain ⟨_, hJK⟩ := hB.exists_comp_left hJ
  obtain ⟨_, hJKJ⟩ := hJK.exists_comp_right hJ
  obtain ⟨_, hneg⟩ := hJKJ.exists_smul (s := fun _ => (-1 : ℝ)) (isBddSmooth_const _)
  obtain ⟨_, hsum⟩ := hB.exists_add hneg
  obtain ⟨_, hhalf⟩ := hsum.exists_smul (s := fun _ => (1 / 2 : ℝ)) (isBddSmooth_const _)
  obtain ⟨_, hI⟩ := hJ.exists_isZeroOrderPath (isConnection_trivial (M := M))
  obtain ⟨_, h1⟩ := hM.exists_add hhalf
  obtain ⟨B', h2⟩ := h1.exists_add hI
  refine ⟨B', ?_⟩
  convert h2 using 1
  refine funext fun t => LinearMap.ext fun v => ?_
  simp only [← hDG, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply,
    complexPart_apply]
  module

/-- **The term of the complex linear operator is a path of order zero** where that of the
linearised operator is one. -/
theorem exists_isZeroOrderPath_complexTerm [ConnectedSpace M]
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : IsZeroOrderPath isConnection_trivial (fun t => homotopyTerm H t (hA t)) B) :
    ∃ B', IsZeroOrderPath isConnection_trivial (complexTerm H hA) B' :=
  exists_isZeroOrderPath_complexLinearTerm H.smooth_frame (a := 1)
    (fun t ht => by rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]) hB

omit [T2Space M] in
include hA in
/-- The linearised operator is linear on smooth paths. -/
theorem isLinearMap_homotopyOperator {U : Submodule ℝ (PairPath M)} (hU : U ≤ smoothPaths M) :
    IsLinearMap ℝ fun u : U => H.linearizedOperator A (u : PairPath M) := by
  have h : ∀ (u : U) t, H.linearizedOperator A (u : PairPath M) t = timeDeriv (u : PairPath M) t -
      toPair (operatorEnd H t (hA t) (smoothField (H.frame t) ⟨u, hU u.2⟩ t)) := fun u t => by
    rw [← operatorAt_smoothField H hA, Homotopy.linearizedOperator]
  constructor
  · intro u v
    funext t
    rw [h, Pi.add_apply, h u, h v, show (⟨((u + v : U) : PairPath M), hU (u + v).2⟩ :
      smoothPaths M) = ⟨u, hU u.2⟩ + ⟨v, hU v.2⟩ from rfl, map_add, Pi.add_apply, map_add, map_add,
      Submodule.coe_add, timeDeriv_add (hU u.2).1 (hU v.2).1, Pi.add_apply]
    abel
  · intro c u
    funext t
    rw [h, Pi.smul_apply, h u, show (⟨((c • u : U) : PairPath M), hU (c • u).2⟩ :
      smoothPaths M) = c • ⟨u, hU u.2⟩ from rfl, map_smul, Pi.smul_apply, map_smul, map_smul,
      Submodule.coe_smul, timeDeriv_smul, Pi.smul_apply, smul_sub]

omit [T2Space M] in
include hA in
/-- The complex linear operator is linear on smooth paths. -/
theorem isLinearMap_complexOperator {U : Submodule ℝ (PairPath M)} (hU : U ≤ smoothPaths M) :
    IsLinearMap ℝ fun u : U =>
      pathOperator (fun t => H.operatorAt t (A t)) (fun _ => 1) (u : PairPath M) := by
  constructor
  · intro u v
    funext t
    rw [Pi.add_apply, complexOperator_apply H hA ⟨u, hU u.2⟩,
      complexOperator_apply H hA ⟨v, hU v.2⟩, complexOperator_apply H hA ⟨_, hU (u + v).2⟩,
      show (⟨((u + v : U) : PairPath M), hU (u + v).2⟩ : smoothPaths M) =
        ⟨u, hU u.2⟩ + ⟨v, hU v.2⟩ from rfl]
    simp only [map_add, Pi.add_apply, map_sub, Submodule.coe_add,
      timeDeriv_add (hU u.2).1 (hU v.2).1]
    abel
  · intro c u
    funext t
    rw [Pi.smul_apply, complexOperator_apply H hA ⟨u, hU u.2⟩,
      complexOperator_apply H hA ⟨_, hU (c • u).2⟩,
      show (⟨((c • u : U) : PairPath M), hU (c • u).2⟩ : smoothPaths M) = c • ⟨u, hU u.2⟩ from rfl]
    simp only [map_smul, Pi.smul_apply, map_sub, Submodule.coe_smul, timeDeriv_smul, smul_add,
      smul_sub]

omit [T2Space M] in
include hA in
/-- The complex linear operator commutes with the complex structure. -/
theorem complexOperator_pairI {u : PairPath M} (hu : u ∈ smoothPaths M) :
    pathOperator (fun t => H.operatorAt t (A t)) (fun _ => 1) (fun t => pairI (u t)) =
      fun t => pairI (pathOperator (fun t => H.operatorAt t (A t)) (fun _ => 1) u t) :=
  funext fun t => by
    set w : smoothPaths M := ⟨fun t => pairI (u t), pairI_mem_smoothPaths hu⟩
    have hv : smoothField (H.frame t) w t =
        pairIEnd (H.frame t) (smoothField (H.frame t) ⟨u, hu⟩ t) :=
      toPair_injective (by rw [toPair_pairIEnd, toPair_smoothField, toPair_smoothField])
    rw [complexOperator_apply H hA w, complexOperator_apply H hA ⟨u, hu⟩, hv, timeDeriv_pairI,
      pairI_add, ← toPair_pairIEnd, map_sub (pairIEnd (H.frame t)),
      complexPart_comm (T := operatorEnd H t (hA t)) (pairIEnd_pairIEnd (e := H.frame t))]

omit [T2Space M] in
/-- The complex linear part is no larger. -/
theorem norm_complexPart_le {T : End ℝ (PairFields e)} {R : ℝ} (h : ∀ u, ‖T u‖ ≤ R * ‖u‖)
    (u : PairFields e) : ‖complexPart (pairIEnd e) T u‖ ≤ R * ‖u‖ := by
  rw [complexPart_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  have h2 := h (pairIEnd e u)
  rw [norm_pairIEnd] at h2
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (h u) ((norm_pairIEnd _).le.trans h2))) (by norm_num)).trans_eq ?_
  ring

end FarTopology.InstantonClosed.Cylinder

end
