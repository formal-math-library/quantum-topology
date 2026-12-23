/-
The term of interpolating data along a solution is a path of order zero with limits at both ends.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FrameConjPath
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FrameEnds
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.GradientPath
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.HomotopyTermParts
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.CoefficientSmooth
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.FlowLinePaths
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionComposite

/-!
# The path of the term of interpolating data

Along a solution of the equation of interpolating data the term beside the moving Hessian is a
path of order zero on the fields of the first frame.  Up to the time `0` it is the difference of the
trivial extended Hessian and the Hessian of the first data at the solution, from the time `1` on
that of the second data moved to the first frame, so it tends exponentially to those of the ends.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.endTerm P π hc`: the term of an end.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_homotopyPath`: the path, its limits and rates.
* `FarTopology.InstantonClosed.Cylinder.movedTerm_trivial`: the limit in the second frame.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

omit [MeasurableSpace M] [BorelSpace M] in
/-- A form moved by a matrix as a multiplication of its field. -/
theorem mulField_componentMap_formField {b : Form M} (hb : IsConnection b)
    {T : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
      fun x => componentMap 0 (T x)) (hTb : IsConnection (matForm T b)) :
    mulField _ hZ (formField e b hb) = formField e (matForm T b) hTb :=
  toPair_injective <| by
    rw [toPair_formField]
    exact Prod.ext (funext fun x => zero_smul ℝ _)
      (show matForm T (toPair (formField e b hb)).2 = _ by rw [toPair_formField])

variable [CompactSpace M]

/-- The form of the second frame moved from the field of the first. -/
theorem frameFields_symm_mulField_formField {b : Form M} (hb : IsConnection b)
    (hTb : IsConnection (matForm (e.transition e') b)) :
    (frameFields e e').symm (mulField _ (contMDiff_secondInner (e := e) (e' := e'))
      (formField e b hb)) = formField e' (matForm (e.transition e') b) hTb := by
  refine toPair_injective ?_
  rw [toPair_frameFields_symm, toPair_mulField_componentMap, toPair_formField, toPair_formField]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp
  · exact inv_smul_smul₀ (rootDensity_pos _ _ _).ne' _

/-- The derivative of the gradient of the zero perturbation vanishes. -/
theorem gradientDerivEnd_zero_element (P : PerturbationFamily e) {A : Form M}
    (hA : IsConnection A) (u : PairFields e) : gradientDerivEnd P 0 hA u = 0 := by
  have h := gradientDerivEnd_add_element P 0 0 hA u
  rw [add_zero] at h
  exact left_eq_add.1 h

variable [T2Space M]

omit [T2Space M] in
/-- The moved term of the trivial connection is the moved operator. -/
theorem movedTerm_trivial (X : Completion (PairFields e') →L[ℝ] Completion (PairFields e')) :
    movedTerm e e' isConnection_trivial X = completionConj e e' X := by
  have h : connectionTerm e' (isConnection_trivial (M := M)) = 0 := by
    refine ContinuousLinearMap.ext fun x => ?_
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) continuous_const
    | ih u =>
      simp [connectionTerm, IsJetBounded.extension_coe]
  rw [movedTerm, h, add_zero]
  rfl

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

omit [CompactSpace M] [T2Space M] in
/-- The moving components form a smooth path. -/
theorem isSmoothPath_movingComponents {A : ℝ → Form M} (hs : IsSmoothPath A) :
    IsSmoothPath fun t => matForm ((H.frame t).transition e) (A t) := fun a =>
  contMDiff_finsetSum fun b _ => (contMDiff_transition_from_frame H a b).smul (hs b)

omit [T2Space M] in
/-- The term at a time at which the components do not move, in the frame of that time. -/
theorem homotopyTerm_of_frame_eq {t : ℝ} {f : OrientedFrame o} (hf : H.frame t = f)
    (hV : H.frameVelocity t = fun _ => 0) {A : Form M} (hA : IsConnection A)
    {R : End ℝ (PairFields f)}
    (hR : ∀ u : PairFields f, H.operatorAt t A (toPair u) = toPair (R u)) (u : PairFields f) :
    homotopyTerm H t hA (frameFields e f u) =
      frameFields e f (extendedHessianEnd isConnection_trivial u - R u) := by
  subst hf
  have hop : operatorEnd H t hA u = R u :=
    toPair_injective (by rw [toPair_operatorEnd, hR])
  simp only [homotopyTerm, LinearMap.sub_apply, LinearEquiv.conj_apply_apply,
    LinearIsometryEquiv.coe_toLinearEquiv, ← LinearIsometryEquiv.toLinearEquiv_symm,
    LinearIsometryEquiv.symm_apply_apply, hop]
  have hz : mulField (fun x => ((H.frameVelocity t x).trace / 2) •
      ContinuousLinearMap.id ℝ imaginaryValues) ((contMDiff_half_trace H t).smul contMDiff_const)
      (frameFields e (H.frame t) u) = 0 := FrameFields.ext' <| funext fun x => by simp [hV]
  rw [hz, zero_sub, ← map_neg, neg_sub]

variable [ConnectedSpace M] {α β : Form M} {A : ℝ → Form M}

variable (P π) in
/-- The term of an end: the trivial extended Hessian less the Hessian of a connection. -/
def endTerm {c : Form M} (hc : IsConnection c) :
    Completion (PairFields e) →L[ℝ] Completion (PairFields e) :=
  -(isJetBounded_hessianEnd_sub isConnection_trivial P π hc).extension -
    (isJetBounded_gradientDerivEnd P π isConnection_trivial).extension

omit [ConnectedSpace M] in
/-- The term of an end on fields. -/
@[simp]
theorem endTerm_coe {c : Form M} (hc : IsConnection c) (u : PairFields e) :
    endTerm P π hc (u : Completion (PairFields e)) =
      ((extendedHessianEnd isConnection_trivial u - hessianEnd P π hc u : PairFields e) :
        Completion (PairFields e)) := by
  simp only [endTerm, sub_apply, neg_apply, IsJetBounded.extension_coe, ← Completion.coe_neg,
    ← Completion.coe_sub]
  refine congrArg _ ?_
  simp only [LinearMap.sub_apply, hessianEnd, LinearMap.add_apply]
  abel

omit [ConnectedSpace M] in
variable (P π) in
/-- The terms of two ends are near where the connections are. -/
theorem exists_norm_endTerm_sub_le : ∃ L : ℝ, 0 ≤ L ∧ ∀ {c c' : Form M} (hc : IsConnection c)
    (hc' : IsConnection c') (r : ℝ), 0 < r → (∀ a x, ‖c' a x - c a x‖ ≤ r) →
      ‖endTerm P π hc' - endTerm P π hc‖ ≤ L * r := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_extension_sub_le P π (isConnection_trivial (M := M))
  refine ⟨L, hL0, fun {c c'} hc hc' r hr hd => ?_⟩
  rw [endTerm, endTerm, sub_sub_sub_cancel_right, neg_sub_neg, norm_sub_rev]
  exact hL hc hc' r hr hd

/-- The term of interpolating data along a path with ends is a path of order zero. -/
theorem exists_isZeroOrderPath_homotopyTerm (hA : ∀ t, IsConnection (A t)) (hs : IsSmoothPath A)
    (hm : IsExpSmall e (Iic 0) fun t => (0, A t - α))
    (hp : IsExpSmall e (Ici 0) fun t => (0, A t - β)) (hα : IsConnection α)
    (hβ : IsConnection β) : ∃ B, IsZeroOrderPath (e := e) isConnection_trivial
      (fun t => homotopyTerm H t (hA t)) B := by
  have hA₁ : ∀ t, IsConnection (matForm ((H.frame t).transition e) (A t)) := fun t =>
    isConnection_matForm (H.frame t) e (hA t)
  have hA₂ : ∀ t, IsConnection (matForm (e.transition e')
      (matForm ((H.frame t).transition e) (A t))) := fun t =>
    isConnection_matForm e e' (hA₁ t)
  have hVl : ∀ t, t ≤ -1 → H.frameVelocity t = fun _ => 0 := fun t ht =>
    frameVelocity_eq_zero_of_notMem_Ioo H fun h => by linarith [h.1]
  have hVr : ∀ t, 1 ≤ t → H.frameVelocity t = fun _ => 0 := fun t ht =>
    frameVelocity_eq_zero_of_notMem_Ioo H fun h => by linarith [h.2]
  have hFl : ∀ t, t ≤ -1 → H.frame t = e := fun t ht => H.frame_left t (by linarith)
  obtain ⟨_, hV⟩ := exists_isZeroOrderPath_mulField (e := e) isConnection_trivial
    (isSmoothFamily_velocityMultiplier H) (R := 1)
    (fun t ht => by funext x; simp [hVl t ht, hVl _ le_rfl])
    fun t ht => by funext x; simp [hVr t ht, hVr _ le_rfl]
  obtain ⟨_, hO⟩ := exists_isZeroOrderPath_mulField (e := e) isConnection_trivial
    (isSmoothFamily_outerMultiplier H) (R := 1)
    (fun t ht => by rw [hFl t ht, hFl _ le_rfl])
    fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]
  obtain ⟨_, hI⟩ := exists_isZeroOrderPath_mulField (e := e) isConnection_trivial
    (isSmoothFamily_innerMultiplier H) (R := 1)
    (fun t ht => by rw [hFl t ht, hFl _ le_rfl])
    fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]
  have hpath : IsBddPairPath e fun t => (0, A t - 0) :=
    isBddPairPath_sub_of_ends hA hs hm hp hα hβ isConnection_trivial
  have hf : IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial)
      fun t => formField e (A t) (hA t) :=
    (congrArg (IsBddFieldPath _) (funext fun t => toPair_injective (by
      rw [hpath.toPair_fieldPath, toPair_formField, sub_zero]))).mp
      (hpath.isBddFieldPath_fieldPath isConnection_trivial)
  have hZ : IsSmoothFamily fun t x => componentMap 0 ((H.frame t).transition e x) :=
    isSmoothFamily_componentMap (s := fun _ _ => 0) contMDiff_const
      fun a b => contMDiff_transition_from_frame H a b
  obtain ⟨_, hT⟩ := exists_isZeroOrderPath_mulField (e := e) isConnection_trivial hZ (R := 1)
    (fun t ht => by rw [hFl t ht, hFl _ le_rfl])
    fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]
  have hf₁ : IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial)
      fun t => formField e _ (hA₁ t) :=
    (congrArg (IsBddFieldPath _) (funext fun t => mulField_componentMap_formField _ _ _)).mp
      (hT.isBddFieldPath isConnection_trivial hf)
  obtain ⟨_, hS⟩ := (isJetBounded_mulField (e := e) _
    (contMDiff_secondInner (e := e) (e' := e'))).exists_isZeroOrderPath isConnection_trivial
  have hf₂ : IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e') isConnection_trivial)
      fun t => formField e' _ (hA₂ t) :=
    (congrArg (IsBddFieldPath _) (funext fun t => frameFields_symm_mulField_formField _ _)).mp
      (isBddFieldPath_frameFields_symm (hS.isBddFieldPath isConnection_trivial hf₁))
  have hs₁ := isSmoothPath_movingComponents H hs
  have hs₂ : IsSmoothPath fun t => matForm (e.transition e')
      (matForm ((H.frame t).transition e) (A t)) := fun a =>
    contMDiff_finsetSum fun b _ =>
      ((contMDiff_transition e e' a b).comp contMDiff_snd).smul (hs₁ b)
  obtain ⟨_, hG⟩ := exists_isZeroOrderPath_gradientDerivEnd P hA₁
    (fun j => isBddSmooth_const π j) hs₁ hf₁
  obtain ⟨_, hG'⟩ := exists_isZeroOrderPath_gradientDerivEnd P' hA₂
    (fun j => isBddSmooth_const π' j) hs₂ hf₂
  obtain ⟨_, hGc⟩ := exists_isZeroOrderPath_gradientDerivEnd P hA₁
    (isBddSmooth_coeffElement H) hs₁ hf₁
  obtain ⟨_, hG'⟩ := hG'.exists_frameConj (e := e)
  obtain ⟨_, hG'⟩ := hG'.exists_comp_left
    (isJetBounded_mulField (e := e) _ (contMDiff_secondOuter (e := e) (e' := e')))
  obtain ⟨_, hG'⟩ := hG'.exists_comp_right
    (isJetBounded_mulField (e := e) _ (contMDiff_secondInner (e := e) (e' := e')))
  obtain ⟨_, hG'⟩ := hG'.exists_smul (s := Real.smoothTransition)
    (isBddSmooth_of_eventually_const Real.smoothTransition.contDiff
      (fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith))
      fun t ht => Real.smoothTransition.one_of_one_le ht.le)
  obtain ⟨_, hG⟩ := hG.exists_smul (s := fun t => 1 - Real.smoothTransition t)
    (isBddSmooth_of_eventually_const (p := 1) (q := 0)
      (contDiff_const.sub Real.smoothTransition.contDiff)
      (fun t ht => by rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero])
      fun t ht => by rw [Real.smoothTransition.one_of_one_le ht.le, sub_self])
  obtain ⟨_, hsum⟩ := hG.exists_add hG'
  obtain ⟨_, hsum⟩ := hsum.exists_add hGc
  obtain ⟨_, hD⟩ := hO.exists_comp hsum
  obtain ⟨_, hD⟩ := hD.exists_comp hI
  obtain ⟨_, hbr, -⟩ := exists_pathTerms P 0 (isConnection_trivial (M := M)) hA hpath
  obtain ⟨_, hneg⟩ := hbr.exists_add hD
  obtain ⟨_, hneg⟩ := hneg.exists_smul (s := fun _ => (-1 : ℝ)) (isBddSmooth_const (-1))
  obtain ⟨B, hB⟩ := hV.exists_add hneg
  refine ⟨B, ?_⟩
  convert hB using 1
  funext t
  rw [homotopyTerm_eq H t (hA t) (hA₁ t) rfl (hA₂ t) rfl]
  refine LinearMap.ext fun u => ?_
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, hessianEnd,
    gradientDerivEnd_zero_element, add_zero]
  rw [(hessianEnd_apply_congr P 0 (isConnection_trivial.add (hA t)) (hA t)
    (zero_add (A t)).symm u).1, extendedHessianEnd_add isConnection_trivial (hA t)]
  module

omit [ConnectedSpace M] in
/-- Up to the time `0` the term is that of an end of the first data. -/
theorem eq_endTerm_of_nonpos {t : ℝ} (ht : t ≤ 0) {c : Form M} (hc : IsConnection c)
    {X : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hX : ∀ u : PairFields e, X (u : Completion (PairFields e)) =
      (homotopyTerm H t hc u : Completion (PairFields e))) : X = endTerm P π hc := by
  refine ContinuousLinearMap.ext fun x => ?_
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u =>
    have h := homotopyTerm_of_frame_eq H (H.frame_left t ht)
      (frameVelocity_eq_zero_of_notMem_Ioo H fun h => ht.not_gt h.1) hc
      (R := hessianEnd P π hc)
      (fun u => by rw [operatorAt_of_nonpos H ht, toPair_hessianEnd]) u
    rw [frameFields_self, frameFields_self] at h
    rw [hX, endTerm_coe, h]

omit [ConnectedSpace M] in
/-- From the time `1` on the term is that of an end of the second data, moved. -/
theorem eq_endTerm_of_one_le {t : ℝ} (ht : 1 ≤ t) {c : Form M} (hc : IsConnection c)
    {X : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hX : ∀ u : PairFields e, X (u : Completion (PairFields e)) =
      (homotopyTerm H t hc u : Completion (PairFields e))) :
    X = movedTerm e e' isConnection_trivial (endTerm P' π' hc) := by
  rw [movedTerm_trivial]
  refine ContinuousLinearMap.ext fun x => ?_
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u =>
    obtain ⟨w, rfl⟩ := (frameFields e e').surjective u
    rw [hX, completionConj_apply, ← completionCongr_coe, LinearIsometryEquiv.symm_apply_apply,
      endTerm_coe, completionCongr_coe,
      homotopyTerm_of_frame_eq H (H.frame_right t ht)
        (frameVelocity_eq_zero_of_notMem_Ioo H fun h => ht.not_gt h.2) hc
        (R := hessianEnd P' π' hc)
        (fun u => by rw [operatorAt_of_one_le H ht, toPair_hessianEnd]) w]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- Exponentially approached ends bound the components. -/
theorem exists_norm_sub_le_of_isExpSmall {S : Set ℝ} {c : Form M}
    (h : IsExpSmall e S fun t => (0, A t - c)) :
    ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧
      ∀ t ∈ S, ∀ a x, ‖A t a x - c a x‖ ≤ R * Real.exp (-δ * |t|) := by
  obtain ⟨δ, hδ, hb⟩ := h
  obtain ⟨R, hR⟩ := hb 0 []
  refine ⟨|R| + 1, δ, by positivity, hδ, fun t ht a x => ?_⟩
  refine le_trans (by simpa [OrientedFrame.iteratedDeriv] using (hR t ht x).2 a)
    (mul_le_mul_of_nonneg_right ((le_abs_self R).trans (by linarith)) (Real.exp_pos _).le)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- Rates up to the time `0` and from the time `1` bound a bounded path on both half lines and
give its limits. -/
theorem exists_exp_rates {E : Type*} [NormedAddCommGroup E] (f : ℝ →ᵇ E) {a b : E}
    {Dm Dp δ δ' : ℝ} (hDm : 0 ≤ Dm) (hDp : 0 ≤ Dp) (hδ : 0 < δ) (hδ' : 0 < δ')
    (hm : ∀ t, t ≤ 0 → ‖f t - a‖ ≤ Dm * Real.exp (-δ * |t|))
    (hp : ∀ t, 1 ≤ t → ‖f t - b‖ ≤ Dp * Real.exp (-δ' * |t|)) :
    ∃ C κ : ℝ, 0 < κ ∧ (∀ t, t ≤ 0 → ‖f t - a‖ ≤ C * Real.exp (κ * t)) ∧
      (∀ t, 0 ≤ t → ‖f t - b‖ ≤ C * Real.exp (-κ * t)) ∧
      Tendsto f atBot (𝓝 a) ∧ Tendsto f atTop (𝓝 b) := by
  set κ := min δ δ'
  have hκ : 0 < κ := lt_min hδ hδ'
  set C := Dm + Dp + (‖f‖ + ‖b‖) * Real.exp κ
  have h0 : 0 ≤ (‖f‖ + ‖b‖) * Real.exp κ := by positivity
  have hl : ∀ t, t ≤ 0 → ‖f t - a‖ ≤ C * Real.exp (κ * t) := fun t ht => by
    refine (hm t ht).trans (mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (by positivity))
    rw [abs_of_nonpos ht]
    nlinarith [min_le_left δ δ']
  have hr : ∀ t, 0 ≤ t → ‖f t - b‖ ≤ C * Real.exp (-κ * t) := fun t ht => by
    rcases le_total 1 t with h1 | h1
    · refine (hp t h1).trans (mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        (by positivity))
      rw [abs_of_nonneg ht]
      nlinarith [min_le_right δ δ']
    · refine ((norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm t) le_rfl)).trans ?_
      calc ‖f‖ + ‖b‖ = (‖f‖ + ‖b‖) * Real.exp κ * Real.exp (-κ) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ _ := mul_le_mul (by linarith) (Real.exp_le_exp.2 (by nlinarith))
            (Real.exp_pos _).le (by positivity)
  refine ⟨C, κ, hκ, hl, hr, tendsto_iff_norm_sub_tendsto_zero.2 ?_,
    tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  · refine squeeze_zero' (.of_forall fun t => norm_nonneg _)
      ((eventually_le_atBot 0).mono hl) ?_
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hκ)).const_mul C
  · refine squeeze_zero' (.of_forall fun t => norm_nonneg _)
      ((eventually_ge_atTop 0).mono hr) ?_
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hκ))).const_mul C

variable (α β)

/-- **The path of the term with its limits.**  Along a path with ends the extensions of the term
tend exponentially to the terms of the ends, the second moved to the first frame. -/
theorem exists_homotopyPath_of_ends (hA : ∀ t, IsConnection (A t)) (hs : IsSmoothPath A)
    (hm : IsExpSmall e (Iic 0) fun t => (0, A t - α))
    (hp : IsExpSmall e (Ici 0) fun t => (0, A t - β)) (hα : IsConnection α)
    (hβ : IsConnection β) :
    ∃ (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) (C κ : ℝ), 0 < κ ∧
      IsZeroOrderPath isConnection_trivial (fun t => homotopyTerm H t (hA t)) B ∧
      (∀ t, t ≤ 0 → ‖B t - endTerm P π hα‖ ≤ C * Real.exp (κ * t)) ∧
      (∀ t, 0 ≤ t → ‖B t - movedTerm e e' isConnection_trivial (endTerm P' π' hβ)‖ ≤
        C * Real.exp (-κ * t)) ∧
      Tendsto B atBot (𝓝 (endTerm P π hα)) ∧
      Tendsto B atTop (𝓝 (movedTerm e e' isConnection_trivial (endTerm P' π' hβ))) := by
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_homotopyTerm H hA hs hm hp hα hβ
  obtain ⟨L, hL0, hL⟩ := exists_norm_endTerm_sub_le P π
  obtain ⟨L', hL0', hL'⟩ := exists_norm_endTerm_sub_le P' π'
  obtain ⟨R, δ, hR, hδ, hRb⟩ := exists_norm_sub_le_of_isExpSmall hm
  obtain ⟨R', δ', hR', hδ', hRb'⟩ := exists_norm_sub_le_of_isExpSmall hp
  obtain ⟨C, κ, hκ, h⟩ := exists_exp_rates B (a := endTerm P π hα)
    (b := movedTerm e e' isConnection_trivial (endTerm P' π' hβ)) (mul_nonneg hL0 hR.le)
    (mul_nonneg hL0' hR'.le)
    hδ hδ'
    (fun t ht => by
      rw [eq_endTerm_of_nonpos H ht (hA t) (hB.apply_coe t)]
      exact (hL hα (hA t) _ (by positivity) (hRb t ht)).trans_eq (mul_assoc _ _ _).symm)
    fun t ht => by
      rw [eq_endTerm_of_one_le H ht (hA t) (hB.apply_coe t),
        movedTerm_trivial (endTerm P' π' (hA t)), movedTerm_trivial (endTerm P' π' hβ),
        ← map_sub (completionConj e e')]
      exact (norm_completionConj_le _).trans
        ((hL' hβ (hA t) _ (by positivity) (hRb' t (zero_le_one.trans ht))).trans_eq
          (mul_assoc _ _ _).symm)
  exact ⟨B, C, κ, hκ, hB, h⟩

/-- The path of the term along a solution with its limits. -/
theorem exists_homotopyPath (hflow : H.IsFlowLine α β A) (hα : IsConnection α)
    (hβ : IsConnection β) :
    ∃ (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) (C κ : ℝ), 0 < κ ∧
      IsZeroOrderPath isConnection_trivial (fun t => homotopyTerm H t (hflow.1 t)) B ∧
      (∀ t, t ≤ 0 → ‖B t - endTerm P π hα‖ ≤ C * Real.exp (κ * t)) ∧
      (∀ t, 0 ≤ t → ‖B t - movedTerm e e' isConnection_trivial (endTerm P' π' hβ)‖ ≤
        C * Real.exp (-κ * t)) ∧
      Tendsto B atBot (𝓝 (endTerm P π hα)) ∧
      Tendsto B atTop (𝓝 (movedTerm e e' isConnection_trivial (endTerm P' π' hβ))) :=
  exists_homotopyPath_of_ends H α β hflow.1 hflow.2.1 hflow.2.2.2.1 hflow.2.2.2.2 hα hβ

end FarTopology.InstantonClosed.Cylinder
