/-
Framings on the sections of the orientations as solution operators in a linear weight.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.MovingModel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PlacedModel

/-!
# Framings in a linear weight along resting frames

Let an operator be read along resting frames with ends that have gaps of weights between zero and
`2 d`.  A border read in the weight `exp (d t)` is a framing of the operator on the sections of the
orientations exactly when the bordered equation in the weight has a solution operator for all
bounded data, and then the operator solves the framed equation.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsReadOperator.exists_solutionOperator`: from a framing.
* `FarTopology.InstantonClosed.Cylinder.IsReadOperator.isFraming`: to a framing.
* `FarTopology.InstantonClosed.Cylinder.IsReadOperator.solve_reading`: the two solutions agree.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The linear exponent differs from the exponent of the rates `d`, `d` by at most `|d|`. -/
theorem abs_linear_sub_weightExponent_le (d t : ℝ) :
    |d * t - weightExponent d d t| ≤ |d| := by
  rw [abs_sub_comm]
  rcases le_total t 0 with h | h
  exacts [abs_weightExponent_sub_le_of_nonpos h, abs_weightExponent_sub_le_of_nonneg h]

section Abstract

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {i Ap Am : S →ₗ[ℝ] H} {d b : ℝ}

/-- If the gaps of both ends reach from zero to `2 d`, in each weight there they have end
operators, to which the term converges. -/
theorem exists_endOperators {B : ℝ →ᵇ (H →L[ℝ] H)} {Bp Bm : H →L[ℝ] H} {κ C : ℝ} (hκ : 0 < κ)
    (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * t))
    (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (κ * t))
    (hgp : IsEndGap i Ap (Bp - d • ContinuousLinearMap.id ℝ H) d)
    (hgm : IsEndGap i Am (Bm - d • ContinuousLinearMap.id ℝ H) d) (hb : b ∈ Ioo 0 (2 * d)) :
    ∃ (Bp Bm : H →L[ℝ] H) (Gp Gm : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)),
      IsEndOperator i Ap Bp Gp ∧ IsEndOperator i Am Bm Gm ∧
      (∀ η > 0, ∃ c, ∀ t, c ≤ t →
        ‖B t - deriv (weightExponent d b) t • ContinuousLinearMap.id ℝ H - Bp‖ ≤ η) ∧
      ∀ η > 0, ∃ c, ∀ t, t ≤ -c →
        ‖B t - deriv (weightExponent d b) t • ContinuousLinearMap.id ℝ H - Bm‖ ≤ η := by
  set I := ContinuousLinearMap.id ℝ H
  obtain ⟨Gp, hGp⟩ := hgp.exists_end (d - b) (abs_lt.2 ⟨by linarith [hb.2], by linarith [hb.1]⟩)
  obtain ⟨Gm, hGm⟩ := hgm.exists_end 0 (by rw [abs_zero]; exact hgm.pos)
  rw [show Bp - d • I + (d - b) • I = Bp - b • I by rw [sub_smul]; abel] at hGp
  rw [zero_smul, add_zero] at hGm
  have hexp : Tendsto (fun t => C * Real.exp (-κ * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hκ))).const_mul C
  have hexp' : Tendsto (fun t => C * Real.exp (κ * t)) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hκ)).const_mul C
  refine ⟨_, _, Gp, Gm, hGp, hGm, fun η hη => ?_, fun η hη => ?_⟩
  · obtain ⟨c, hc⟩ := eventually_atTop.1 ((hexp.eventually (ge_mem_nhds hη)).and
      (eventually_gt_atTop (1 : ℝ)))
    refine ⟨max c 0, fun t ht => ?_⟩
    obtain ⟨h1, h2⟩ := hc t ((le_max_left _ _).trans ht)
    rw [(weightExponent_eventuallyEq_atTop d b t h2).deriv_eq, deriv_const_mul_field, deriv_id'',
      mul_one, sub_sub_sub_cancel_right]
    exact (hKp t ((le_max_right _ _).trans ht)).trans h1
  · obtain ⟨c, hc⟩ := eventually_atBot.1 ((hexp'.eventually (ge_mem_nhds hη)).and
      (eventually_lt_atBot (-1 : ℝ)))
    refine ⟨max (-c) 0, fun t ht => ?_⟩
    obtain ⟨h1, h2⟩ := hc t (by linarith [le_max_left (-c) 0])
    rw [(weightExponent_eventuallyEq_atBot d b t h2).deriv_eq, deriv_const_mul_field, deriv_id'',
      mul_one, sub_sub_sub_cancel_right]
    exact (hKm t (by linarith [le_max_right (-c) 0])).trans h1

/-- The term of the weight `(d, b)` from that of the linear weight `d`. -/
theorem exists_weightTerm_of_linear (J : H →L[ℝ] H) {B B' : ℝ →ᵇ (H →L[ℝ] H)}
    (hB' : ∀ t x, J (B' t x) = (B t - d • ContinuousLinearMap.id ℝ H) (J x)) (b : ℝ) :
    ∃ B'' : ℝ →ᵇ (H →L[ℝ] H),
      (∀ t, B'' t = B' t - (deriv (weightExponent d b) t - d) • ContinuousLinearMap.id ℝ H) ∧
      ∀ t x, J (B'' t x) =
        (B t - deriv (weightExponent d b) t • ContinuousLinearMap.id ℝ H) (J x) := by
  obtain ⟨C, hC⟩ := (isBddSmooth_deriv_weightExponent d b 0).exists_bound
  refine ⟨B' + BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => (d - deriv (weightExponent d b) t) • ContinuousLinearMap.id ℝ H)
    ((continuous_const.sub ((contDiff_weightExponent d b).continuous_deriv (by simp))).smul
      continuous_const) (|d| + C) fun t => ?_, fun t => by simp [sub_smul]; abel, fun t x => ?_⟩
  · rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
      ((norm_sub_le _ _).trans (add_le_add le_rfl (hC t)))
  · simp only [BoundedContinuousFunction.coe_add, Pi.add_apply,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup, add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_add, map_sub, map_smul, hB', sub_smul]
    abel

end Abstract

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- A section of the orientations is bounded with the rate `d` early and some rate late. -/
theorem exists_mem_weightedPaths {u : PairPath M} (hu : u ∈ orientationSubmodule e) {d : ℝ}
    (hd : 0 < d) : ∃ ρ > 0, u ∈ weightedPaths e d ρ := by
  rw [← SetLike.mem_coe, coe_orientationSubmodule, mem_orientationSections_iff] at hu
  obtain ⟨ρ, hρ, h⟩ := hu
  exact ⟨ρ, hρ, h d hd⟩

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- Weights with smaller rates. -/
theorem weightedPaths_mono {a b a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :
    weightedPaths e a b ≤ weightedPaths e a' b' :=
  fun _ hu => isBddPairPath_exp_smul_of_le ha hb hu

variable [T2Space M] {F : ℝ → OrientedFrame o} {a : ℝ} {K : ℝ → End ℝ (PairFields e)}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {D : PairPath M → PairPath M} {d b : ℝ} {n : ℕ}

omit [T2Space M] in
/-- The rate of a slow path is positive. -/
theorem IsSlowPath.pos (hB : IsSlowPath e F a d B) : 0 < d := by
  obtain ⟨_, _, _, _, _, _, _, hg, -⟩ := hB
  exact hg.pos

omit [T2Space M] in
/-- A moving operator takes the zero path to itself. -/
theorem IsMovingOperator.apply_zero (hD : IsMovingOperator e F K D) : D 0 = 0 := funext fun t => by
  obtain ⟨z, hz, hzd⟩ := hD 0 t
  have h : frameFields e (F t) z = 0 := ext_inner_right ℝ fun φ => by
    simpa using (hzd φ).unique (by simpa using hasDerivAt_const t (0 : ℝ))
  rw [(frameFields e (F t)).injective (h.trans (map_zero _).symm), map_zero] at hz
  exact hz

variable [ConnectedSpace M] (hD : IsMovingOperator e F K D) (h : IsRestingPath e F a)
  (hK : IsZeroOrderPath isConnection_trivial K B) (hB : IsSlowPath e F a d B)
  (hb : b ∈ Ioo 0 (2 * d))

include hD h hK hB hb

/-- **Decay.**  A weighted path whose value is a section of the orientations is one. -/
theorem mem_orientationSubmodule_of_weighted {u : PairPath M} (hu : u ∈ weightedPaths e d b)
    (hDu : D u ∈ orientationSubmodule e) : u ∈ orientationSubmodule e := by
  have hd := hB.pos
  obtain ⟨Bp, Bm, κ, C, hκ, hKp, hKm, hgp, hgm⟩ := hB
  obtain ⟨As, hAs, hAj⟩ := exists_movingOrders h.smooth h.left h.right
  obtain ⟨g, hg, -, hweak⟩ := hD.exists_value h.smooth h.left h.right hAs hAj hK
    (u := ⟨u, weightedPaths_le_smoothPaths hu⟩) hu
  have hgU : (g : PairPath M) ∈ orientationSubmodule e := hg ▸ hDu
  obtain ⟨r, hr, hgr⟩ : ∃ r > 0, ∀ η > 0, IsBddPairPath e fun t =>
      Real.exp (weightExponent η r t) • (g : PairPath M) t := by
    rw [← mem_orientationSections_iff, ← coe_orientationSubmodule]
    exact hgU
  obtain ⟨r', hr', hxr⟩ := exists_orientation_decay_path (Ap := movingHessian e F a)
    (Am := movingHessian e F (-a)) (d := d) (b := b) hκ B.continuous
    (fun t ht => by rw [movingHessian, movingHessian, h.right t ht])
    (fun t ht => by rw [movingHessian, movingHessian, h.left t ht]) hweak hKp hKm hgp hgm
    ⟨le_rfl, neg_lt_self hd⟩ ⟨hd, by linarith⟩
    (abs_lt.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩)
    (coe_pathPairFields_mem_weightedBounded h.smooth h.left h.right hu) hr
    fun η hη => coe_pathPairFields_mem_weightedBounded h.smooth h.left h.right (hgr η hη)
  obtain ⟨v, -, hvu⟩ := hD.exists_orientation_eq h.smooth h.left h.right hAs hAj
    (fun s => exists_eigenScale_movingHessian F s) hK ⟨g, hgU⟩ hr' hxr hweak
  have he := injective_pathPairFields (e := e) (F := F)
    (funext fun t => Completion.coe_injective _ (hvu t))
  exact (show (v : PairPath M) = u from congrArg Subtype.val he) ▸ v.2

/-- **Gain.**  A section of the orientations with a weighted value has the weight. -/
theorem mem_weightedPaths_of_orientation {u : PairPath M} (hu : u ∈ orientationSubmodule e)
    (hDu : D u ∈ weightedPaths e d b) : u ∈ weightedPaths e d b := by
  have hd := hB.pos
  obtain ⟨Bp, Bm, κ, C, hκ, hKp, hKm, hgp, hgm⟩ := hB
  obtain ⟨As, hAs, hAj⟩ := exists_movingOrders h.smooth h.left h.right
  obtain ⟨ρ, hρ, hρu⟩ := exists_mem_weightedPaths hu hd
  have hus : u ∈ weightedPaths e d (min ρ d) :=
    weightedPaths_mono le_rfl (min_le_left _ _) hρu
  obtain ⟨g, hg, -, hweak⟩ := hD.exists_value h.smooth h.left h.right hAs hAj hK
    (u := ⟨u, weightedPaths_le_smoothPaths hus⟩) hus
  have hgb : (g : PairPath M) ∈ weightedPaths e d b := hg ▸ hDu
  have hxs := coe_pathPairFields_mem_weightedBounded h.smooth h.left h.right
    (u := ⟨u, weightedPaths_le_smoothPaths hus⟩) hus
  obtain ⟨hxc, hxm, Cs, hCs⟩ := mem_weightedBounded_weightExponent_iff.1 hxs
  obtain ⟨hfc, -, Df, hDf⟩ := mem_weightedBounded_weightExponent_iff.1
    (coe_pathPairFields_mem_weightedBounded h.smooth h.left h.right hgb)
  obtain ⟨C', hC'⟩ := exists_norm_le_exp_path_atTop hκ B.continuous hfc hxc
    (abs_lt.2 ⟨by linarith [lt_min hρ hd], by linarith [min_le_right ρ d]⟩)
    (abs_lt.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩) hgp
    (fun t ht => by rw [movingHessian, movingHessian, h.right t ht]) hweak hKp hCs hDf
  obtain ⟨v, hv, -, hvu⟩ := hD.exists_weightedSolution h.smooth h.left h.right hAs hAj
    (fun s => exists_eigenScale_movingHessian F s) hK hgb
    (mem_weightedBounded_weightExponent_iff.2 ⟨hxc, hxm, C', hC'⟩) hweak
  have he := injective_pathPairFields (e := e) (F := F)
    (funext fun t => Completion.coe_injective _ (hvu t))
  exact (show (v : PairPath M) = u from congrArg Subtype.val he) ▸ hv

omit hD hK hB hb

variable {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {β : Border (PairPath M) (PairPath M)}
  {Ψ : (Fin β.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
  {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin β.n → ℝ)}
  (hr : IsBorderReading e F n d β Ψ Q)

include hr

/-- A border read in the linear weight, read in a weight with a smaller late rate. -/
theorem exists_weightBorder (hb : b ≤ d) :
    ∃ (Ψb : (Fin β.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e)))
      (Qb : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin β.n → ℝ))
      (ψ : Fin β.m → weightedPaths e d b), (∀ j, (ψ j : PairPath M) = β.ψ j) ∧
      (∀ p, Ψb p = weightedReading h d b n (∑ j, p j • ψ j)) ∧
      ∀ u : weightedPaths e d b, Qb (weightedReading h d b n u) = β.Q u := by
  choose t ℓ h1 h2 using hr.eval
  let ψ : Fin β.m → weightedPaths e d b := fun j =>
    ⟨β.ψ j, weightedPaths_mono le_rfl hb (hr.vec_weighted j)⟩
  refine ⟨((weightedReading h d b n).comp
      (Fintype.linearCombination ℝ ψ)).toContinuousLinearMap,
    ContinuousLinearMap.pi fun i => Real.exp (d * t i - weightExponent d b (t i)) •
      (ℓ i).comp (BoundedContinuousFunction.evalCLM ℝ (t i)), ψ, fun j => rfl,
    fun p => by simp [Fintype.linearCombination_apply], fun u => funext fun i => ?_⟩
  rw [h2 i (weightedSmooth u)]
  simp [weightedReading_apply, map_smul]
  rw [← mul_assoc, ← Real.exp_add, sub_add_cancel]

omit hr

/-- Between the weight of the rates `d`, `d` and the linear one. -/
theorem exists_linearEquiv (d : ℝ) :
    ∃ E : (ℝ →ᵇ Completion (PairFields e)) ≃L[ℝ] (ℝ →ᵇ Completion (PairFields e)),
      (∀ v t, E v t = Real.exp (weightExponent d d t - d * t) • v t ∧
        E.symm v t = Real.exp (-(weightExponent d d t - d * t)) • v t) ∧
      ∀ (u : weightedPaths e d d) t, E.symm (weightedReading h d d n u) t = Real.exp (d * t) •
        (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
          (pathPairFields e F (weightedSmooth u) t) := by
  obtain ⟨E, hE⟩ := exists_expMul (H := Completion (PairFields e))
    (φ := fun t => weightExponent d d t - d * t) (C := |d|)
    ((contDiff_weightExponent d d).continuous.sub (continuous_const.mul continuous_id))
    fun t => (abs_sub_comm _ _).trans_le (abs_linear_sub_weightExponent_le d t)
  refine ⟨E, hE, fun u t => ?_⟩
  rw [(hE _ t).2, weightedReading_apply, smul_smul, ← Real.exp_add, neg_sub, sub_add_cancel]

variable (hB' : ∀ t x, ((solvableOperator_extendedHessianEnd (e := e)
      isConnection_trivial).inclusion ^ n) (B' t x) =
    (B t - d • ContinuousLinearMap.id ℝ (Completion (PairFields e)))
      (((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n) x))

include hr hB'

/-- **The two weights.**  In the weight of the rates `d`, `d` the border has a solution operator
exactly when it has one in the linear weight. -/
theorem exists_weightModel :
    ∃ (B'' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Ψ'' : (Fin β.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e)))
      (Q'' : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin β.n → ℝ)),
      (∀ t x, ((solvableOperator_extendedHessianEnd (e := e)
          isConnection_trivial).inclusion ^ n) (B'' t x) =
        (B t - deriv (weightExponent d d) t • ContinuousLinearMap.id ℝ (Completion (PairFields e)))
          (((solvableOperator_extendedHessianEnd (e := e)
            isConnection_trivial).inclusion ^ n) x)) ∧
      (∀ p, ∀ w : weightedPaths e d d, (w : PairPath M) = ∑ j, p j • β.ψ j →
        Ψ'' p = weightedReading h d d n w) ∧
      (∀ u : weightedPaths e d d, Q'' (weightedReading h d d n u) = β.Q u) ∧
      ((∃ R, IsSolutionOperator toCompletion (movingOrderHessian e F n) B' Ψ Q
          β.M.mulVecLin.toContinuousLinearMap R) ↔
        ∃ R, IsSolutionOperator toCompletion (movingOrderHessian e F n) B'' Ψ'' Q''
          β.M.mulVecLin.toContinuousLinearMap R) := by
  let φ : ℝ → ℝ := fun t => weightExponent d d t - d * t
  have hd : ∀ t, HasDerivAt φ (deriv (weightExponent d d) t - d) t := fun t => by
    simpa using (((contDiff_weightExponent d d).differentiable (by simp) t).hasDerivAt).fun_sub
      ((hasDerivAt_id t).const_mul d)
  obtain ⟨B'', hB'', hB''r⟩ := exists_weightTerm_of_linear
    ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n) hB' d
  obtain ⟨E, hE, hEo⟩ := exists_linearEquiv (n := n) h d
  refine ⟨B'', E.toContinuousLinearMap.comp Ψ, Q.comp E.symm.toContinuousLinearMap, hB''r,
    fun p w hw => ?_, fun u => funext fun i => ?_,
    exists_isSolutionOperator_expSmul_iff hd hB'' hE⟩
  · refine E.eq_symm_apply.1 ?_
    exact BoundedContinuousFunction.ext fun t =>
      (hr.vec p (weightedSmooth w) hw t).trans (hEo _ t).symm
  · obtain ⟨t, ℓ, h1, h2⟩ := hr.eval i
    exact (h1 _).trans ((congrArg ℓ (hEo u t)).trans (h2 (weightedSmooth u)).symm)

include hD hK hB

omit hr hB

/-- **The equation in the linear weight.** -/
theorem isWeakPath_linearWeight {u g : smoothPaths M}
    (hu : (u : PairPath M) ∈ weightedPaths e d d) (hDu : D u = (g : PairPath M))
    {f v : ℝ → Completion (PairFields e)}
    (hf : ∀ t, f t = Real.exp (d * t) •
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e F g t))
    (hv : ∀ t, v t = Real.exp (d * t) •
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e F u t)) :
    IsWeakPath toCompletion (movingOrderHessian e F n) B' f v := by
  obtain ⟨As, hAs, hAj⟩ := exists_movingOrders h.smooth h.left h.right
  obtain ⟨g', hg', -, hweak⟩ := hD.exists_value h.smooth h.left h.right hAs hAj hK (u := u) hu
  obtain rfl : g' = g := Subtype.ext (hg'.symm.trans hDu)
  exact (isWeakPath_order_weight_iff (φ := fun t => d * t) (r := fun _ => d)
    (fun t => by simpa using (hasDerivAt_id t).const_mul d) hB'
    (fun t => by rw [hf, map_smul, inclusion_pow_embed_self])
    fun t => by rw [hv, map_smul, inclusion_pow_embed_self]).2 hweak

include hr hB

/-- **From a framing to a solution operator** in the linear weight. -/
theorem exists_solutionOperator_of_isFraming
    (hf : β.IsFraming D (orientationSubmodule e) (orientationSubmodule e) (evalForms M)) :
    ∃ R, IsSolutionOperator toCompletion (movingOrderHessian e F n) B' Ψ Q
      β.M.mulVecLin.toContinuousLinearMap R := by
  obtain ⟨Bp, Bm, κ, C, hκ, hKp, hKm, hgp, hgm⟩ := id hB
  have hdd : d ∈ Ioo 0 (2 * d) := ⟨hgp.pos, by linarith [hgp.pos]⟩
  obtain ⟨B'', Ψ'', Q'', hB''r, hΨ, hQ, hiff⟩ := exists_weightModel h hr hB'
  refine hiff.2 (exists_isSolutionOperator (continuous_movingOrderHessian e F h.smooth n) ?_)
  let ψ : Fin β.m → weightedPaths e d d := fun j => ⟨β.ψ j, hr.vec_weighted j⟩
  obtain ⟨Bp', Bm', Gp, Gm, hGp, hGm, hlp, hlm⟩ :=
    exists_endOperators hκ hKp hKm hgp hgm hdd
  refine hD.existsUnique_weightedReading h hK hB''r (ψ := ψ) hQ (N := β.M)
    (fun p => hΨ p _ (by simp [ψ])) (fun p => rfl) hGp hGm hlp hlm (fun f hfW y => ?_)
    fun u p heq => ?_
  · have hfU : (f : PairPath M) ∈ orientationSubmodule e := by
      rw [← SetLike.mem_coe, coe_orientationSubmodule, mem_orientationSections_iff]
      exact ⟨1, one_pos, fun η _ => hfW η 1⟩
    obtain ⟨⟨u, p⟩, ⟨hu, heq⟩, -⟩ := hf.2.2.2.2 _ hfU y
    have h1 : D u = (f : PairPath M) - ∑ j, p j • β.ψ j :=
      eq_sub_of_add_eq (congrArg Prod.fst heq)
    refine ⟨⟨u, mem_weightedPaths_of_orientation hD h hK hB hdd hu ?_⟩, p, heq⟩
    rw [h1]
    exact sub_mem (hfW d d)
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hr.vec_weighted j))
  · have h1 : D u = -∑ j, p j • β.ψ j := eq_neg_of_add_eq_zero_left (congrArg Prod.fst heq)
    have hu : (u : PairPath M) ∈ orientationSubmodule e :=
      mem_orientationSubmodule_of_weighted hD h hK hB hdd u.2 (by
        rw [h1]
        exact neg_mem (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hr.vec_mem j)))
    have hQ0 : β.Q 0 = 0 := by
      simpa using hf.2.2.1 0 (zero_mem _) 0 (zero_mem _)
    have := (hf.2.2.2.2 0 (zero_mem _) 0).unique (y₁ := ((u : PairPath M), p))
      (y₂ := (0, 0)) ⟨hu, heq⟩ ⟨zero_mem _, by simp [Border.extend, hD.apply_zero, hQ0]⟩
    exact ⟨Subtype.ext (congrArg Prod.fst this), congrArg Prod.snd this⟩

section Converse

variable {R : (ℝ →ᵇ Completion (PairFields e)) × (Fin β.n → ℝ) →L[ℝ]
    (ℝ →ᵇ Completion (PairFields e)) × (Fin β.m → ℝ)}
  (hR : IsSolutionOperator toCompletion (movingOrderHessian e F n) B' Ψ Q
    β.M.mulVecLin.toContinuousLinearMap R)

include hR

/-- A solution operator gives sections that solve sections of the weight. -/
theorem exists_section_of_isSolutionOperator {g : PairPath M}
    (hgU : g ∈ orientationSubmodule e) (hgW : g ∈ weightedPaths e d d) (y : Fin β.n → ℝ) :
    ∃ (u : PairPath M) (p : Fin β.m → ℝ), u ∈ orientationSubmodule e ∧
      D u = g - ∑ j, p j • β.ψ j ∧ β.Q u + β.M.mulVec p = y := by
  have hd := hB.pos
  obtain ⟨B'', Ψ'', Q'', hB''r, hΨ, hQ, hiff⟩ := exists_weightModel h hr hB'
  obtain ⟨R'', hR''⟩ := hiff.1 ⟨R, hR⟩
  set x := R'' (weightedReading h d d n ⟨g, hgW⟩, y)
  obtain ⟨hw, hy⟩ := hR''.apply (weightedReading h d d n ⟨g, hgW⟩, y)
  have hψ : ∑ j, x.2 j • β.ψ j ∈ weightedPaths e d d :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hr.vec_weighted j)
  obtain ⟨u, hDu, hux⟩ := hD.exists_weightedReading_eq h hK hB''r
    (⟨g, hgW⟩ - ⟨_, hψ⟩) (v := x.1) (by rw [map_sub, ← hΨ x.2 ⟨_, hψ⟩ rfl]; exact hw)
  refine ⟨u, x.2, mem_orientationSubmodule_of_weighted hD h hK hB ⟨hd, by linarith⟩ u.2 ?_,
    hDu, ?_⟩
  · rw [hDu]
    exact sub_mem hgU (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hr.vec_mem j))
  · rw [← hQ, hux]
    exact hy

/-- Only the trivial section solves the homogeneous bordered equation. -/
theorem eq_zero_of_isSolutionOperator {u : PairPath M} (hu : u ∈ orientationSubmodule e)
    (p : Fin β.m → ℝ) (heq : Border.extend D β.ψ β.Q β.M (u, p) = 0) : u = 0 ∧ p = 0 := by
  have hd := hB.pos
  have huW : u ∈ weightedPaths e d d :=
    mem_weightedPaths_of_orientation hD h hK hB ⟨hd, by linarith⟩ hu (by
      rw [eq_neg_of_add_eq_zero_left (congrArg Prod.fst heq)]
      exact neg_mem (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hr.vec_weighted j)))
  obtain ⟨B'', Ψ'', Q'', hB''r, hΨ, hQ, hiff⟩ := exists_weightModel h hr hB'
  obtain ⟨R'', hR''⟩ := hiff.1 ⟨R, hR⟩
  obtain ⟨hw, hy⟩ := hD.isWeakPath_extend h hK hB''r
    (ψ := fun j => (⟨β.ψ j, hr.vec_weighted j⟩ : weightedPaths e d d)) (Qf := β.Q) hQ
    (N := β.M) (fun p => hΨ p _ (by simp))
    (Mc := β.M.mulVecLin.toContinuousLinearMap) (fun p => rfl) ⟨u, huW⟩ 0 p 0 heq
  rw [map_zero] at hw
  have hx : (weightedReading h d d n ⟨u, huW⟩, p) = R'' (0, 0) := (hR'' (0, 0) _).1 ⟨hw, hy⟩
  rw [Prod.mk_zero_zero, map_zero, Prod.mk_eq_zero,
    LinearMap.map_eq_zero_iff _ (injective_weightedReading h n)] at hx
  exact ⟨congrArg Subtype.val hx.1, hx.2⟩

/-- **From a solution operator to a framing.** -/
theorem isFraming_of_isSolutionOperator :
    β.IsFraming D (orientationSubmodule e) (orientationSubmodule e) (evalForms M) := by
  obtain ⟨Bp, Bm, κ, C, hκ, hKp, hKm, hgp, hgm⟩ := id hB
  have hd : 0 < d := hgp.pos
  refine ⟨hr.vec_mem, hr.forms, fun u hu v hv => funext fun i => ?_,
    fun c u hu => funext fun i => ?_, fun f hf y => ?_⟩
  · exact (isLinearMap_evalForms _ (hr.forms i)).map_add ⟨u, hu⟩ ⟨v, hv⟩
  · exact (isLinearMap_evalForms _ (hr.forms i)).map_smul c ⟨u, hu⟩
  -- the late rate of the data
  obtain ⟨ρ, hρ, hfρ⟩ := exists_mem_weightedPaths hf hd
  have hr0 : min ρ d ∈ Ioo 0 (2 * d) := ⟨lt_min hρ hd, by linarith [min_le_right ρ d]⟩
  obtain ⟨Ψr, Qr, ψ, hψ, hΨr, hQr⟩ := exists_weightBorder h hr (min_le_right ρ d)
  have hfr : f ∈ weightedPaths e d (min ρ d) := weightedPaths_mono le_rfl (min_le_left _ _) hfρ
  have hψU : ∀ p : Fin β.m → ℝ, ∑ j, p j • β.ψ j ∈ orientationSubmodule e := fun p =>
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hr.vec_mem j)
  have hψW : ∀ p : Fin β.m → ℝ, ∑ j, p j • β.ψ j ∈ weightedPaths e d (min ρ d) := fun p =>
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hψ j ▸ (ψ j).2)
  have hfun : (fun j => (ψ j : PairPath M)) = β.ψ := funext hψ
  obtain ⟨B₃, -, hB₃r⟩ := exists_weightTerm_of_linear
    ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n) hB'
    (min ρ d)
  obtain ⟨Bp', Bm', Gp, Gm, hGp, hGm, hlp, hlm⟩ :=
    exists_endOperators hκ hKp hKm hgp hgm hr0
  obtain ⟨⟨v, p⟩, ⟨hv, hy⟩, hu⟩ := hD.existsUnique_weightedReading h hK hB₃r
    (ψ := ψ) hQr (N := β.M) hΨr (Mc := β.M.mulVecLin.toContinuousLinearMap) (fun p => rfl)
    hGp hGm hlp hlm
    (fun g hgW y => by
      have hgU : (g : PairPath M) ∈ orientationSubmodule e := by
        rw [← SetLike.mem_coe, coe_orientationSubmodule, mem_orientationSections_iff]
        exact ⟨1, one_pos, fun η _ => hgW η 1⟩
      obtain ⟨u, p, huU, hDu, hQu⟩ :=
        exists_section_of_isSolutionOperator hD h hK hB hr hB' hR hgU (hgW d d) y
      refine ⟨⟨u, mem_weightedPaths_of_orientation hD h hK hB hr0 huU ?_⟩, p, ?_⟩
      · rw [hDu]
        exact sub_mem g.2 (hψW p)
      · rw [hfun]
        show (D u + ∑ j, p j • β.ψ j, β.Q u + β.M.mulVec p) = ((g : PairPath M), y)
        rw [hDu, sub_add_cancel, hQu])
    (fun u p heq => by
      rw [hfun] at heq
      obtain ⟨h1, h2⟩ := eq_zero_of_isSolutionOperator hD h hK hB hr hB' hR
        (mem_orientationSubmodule_of_weighted hD h hK hB hr0 u.2 (by
          rw [eq_neg_of_add_eq_zero_left (congrArg Prod.fst heq)]
          exact neg_mem (hψU p))) p heq
      exact ⟨Subtype.ext h1, h2⟩)
    (weightedReading h d (min ρ d) n ⟨f, hfr⟩, y)
  simp only [hΨr, ← map_sub] at hv
  obtain ⟨u, hDu, huv⟩ := hD.exists_weightedReading_eq h hK hB₃r _ hv
  have hcoe : D u = f - ∑ j, p j • β.ψ j := by rw [hDu]; simp [hψ]
  refine ⟨((u : PairPath M), p), ⟨mem_orientationSubmodule_of_weighted hD h hK hB hr0 u.2
    (hcoe ▸ sub_mem hf (hψU p)), Prod.ext ?_ ?_⟩, ?_⟩
  · show D u + ∑ j, p j • β.ψ j = f
    rw [hcoe]
    exact sub_add_cancel _ _
  · show β.Q u + β.M.mulVec p = y
    rw [← hQr, huv]
    exact hy
  rintro ⟨u', p'⟩ ⟨hu', heq⟩
  have hu'W : u' ∈ weightedPaths e d (min ρ d) :=
    mem_weightedPaths_of_orientation hD h hK hB hr0 hu' (by
      rw [eq_sub_of_add_eq (congrArg Prod.fst heq)]
      exact sub_mem hfr (hψW p'))
  obtain ⟨hw', hy'⟩ := hD.isWeakPath_extend h hK hB₃r hQr hΨr (N := β.M)
    (Mc := β.M.mulVecLin.toContinuousLinearMap) (fun p => rfl) ⟨u', hu'W⟩
    ⟨f, hfr⟩ p' y (hfun ▸ heq)
  obtain ⟨h₁, rfl⟩ :=
    Prod.ext_iff.1 (hu (weightedReading h d (min ρ d) n ⟨u', hu'W⟩, p') ⟨hw', hy'⟩)
  rw [← huv] at h₁
  exact Prod.ext (congrArg Subtype.val (injective_weightedReading h n h₁)) rfl

/-- **The solutions agree.**  A section that solves weighted data of the border is read as the
solution in the linear weight. -/
theorem solve_eq_of_isSolutionOperator {u w : smoothPaths M}
    (hu : (u : PairPath M) ∈ orientationSubmodule e)
    (hw : (w : PairPath M) ∈ weightedPaths e d d) {p : Fin β.m → ℝ} {y : Fin β.n → ℝ}
    (heq : Border.extend D β.ψ β.Q β.M ((u : PairPath M), p) = ((w : PairPath M), y))
    {f : ℝ →ᵇ Completion (PairFields e)}
    (hf : ∀ t, f t = Real.exp (d * t) •
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e F w t)) :
    (∀ t, (R (f, y)).1 t = Real.exp (d * t) •
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e F u t)) ∧ (R (f, y)).2 = p := by
  have hd := hB.pos
  have hψ : ∑ j, p j • β.ψ j ∈ weightedPaths e d d :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hr.vec_weighted j)
  have hDu : D u = (w : PairPath M) - ∑ j, p j • β.ψ j :=
    eq_sub_of_add_eq (congrArg Prod.fst heq)
  have huW : (u : PairPath M) ∈ weightedPaths e d d :=
    mem_weightedPaths_of_orientation hD h hK hB ⟨hd, by linarith⟩ hu
      (hDu ▸ sub_mem hw hψ)
  obtain ⟨s, hs⟩ : ∃ s : smoothPaths M, (s : PairPath M) = ∑ j, p j • β.ψ j :=
    ⟨⟨_, weightedPaths_le_smoothPaths hψ⟩, rfl⟩
  obtain ⟨E, -, hE⟩ := exists_linearEquiv (n := n) h d
  obtain ⟨v, hv⟩ : ∃ v : ℝ →ᵇ Completion (PairFields e), ∀ t, v t = Real.exp (d * t) •
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e F u t) := ⟨_, hE ⟨u, huW⟩⟩
  have hweakR : IsWeakPath toCompletion (movingOrderHessian e F n) B' ⇑(f - Ψ p) v :=
    isWeakPath_linearWeight hD h hK hB' (g := w - s) huW
      (hDu.trans (congrArg (fun z => (w : PairPath M) - z) hs.symm))
      (fun t => by
        rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, hf, hr.vec p s hs, map_sub,
          Pi.sub_apply, map_sub, smul_sub]) hv
  have hQ : Q v + β.M.mulVecLin.toContinuousLinearMap p = y := by
    refine Eq.trans ?_ (congrArg Prod.snd heq)
    refine congrArg (fun z => z + β.M.mulVec p) (funext fun i => ?_)
    obtain ⟨t, ℓ, h1, h2⟩ := hr.eval i
    rw [h1, h2 u, hv]
  have hx : (v, p) = R (f, y) := (hR (f, y) (v, p)).1 ⟨hweakR, hQ⟩
  rw [← hx]
  exact ⟨hv, rfl⟩

end Converse

omit hD h hK hB hr hB'

namespace IsReadOperator

/-- **A framing gives a solution operator.** -/
theorem exists_solutionOperator (h : IsReadOperator e F n d D B')
    (hr : IsBorderReading e F n d β Ψ Q)
    (hf : β.IsFraming D (orientationSubmodule e) (orientationSubmodule e) (evalForms M)) :
    ∃ R, IsSolutionOperator toCompletion (movingOrderHessian e F n) B' Ψ Q
      β.M.mulVecLin.toContinuousLinearMap R := by
  obtain ⟨a, K, B, hF, hK, hD, hB, hB'⟩ := h
  exact exists_solutionOperator_of_isFraming hD hF hK hB hr hB' hf

variable {R : (ℝ →ᵇ Completion (PairFields e)) × (Fin β.n → ℝ) →L[ℝ]
    (ℝ →ᵇ Completion (PairFields e)) × (Fin β.m → ℝ)}

/-- **A solution operator gives a framing.** -/
theorem isFraming (h : IsReadOperator e F n d D B') (hr : IsBorderReading e F n d β Ψ Q)
    (hR : IsSolutionOperator toCompletion (movingOrderHessian e F n) B' Ψ Q
      β.M.mulVecLin.toContinuousLinearMap R) :
    β.IsFraming D (orientationSubmodule e) (orientationSubmodule e) (evalForms M) := by
  obtain ⟨a, K, B, hF, hK, hD, hB, hB'⟩ := h
  exact isFraming_of_isSolutionOperator hD hF hK hB hr hB' hR

/-- **The framed solution is read as that of the solution operator.** -/
theorem solve_reading (h : IsReadOperator e F n d D B') (hr : IsBorderReading e F n d β Ψ Q)
    (hR : IsSolutionOperator toCompletion (movingOrderHessian e F n) B' Ψ Q
      β.M.mulVecLin.toContinuousLinearMap R) (w : smoothPaths M)
    (hw : (w : PairPath M) ∈ orientationSubmodule e)
    (hwd : (w : PairPath M) ∈ weightedPaths e d d) (f : ℝ →ᵇ Completion (PairFields e))
    (hf : ∀ t, f t = Real.exp (d * t) •
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e F w t)) (y : Fin β.n → ℝ) :
    ∃ u : smoothPaths M, (u : PairPath M) ∈ orientationSubmodule e ∧
      Border.solve D (orientationSubmodule e : Set (PairPath M)) β.ψ β.Q β.M
        ((w : PairPath M), y) = ((u : PairPath M), (R (f, y)).2) ∧
      ∀ t, (R (f, y)).1 t = Real.exp (d * t) •
        (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
          (pathPairFields e F u t) := by
  have hex := ((h.isFraming hr hR).2.2.2.2 _ hw y).exists
  obtain ⟨hu, heq⟩ := Classical.epsilon_spec hex
  set x := Classical.epsilon fun x : PairPath M × (Fin β.m → ℝ) =>
    x.1 ∈ (orientationSubmodule e : Set (PairPath M)) ∧
      Border.extend D β.ψ β.Q β.M x = ((w : PairPath M), y)
  obtain ⟨a, K, B, hF, hK, hD, hB, hB'⟩ := h
  obtain ⟨h1, h2⟩ := solve_eq_of_isSolutionOperator hD hF hK hB hr hB' hR
    (u := ⟨x.1, orientationSubmodule_le_smoothPaths hu⟩) hu hwd heq hf
  exact ⟨⟨x.1, orientationSubmodule_le_smoothPaths hu⟩, hu, Prod.ext rfl h2.symm, h1⟩

end IsReadOperator

end FarTopology.InstantonClosed.Cylinder

end
