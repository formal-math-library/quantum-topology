/-
The orders of the scale along a path of frames.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FrameContinuity
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.RegularKernel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.BoundedSmooth
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingRegularity

/-!
# Moving Hessians on the orders of the scale

The orders are those of the extended Hessian of the trivial connection in one frame; by the jet
norms they are also those of every other frame, read through the isometry of the fields.  The
extended Hessian of another frame lowers an order by one, and along a smooth path of frames this
operator between two orders is smooth in the time in operator norm.

## Main definitions and results

* `FarTopology.InstantonClosed.Cylinder.exists_orderCongr`: the orders of two frames.
* `FarTopology.InstantonClosed.Cylinder.exists_orderPaths`: the paths of a moving Hessian in the
  orders.
* `FarTopology.InstantonClosed.Cylinder.hasDerivAt_operator_of_weak`: derivatives in operator norm
  from weak derivatives.
* `FarTopology.InstantonClosed.Cylinder.orderHessian e f n`: the operator from order `n + 1` to `n`.
* `FarTopology.InstantonClosed.Cylinder.continuous_orderHessian`: continuity in parameters.
* `FarTopology.InstantonClosed.Cylinder.contDiff_orderHessian`: smoothness in the time.
* `FarTopology.InstantonClosed.Cylinder.isBddSmooth_orderHessian`: for paths constant near infinity.
-/

open Set Module MeasureTheory Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The scale of the extended Hessian of the trivial connection in a frame. -/
theorem trivialScale (e : OrientedFrame o) :
    SolvableOperator (extendedHessianEnd (e := e) isConnection_trivial) :=
  solvableOperator_extendedHessianEnd isConnection_trivial

/-- A path of operators is differentiable in operator norm from its weak derivatives on a dense
set, when these are given by a path of operators continuous in operator norm. -/
theorem hasDerivAt_operator_of_weak {X H S D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [AddCommGroup S]
    [Module ℝ S] {d : D → X} (hd : DenseRange d) {i : S →ₗ[ℝ] H} (hi : DenseRange i)
    {T T' : ℝ → X →L[ℝ] H} (hc : Continuous T')
    (h : ∀ u φ t, HasDerivAt (fun s => ⟪T s (d u), i φ⟫) ⟪T' t (d u), i φ⟫ t) (t : ℝ) :
    HasDerivAt T (T' t) t := by
  set G := fun t => T 0 + ∫ r in (0 : ℝ)..t, T' r with hG
  have hGd : ∀ t, HasDerivAt G (T' t) t := fun t =>
    ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add _
  have heq : T = G := funext fun t => ContinuousLinearMap.ext fun x => by
    refine hd.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
    have h1 : ∀ r, HasDerivAt (fun r => T r (d u)) (T' r (d u)) r :=
      hasDerivAt_of_weak hi (L := ContinuousLinearMap.id ℝ H) Function.injective_id
        (hc.clm_apply continuous_const) (h u)
    have h2 : ∀ r, HasDerivAt (fun r => G r (d u)) (T' r (d u)) r := fun r =>
      (ContinuousLinearMap.apply ℝ H (d u)).hasFDerivAt.comp_hasDerivAt r (hGd r)
    have h3 := is_const_of_deriv_eq_zero (fun r => ((h1 r).fun_sub (h2 r)).differentiableAt)
      (fun r => ((h1 r).fun_sub (h2 r)).deriv.trans (sub_self _)) t 0
    simpa [hG, sub_eq_zero] using h3
  exact heq ▸ hGd t

/-- A linear map of fields bounded between the orders of two frames extends to the completions. -/
theorem exists_completionMap {e f : OrientedFrame o} (n : ℕ) (L : PairFields f →ₗ[ℝ] PairFields e)
    {C : ℝ} (hC : ∀ u, ‖((trivialScale e).shiftEquiv ^ n) (L u)‖ ≤
      C * ‖((trivialScale f).shiftEquiv ^ n) u‖) :
    ∃ U : Completion (PairFields f) →L[ℝ] Completion (PairFields e),
      ∀ u, U ((trivialScale f).embed n u) = (trivialScale e).embed n (L u) := by
  let P : PairFields f →ₗ[ℝ] PairFields e := ((trivialScale e).shiftEquiv ^ n).toLinearMap ∘ₗ L ∘ₗ
    ((trivialScale f).shiftEquiv ^ n).symm.toLinearMap
  exact ⟨(P.mkContinuousOfExistsBound ⟨C, fun u => by
    simpa [P] using hC (((trivialScale f).shiftEquiv ^ n).symm u)⟩).completion, fun u => by
    simp [P, SolvableOperator.embed_apply]⟩

/-- The norms of an order of two frames: multiplication by a smooth function is bounded. -/
theorem exists_norm_pow_le_of_scalar (e f : OrientedFrame o) {r : M → ℝ}
    (hr : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ r) (n : ℕ) :
    ∃ C : ℝ, ∀ (u : PairFields f) (v : PairFields e), (∀ x, v x = r x • u x) →
      ‖((trivialScale e).shiftEquiv ^ n) v‖ ≤ C * ‖((trivialScale f).shiftEquiv ^ n) u‖ := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e)
    (isConnection_trivial (M := M))
  obtain ⟨Y', hY', hD'⟩ := exists_extendedHessianEnd_eq_systemApply (e := f)
    (isConnection_trivial (M := M))
  obtain ⟨a, ha, hle⟩ := exists_norm_shiftEquiv_pow_le_jetNorm hY hD (trivialScale e) n
  obtain ⟨b, hb, hge⟩ := exists_jetNorm_le_norm_shiftEquiv_pow inner_imaginarySymbol
    imaginarySymbol_clifford hY' hD' (trivialScale f) n
  obtain ⟨R, hR, hmul⟩ := exists_jetNorm_clm_le e.isFrame n
    (Z := fun x => r x • ContinuousLinearMap.id ℝ imaginaryValues) (hr.smul contMDiff_const)
  obtain ⟨A, hA, hfr⟩ := exists_jetNorm_le_of_frames (V := imaginaryValues) f.isFrame e.isFrame n
  refine ⟨a * (R * (A * b)), fun u v huv => ?_⟩
  rw [mul_assoc, mul_assoc, mul_assoc]
  refine (hle v).trans (mul_le_mul_of_nonneg_left ?_ ha)
  refine ((le_of_eq (congrArg _ (funext fun x => ?_))).trans (hmul (⇑u) u.contMDiff)).trans
    (mul_le_mul_of_nonneg_left ((hfr _ u.contMDiff).trans
      (mul_le_mul_of_nonneg_left (hge u) hA)) hR)
  simp [huv x]

/-- **The orders of two frames.**  The isometry of the fields of two frames is an isomorphism on
every order, compatible with the inclusions. -/
theorem exists_orderCongr (e f : OrientedFrame o) (n : ℕ) :
    ∃ U : Completion (PairFields f) ≃L[ℝ] Completion (PairFields e),
      (∀ u, U ((trivialScale f).embed n u) = (trivialScale e).embed n (frameFields e f u)) ∧
      ∀ x, ((trivialScale e).inclusion ^ n) (U x) =
        completionCongr (frameFields e f) (((trivialScale f).inclusion ^ n) x) := by
  obtain ⟨C, hC⟩ := exists_norm_pow_le_of_scalar e f (contMDiff_rootDensity e f) n
  obtain ⟨D, hD⟩ := exists_norm_pow_le_of_scalar f e
    ((contMDiff_rootDensity e f).inv₀ fun x => (rootDensity_pos e f x).ne') n
  obtain ⟨U, hU⟩ := exists_completionMap n (frameFields e f).toLinearEquiv.toLinearMap
    fun u => hC u (frameFields e f u) fun _ => rfl
  obtain ⟨U', hU'⟩ := exists_completionMap n (frameFields e f).symm.toLinearEquiv.toLinearMap
    fun u => hD u ((frameFields e f).symm u) fun _ => rfl
  have h₁ : U'.comp U = ContinuousLinearMap.id ℝ _ :=
    SolvableOperator.ext_embed (hT := (trivialScale f)) (m := n) fun u => by simp [hU, hU']
  have h₂ : U.comp U' = ContinuousLinearMap.id ℝ _ :=
    SolvableOperator.ext_embed (hT := (trivialScale e)) (m := n) fun u => by simp [hU, hU']
  have h : ∀ (g : OrientedFrame o) (v : PairFields g),
      ((trivialScale g).inclusion ^ n) ((trivialScale g).embed n v) =
        (v : Completion (PairFields g)) := fun g v => by
    simpa [SolvableOperator.embed_zero] using (trivialScale g).inclusion_pow_embed 0 n v
  refine ⟨ContinuousLinearEquiv.equivOfInverse U U' (fun x => by rw [← U'.comp_apply U x, h₁]; rfl)
    (fun x => by rw [← U.comp_apply U' x, h₂]; rfl), fun u => ?_, fun x => ?_⟩
  · simpa using hU u
  simp only [ContinuousLinearEquiv.equivOfInverse_apply]
  refine ((trivialScale f).denseRange_embed n).induction_on x ?_ fun u => ?_
  · exact isClosed_eq ((((trivialScale e).inclusion ^ n).comp U).continuous)
      ((completionCongr (frameFields e f)).continuous.comp
        ((trivialScale f).inclusion ^ n).continuous)
  · simp [hU, h]

section Parameters

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : P → End ℝ (PairFields e)}
  {Z : Fin 3 → P → M → imaginaryValues →L[ℝ] imaginaryValues}
  {W : P → M → imaginaryValues →L[ℝ] imaginaryValues}
  (hZ : ∀ i, ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
    fun q : P × M => Z i q.1 q.2)
  (hW : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
    fun q : P × M => W q.1 q.2)
  (hK : ∀ t (v : PairFields e), ⇑(K t v) =
    fun x => (∑ i, Z i t x (Manifold.frameDeriv e.toFun i (⇑v) x)) + W t x (v x))

include hZ hW hK in
/-- Such operators lower an order by one. -/
theorem isScaleBounded_of_coefficients (n : ℕ) (t : P) :
    (trivialScale e).IsScaleBounded (n + 1) n (K t) := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e)
    (isConnection_trivial (M := M))
  obtain ⟨a, ha, hle⟩ := exists_norm_shiftEquiv_pow_le_jetNorm hY hD (trivialScale e) n
  obtain ⟨b, hb, hge⟩ := exists_jetNorm_le_norm_shiftEquiv_pow inner_imaginarySymbol
    imaginarySymbol_clifford hY hD (trivialScale e) (n + 1)
  obtain ⟨C, hC, hfo⟩ := exists_jetNorm_firstOrder_le e.isFrame n
    (fun i => ((hZ i).comp ((contMDiff_const (c := t)).prodMk contMDiff_id) :))
    (hW.comp ((contMDiff_const (c := t)).prodMk contMDiff_id) :)
  refine ⟨a * (C * b), fun v => ?_⟩
  rw [mul_assoc, mul_assoc]
  exact (hle _).trans (mul_le_mul_of_nonneg_left
    ((congrArg _ (hK t v)).trans_le ((hfo _ v.contMDiff).trans
      (mul_le_mul_of_nonneg_left (hge v) hC))) ha)

include hZ hW hK in
/-- **Continuity in operator norm** between two orders. -/
theorem continuous_scaleMap_of_coefficients (n : ℕ) :
    Continuous fun t =>
      SolvableOperator.scaleMap (isScaleBounded_of_coefficients hZ hW hK n t) := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e)
    (isConnection_trivial (M := M))
  obtain ⟨a, ha, hle⟩ := exists_norm_shiftEquiv_pow_le_jetNorm hY hD (trivialScale e) n
  obtain ⟨b, hb, hge⟩ := exists_jetNorm_le_norm_shiftEquiv_pow inner_imaginarySymbol
    imaginarySymbol_clifford hY hD (trivialScale e) (n + 1)
  refine continuous_iff_continuousAt.2 fun s => Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [eventually_jetNorm_sub_le_of_coefficients hZ hW hK n s
    (ε := ε / 2 / (a * b + 1)) (by positivity)] with t ht
  set δ := ε / 2 / (a * b + 1)
  have hδ : 0 ≤ δ := by positivity
  rw [dist_eq_norm]
  refine (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x => ?_).trans_lt
    (half_lt_self hε)
  refine ((trivialScale e).denseRange_embed (n + 1)).induction_on x
    (isClosed_le (by fun_prop) (by fun_prop)) fun v => ?_
  rw [_root_.sub_apply, SolvableOperator.scaleMap_embed, SolvableOperator.scaleMap_embed,
    ← map_sub, SolvableOperator.norm_embed, SolvableOperator.norm_embed]
  refine (hle _).trans ((mul_le_mul_of_nonneg_left ((ht v).trans
    (mul_le_mul_of_nonneg_left (hge v) hδ)) ha).trans ?_)
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc a * δ * b = ε / 2 * (a * b / (a * b + 1)) := by simp only [δ]; ring
    _ ≤ ε / 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith))
      (half_pos hε).le
    _ = ε / 2 := mul_one _

end Parameters

section Coefficients

variable {K : ℝ → End ℝ (PairFields e)}
  {Z : Fin 3 → ℝ → M → imaginaryValues →L[ℝ] imaginaryValues}
  {W : ℝ → M → imaginaryValues →L[ℝ] imaginaryValues} (hZ : ∀ i, IsSmoothFamily (Z i))
  (hW : IsSmoothFamily W)
  (hK : ∀ t (v : PairFields e), ⇑(K t v) =
    fun x => (∑ i, Z i t x (Manifold.frameDeriv e.toFun i (⇑v) x)) + W t x (v x))

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
include hZ hW in
/-- Coefficients give operators. -/
theorem exists_end_of_coefficients : ∃ K : ℝ → End ℝ (PairFields e),
    ∀ t (v : PairFields e), ⇑(K t v) =
      fun x => (∑ i, Z i t x (Manifold.frameDeriv e.toFun i (⇑v) x)) + W t x (v x) :=
  ⟨fun t =>
    { toFun := fun v => FrameFields.mk e.isFrame _ (contMDiff_firstOrder e.isFrame
        (fun i => contMDiff_slice (hZ i) t) (contMDiff_slice hW t) v.contMDiff)
      map_add' := fun u v => FrameFields.ext' <| funext fun x => by
        simp only [FrameFields.coe_mk, FrameFields.coe_add, Pi.add_apply,
          frameDeriv_add' _ u.contMDiff v.contMDiff, map_add, Finset.sum_add_distrib]
        abel
      map_smul' := fun c u => FrameFields.ext' <| funext fun x => by
        have hd : ∀ i, Manifold.frameDeriv e.toFun i (c • ⇑u) x =
            c • Manifold.frameDeriv e.toFun i (⇑u) x := fun i =>
          Manifold.frameDeriv_clm_apply e.toFun i
            (c • ContinuousLinearMap.id ℝ imaginaryValues)
            (u.contMDiff.mdifferentiableAt (by simp))
        simp only [FrameFields.coe_mk, FrameFields.coe_smul, Pi.smul_apply, hd, map_smul,
          RingHom.id_apply, smul_add, Finset.smul_sum] },
    fun _ _ => rfl⟩

include hZ hW hK in
/-- The derivative between two orders is the operator of the derivatives of the coefficients. -/
theorem exists_hasDerivAt_scaleMap (n : ℕ) :
    ∃ (K' : ℝ → End ℝ (PairFields e))
      (hK' : ∀ t (v : PairFields e), ⇑(K' t v) =
        fun x => (∑ i, deriv (fun s => Z i s x) t (Manifold.frameDeriv e.toFun i (⇑v) x)) +
          deriv (fun s => W s x) t (v x)),
      ∀ t, HasDerivAt
        (fun t => SolvableOperator.scaleMap (isScaleBounded_of_coefficients hZ hW hK n t))
        (SolvableOperator.scaleMap (isScaleBounded_of_coefficients
          (fun i => contMDiff_timeDeriv (hZ i)) (contMDiff_timeDeriv hW) hK' n t)) t := by
  obtain ⟨K', hK'⟩ := exists_end_of_coefficients (e := e) (fun i => contMDiff_timeDeriv (hZ i))
    (contMDiff_timeDeriv hW)
  refine ⟨K', hK', ?_⟩
  set S := fun t => SolvableOperator.scaleMap (isScaleBounded_of_coefficients hZ hW hK n t) with hS
  set S' := fun t => SolvableOperator.scaleMap (isScaleBounded_of_coefficients
    (fun i => contMDiff_timeDeriv (hZ i)) (contMDiff_timeDeriv hW) hK' n t) with hS'
  have hc : Continuous S' := continuous_scaleMap_of_coefficients
    (fun i => contMDiff_timeDeriv (hZ i)) (contMDiff_timeDeriv hW) hK' n
  have hweak : ∀ (u φ : PairFields e) t, HasDerivAt
      (fun s => ⟪S s ((trivialScale e).embed (n + 1) u), toCompletion φ⟫)
      ⟪S' t ((trivialScale e).embed (n + 1) u), toCompletion φ⟫ t := fun u φ t => by
    simp only [hS, hS', SolvableOperator.scaleMap_embed]
    simp only [SolvableOperator.embed_apply, toCompletion_apply, Completion.inner_coe,
      SolvableOperator.inner_shiftEquiv_pow, FrameFields.inner_def, hK, hK']
    set w := ((trivialScale e).shiftEquiv ^ n) φ
    have hdu : ∀ i, Continuous (Manifold.frameDeriv e.toFun i (⇑u)) := fun i =>
      (contMDiff_frameDeriv' e.isFrame i u.contMDiff).continuous
    refine hasDerivAt_integral_family e
      (f := fun s x => ⟪(∑ i, Z i s x (Manifold.frameDeriv e.toFun i (⇑u) x)) + W s x (u x), w x⟫)
      (f' := fun s x => ⟪(∑ i, deriv (fun r => Z i r x) s (Manifold.frameDeriv e.toFun i (⇑u) x)) +
        deriv (fun r => W r x) s (u x), w x⟫) (fun s => ?_) ?_ (fun s x => ?_) t
    · exact (((continuous_finsetSum _ fun i _ =>
        (contMDiff_slice (hZ i) s).continuous.clm_apply (hdu i)).add
          ((contMDiff_slice hW s).continuous.clm_apply u.contMDiff.continuous)).inner
            w.contMDiff.continuous)
    · exact (((continuous_finsetSum _ fun i _ =>
        (contMDiff_timeDeriv (hZ i)).continuous.clm_apply ((hdu i).comp continuous_snd)).add
          ((contMDiff_timeDeriv hW).continuous.clm_apply
            (u.contMDiff.continuous.comp continuous_snd))).inner
              (w.contMDiff.continuous.comp continuous_snd))
    · have h : ∀ {X : ℝ → M → imaginaryValues →L[ℝ] imaginaryValues}, IsSmoothFamily X →
          ∀ p, HasDerivAt (fun r => X r x p) (deriv (fun r => X r x) s p) s := fun hX p =>
        (ContinuousLinearMap.apply ℝ imaginaryValues p).hasFDerivAt.comp_hasDerivAt s
          (((contDiff_time hX x).differentiable (by simp)) s).hasDerivAt
      exact (((HasDerivAt.fun_sum fun i _ => h (hZ i) _).add (h hW _)).inner ℝ
        (hasDerivAt_const s (w x))).congr_deriv (by simp)
  show ∀ t, HasDerivAt S (S' t) t
  exact hasDerivAt_operator_of_weak ((trivialScale e).denseRange_embed (n + 1))
    Completion.denseRange_coe hc hweak

end Coefficients

/-- Operators with coefficients smooth in time and point are smooth between two orders. -/
theorem contDiff_scaleMap_of_coefficients (k n : ℕ) : ∀ {K : ℝ → End ℝ (PairFields e)}
    {Z : Fin 3 → ℝ → M → imaginaryValues →L[ℝ] imaginaryValues}
    {W : ℝ → M → imaginaryValues →L[ℝ] imaginaryValues} (hZ : ∀ i, IsSmoothFamily (Z i))
    (hW : IsSmoothFamily W) (hK : ∀ t (v : PairFields e), ⇑(K t v) =
      fun x => (∑ i, Z i t x (Manifold.frameDeriv e.toFun i (⇑v) x)) + W t x (v x)),
    ContDiff ℝ k fun t =>
      SolvableOperator.scaleMap (isScaleBounded_of_coefficients hZ hW hK n t) := by
  induction k with
  | zero => exact fun hZ hW hK => contDiff_zero.2 (continuous_scaleMap_of_coefficients hZ hW hK n)
  | succ k ih =>
    intro K Z W hZ hW hK
    obtain ⟨K', hK', hd⟩ := exists_hasDerivAt_scaleMap hZ hW hK n
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by simp, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hd t).differentiableAt, fun h => absurd h (by simp), ?_⟩
    rw [show deriv _ = _ from funext fun t => (hd t).deriv]
    exact ih (fun i => contMDiff_timeDeriv (hZ i)) (contMDiff_timeDeriv hW) hK'

/-- A continuous path that is constant before `a` and after `b` is bounded. -/
theorem exists_bound_of_constant_ends {X : Type*} [NormedAddCommGroup X] {g : ℝ → X}
    (hg : Continuous g) {a b : ℝ} {p q : X} (hm : ∀ t < a, g t = p) (hp : ∀ t, b < t → g t = q) :
    ∃ C, ∀ t, ‖g t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C (max ‖p‖ ‖q‖), fun t => ?_⟩
  rcases lt_or_ge t a with ht | ht
  · rw [hm t ht]; exact le_max_of_le_right (le_max_left _ _)
  rcases lt_or_ge b t with ht' | ht'
  · rw [hp t ht']; exact le_max_of_le_right (le_max_right _ _)
  · exact (hC t ⟨ht, ht'⟩).trans (le_max_left _ _)

/-- The extended Hessian of a frame lowers an order of another by one. -/
theorem isScaleBounded_frameHessian (e f : OrientedFrame o) (n : ℕ) :
    (trivialScale e).IsScaleBounded (n + 1) n (frameHessian e f) := by
  obtain ⟨Z, W, hZ, hW, hH⟩ := exists_frameHessian_eq (e := e) (P := ℝ) (fun _ => f) fun a b =>
    (contMDiff_transition e f a b).comp contMDiff_snd
  exact isScaleBounded_of_coefficients hZ hW hH n 0

/-- The extended Hessian of the frame `f` from order `n + 1` of the frame `e` to order `n`. -/
def orderHessian (e f : OrientedFrame o) (n : ℕ) :
    Completion (PairFields e) →L[ℝ] Completion (PairFields e) :=
  SolvableOperator.scaleMap (isScaleBounded_frameHessian e f n)

/-- The operator on fields. -/
theorem orderHessian_embed (e f : OrientedFrame o) (n : ℕ) (u : PairFields e) :
    orderHessian e f n ((trivialScale e).embed (n + 1) u) =
      (trivialScale e).embed n (frameHessian e f u) :=
  SolvableOperator.scaleMap_embed _ u

/-- The operator between the orders is the one on the completion, weakly. -/
theorem inner_inclusion_orderHessian (e f : OrientedFrame o) (n : ℕ)
    (x : Completion (PairFields e)) (φ : PairFields e) :
    ⟪((trivialScale e).inclusion ^ n) (orderHessian e f n x), toCompletion φ⟫ =
      ⟪((trivialScale e).inclusion ^ (n + 1)) x, toCompletion (frameHessian e f φ)⟫ := by
  have h : ∀ m (v : PairFields e),
      ((trivialScale e).inclusion ^ m) ((trivialScale e).embed m v) =
        (v : Completion (PairFields e)) := fun m v => by
    simpa [SolvableOperator.embed_zero] using (trivialScale e).inclusion_pow_embed 0 m v
  refine ((trivialScale e).denseRange_embed (n + 1)).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
  simp only [orderHessian_embed, h, toCompletion_apply, Completion.inner_coe, inner_frameHessian]

/-- **Continuity in a parameter**: for a family of frames smooth in a parameter of a normed space
and the point the operators between two orders are continuous in operator norm. -/
theorem continuous_orderHessian {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (G : P → OrientedFrame o)
    (hG : ∀ a b, ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun q : P × M => e.transition (G q.1) q.2 a b)
    (n : ℕ) : Continuous fun q => orderHessian e (G q) n := by
  obtain ⟨Z, W, hZ, hW, hH⟩ := exists_frameHessian_eq G hG
  exact continuous_scaleMap_of_coefficients hZ hW hH n

variable (F : ℝ → OrientedFrame o) (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)

include hF

/-- **Smoothness in the time**, in operator norm between two orders. -/
theorem contDiff_orderHessian (n : ℕ) : ContDiff ℝ ∞ fun t => orderHessian e (F t) n := by
  obtain ⟨Z, W, hZ, hW, hH⟩ := exists_frameHessian_eq F hF
  exact contDiff_infty.2 fun k => contDiff_scaleMap_of_coefficients k n hZ hW hH

/-- **A path of frames constant near both ends** gives bounded smooth paths between two orders. -/
theorem isBddSmooth_orderHessian {a b : ℝ} (hm : ∀ t ≤ a, F t = F a) (hp : ∀ t, b ≤ t → F t = F b)
    (n j : ℕ) : IsBddSmooth j fun t => orderHessian e (F t) n := by
  have main : ∀ (j : ℕ) {g : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)},
      ContDiff ℝ ∞ g → ∀ {p q}, (∀ t < a, g t = p) → (∀ t, b < t → g t = q) →
        IsBddSmooth j g := fun j {g} hg {p q} hgm hgp => by
    induction j generalizing g p q with
    | zero => exact ⟨hg.continuous, exists_bound_of_constant_ends hg.continuous hgm hgp⟩
    | succ j ih =>
      refine ⟨exists_bound_of_constant_ends hg.continuous hgm hgp, deriv g,
        fun t => ((hg.differentiable (by simp)) t).hasDerivAt,
        ih (p := 0) (q := 0) (contDiff_infty_iff_deriv.1 hg).2 (fun t ht => ?_) fun t ht => ?_⟩
      · rw [(eventuallyEq_of_mem (Iio_mem_nhds ht) hgm).deriv_eq, deriv_const]
      · rw [(eventuallyEq_of_mem (Ioi_mem_nhds ht) hgp).deriv_eq, deriv_const]
  exact main j (contDiff_orderHessian F hF n) (p := orderHessian e (F a) n)
    (q := orderHessian e (F b) n) (fun t ht => by rw [hm t ht.le]) fun t ht => by rw [hp t ht.le]

/-- **The orders of a moving Hessian**: on each order it is a bounded smooth path of operators to
the order below, the one of the equation tested against fields. -/
theorem exists_orderPaths {a : ℝ} (hFc : ∀ t, F t = F (max (-a) (min a t))) :
    ∃ As : ℕ → ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      (∀ k t u, As k t ((trivialScale e).embed (k + 1) u) =
        (trivialScale e).embed k (-frameHessian e (F t) u)) ∧
      (∀ k j, IsBddSmooth j (As k)) ∧
      ∀ k, IsOrderPath toCompletion (movingHessian e F) (trivialScale e).inclusion k (As k) := by
  have hm : ∀ t ≤ -|a|, F t = F (-|a|) := fun t ht => by
    rw [hFc t, hFc (-|a|)]
    congr 1
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h] at ht ⊢
      simp [min_eq_right (ht.trans (neg_le_self h)), ht, min_eq_right (neg_le_self h)]
    · rw [max_eq_left ((min_le_left _ _).trans (h.trans (neg_nonneg.2 h))),
        max_eq_left ((min_le_left _ _).trans (h.trans (neg_nonneg.2 h)))]
  have hp : ∀ t, |a| ≤ t → F t = F |a| := fun t ht => by
    rw [hFc t, hFc |a|, min_eq_left ((le_abs_self a).trans ht), min_eq_left (le_abs_self a)]
  refine ⟨fun k t => -orderHessian e (F t) k, fun k t u => ?_,
    fun k j => ?_, fun k => ⟨(contDiff_orderHessian F hF k).continuous.neg, fun t x φ => ?_⟩⟩
  · rw [_root_.neg_apply, orderHessian_embed, map_neg]
  · simpa using (isBddSmooth_orderHessian F hF hm hp k j).map (-ContinuousLinearMap.id ℝ _)
  · simp only [movingHessian, _root_.neg_apply, map_neg, LinearMap.neg_apply,
      LinearMap.comp_apply, inner_neg_left, inner_neg_right, inner_inclusion_orderHessian]

end FarTopology.InstantonClosed.Cylinder
