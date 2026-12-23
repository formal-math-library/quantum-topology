/-
Moving multiplications and moving composites as paths of order zero.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PathOperatorTerm
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PathTerms
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PointwiseOrders
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.HessianContinuity
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TimeFamily

/-!
# Moving multiplications as paths of order zero

Multiplication by a field of endomorphisms that is smooth in time and point and constant outside
an interval of times is, on every order from the second, differentiable in the time in the norm of
operators with the multiplication by the derivative as derivative.  So it is a path of order zero,
and so are composites of such paths with others.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.mulField Z hZ`: the multiplication.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_isZeroOrderPath_mulField`: the path of order zero.
* `FarTopology.InstantonClosed.Cylinder.IsZeroOrderPath.exists_comp`: composites.
-/

open Set Module MeasureTheory UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- Multiplication of fields by a smooth field of endomorphisms of the values. -/
def mulField (Z : M → imaginaryValues →L[ℝ] imaginaryValues)
    (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞ Z) :
    End ℝ (PairFields e) where
  toFun u := FrameFields.mk e.isFrame (fun x => Z x (u x)) (hZ.clm_apply u.contMDiff)
  map_add' u v := FrameFields.ext' <| funext fun x => by simp
  map_smul' c u := FrameFields.ext' <| funext fun x => by simp

omit [MeasurableSpace M] [BorelSpace M] in
/-- The values of a multiplication. -/
@[simp]
theorem mulField_apply (Z : M → imaginaryValues →L[ℝ] imaginaryValues)
    (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞ Z) (u : PairFields e)
    (x : M) : mulField Z hZ u x = Z x (u x) := rfl

variable [CompactSpace M]

/-- A multiplication has order zero. -/
theorem isJetBounded_mulField (Z : M → imaginaryValues →L[ℝ] imaginaryValues)
    (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞ Z) :
    IsJetBounded (mulField (e := e) Z hZ) :=
  isJetBounded_of_pointwise hZ fun _ _ => rfl

variable [T2Space M] {A : Form M} {hA : IsConnection A} {K L : ℝ → End ℝ (PairFields e)}
  {B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}

/-- **Paths of order zero compose.** -/
theorem IsZeroOrderPath.exists_comp (hK : IsZeroOrderPath hA K B)
    (hL : IsZeroOrderPath hA L B') : ∃ B'', IsZeroOrderPath hA (fun t => K t * L t) B'' := by
  obtain ⟨Bs, h1, h2⟩ := hK.exists_lifts
  obtain ⟨Js, g1, g2⟩ := hL.exists_lifts
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun t => (B t).comp (B' t))
      (B.continuous.clm_comp B'.continuous) (‖B‖ * ‖B'‖) fun t =>
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (B.norm_coe_le_norm t)
          (B'.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _)), fun t u => ?_,
    fun n t => (Bs n t).comp (Js n t), fun n hn j => (h1 n hn j).bilinear (g1 n hn j)
      (ContinuousLinearMap.compL ℝ (Completion (PairFields e)) (Completion (PairFields e))
        (Completion (PairFields e))), fun n hn t x => ?_⟩
  · show B t (B' t u) = _
    rw [hL.apply_coe, hK.apply_coe]
    rfl
  · show ((solvableOperator_extendedHessianEnd hA).inclusion ^ n) (Bs n t (Js n t x)) =
      B t (B' t _)
    rw [h2 n hn, g2 n hn]

variable {Z : ℝ → M → imaginaryValues →L[ℝ] imaginaryValues}

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- A smooth family that is constant before one time and after another does not change there. -/
theorem timeDeriv_eq_zero_of_const (hZ : IsSmoothFamily Z) {R : ℝ}
    (hl : ∀ t, t ≤ -R → Z t = Z (-R)) (hr : ∀ t, R ≤ t → Z t = Z R) {t : ℝ}
    (ht : t ≤ -R ∨ R ≤ t) (x : M) : deriv (fun s => Z s x) t = 0 := by
  have hd : DifferentiableAt ℝ (fun s => Z s x) t :=
    (contDiff_time hZ x).differentiable (by simp) t
  rcases ht with ht | ht
  · rw [← hd.derivWithin (uniqueDiffOn_Iic (-R) t ht),
      derivWithin_congr (s := Iic (-R)) (f := fun _ => Z (-R) x) (fun s hs => congrFun (hl s hs) x)
        (congrFun (hl t ht) x), derivWithin_fun_const]
    rfl
  · rw [← hd.derivWithin (uniqueDiffOn_Ici R t ht),
      derivWithin_congr (s := Ici R) (f := fun _ => Z R x) (fun s hs => congrFun (hr s hs) x)
        (congrFun (hr t ht) x), derivWithin_fun_const]
    rfl

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- Such a family is Lipschitz in the time, uniformly in the point. -/
theorem exists_norm_sub_le_of_const (hZ : IsSmoothFamily Z) {R : ℝ}
    (hl : ∀ t, t ≤ -R → Z t = Z (-R)) (hr : ∀ t, R ≤ t → Z t = Z R) :
    ∃ C, 0 ≤ C ∧ ∀ s t x, ‖Z t x - Z s x‖ ≤ C * |t - s| := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -|R|) (b := |R|)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn
      (contMDiff_timeDeriv hZ).continuous.continuousOn
  have hbd : ∀ t x, ‖deriv (fun s => Z s x) t‖ ≤ |C| := fun t x => by
    by_cases h : t ∈ Icc (-|R|) |R|
    · exact (hC (t, x) ⟨h, mem_univ x⟩).trans (le_abs_self C)
    · rw [timeDeriv_eq_zero_of_const hZ hl hr ?_ x, norm_zero]
      · exact abs_nonneg C
      · rcases not_and_or.1 h with h | h
        · exact .inl ((not_le.1 h).le.trans (neg_le_neg (le_abs_self R)))
        · exact .inr ((le_abs_self R).trans (not_le.1 h).le)
  exact ⟨|C|, abs_nonneg C, fun s t x => by
    simpa using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => ((contDiff_time hZ x).differentiable (by simp) r).hasDerivAt.hasDerivWithinAt)
      (fun r _ => hbd r x) (mem_univ s) (mem_univ t)⟩

variable [ConnectedSpace M] (hA)

/-- The multiplications of a family on an order. -/
def mulLift (hZ : IsSmoothFamily Z) (n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    Completion (PairFields e) →L[ℝ] Completion (PairFields e) :=
  SolvableOperator.scaleMap
    ((isJetBounded_mulField (Z t) (contMDiff_slice hZ t)).isScaleBounded hA hn)

omit [ConnectedSpace M] in
/-- The multiplication on an order on smooth fields. -/
theorem mulLift_embed (hZ : IsSmoothFamily Z) {n : ℕ} (hn : 2 ≤ n) (t : ℝ) (u : PairFields e) :
    mulLift (e := e) hA hZ n hn t ((solvableOperator_extendedHessianEnd hA).embed n u) =
      (solvableOperator_extendedHessianEnd hA).embed n (mulField (Z t) (contMDiff_slice hZ t) u) :=
  SolvableOperator.scaleMap_embed _ u

/-- The multiplications on an order are continuous and bounded. -/
theorem isBddSmooth_zero_mulLift (hZ : IsSmoothFamily Z) {R : ℝ}
    (hl : ∀ t, t ≤ -R → Z t = Z (-R)) (hr : ∀ t, R ≤ t → Z t = Z R) {n : ℕ} (hn : 2 ≤ n) :
    IsBddSmooth 0 (mulLift (e := e) hA hZ n hn) := by
  obtain ⟨L, hLc, hLe, -, hLb⟩ := exists_continuous_pointwise_lifts (e := e) hA hZ hn
  have h : L = mulLift (e := e) hA hZ n hn := funext fun t =>
    SolvableOperator.ext_embed (hT := solvableOperator_extendedHessianEnd hA) (m := n) fun u => by
      rw [hLe, mulLift_embed]
      rfl
  exact h ▸ ⟨hLc, hLb R hl hr⟩

/-- **The derivative in time of the multiplications on an order** is the multiplication by the
derivative. -/
theorem hasDerivAt_mulLift (hZ : IsSmoothFamily Z) {R : ℝ} (hl : ∀ t, t ≤ -R → Z t = Z (-R))
    (hr : ∀ t, R ≤ t → Z t = Z R) {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    HasDerivAt (mulLift (e := e) hA hZ n hn)
      (mulLift hA (contMDiff_timeDeriv hZ) n hn t) t := by
  set L := mulLift (e := e) hA hZ n hn
  set L' := mulLift (e := e) hA (contMDiff_timeDeriv hZ) n hn
  have hL' : Continuous L' := (isBddSmooth_zero_mulLift hA (contMDiff_timeDeriv hZ) (R := R)
    (fun r hr' => funext fun x => by
      rw [timeDeriv_eq_zero_of_const hZ hl hr (.inl hr'),
        timeDeriv_eq_zero_of_const hZ hl hr (.inl le_rfl)])
    (fun r hr' => funext fun x => by
      rw [timeDeriv_eq_zero_of_const hZ hl hr (.inr hr'),
        timeDeriv_eq_zero_of_const hZ hl hr (.inr le_rfl)]) hn).continuous
  set V := fun s => L 0 + ∫ r in (0 : ℝ)..s, L' r
  have hVd : ∀ s, HasDerivAt V (L' s) s := fun s =>
    ((hL'.integral_hasStrictDerivAt 0 s).hasDerivAt).const_add _
  suffices heq : L = V by
    rw [heq]; exact hVd t
  refine funext fun s => SolvableOperator.ext_embed
    (hT := solvableOperator_extendedHessianEnd hA) (m := n) fun u => sub_eq_zero.1 ?_
  refine Completion.denseRange_coe.eq_zero_of_inner_left ℝ fun ψ => ?_
  have hq : ∀ r, HasDerivAt
      (fun r => ⟪L r ((solvableOperator_extendedHessianEnd hA).embed n u),
        (ψ : Completion (PairFields e))⟫)
      ⟪L' r ((solvableOperator_extendedHessianEnd hA).embed n u),
        (ψ : Completion (PairFields e))⟫ r := fun r => by
    simp only [L, L', mulLift_embed]
    simp only [SolvableOperator.embed_apply, Completion.inner_coe,
      SolvableOperator.inner_shiftEquiv_pow]
    set φ := ((solvableOperator_extendedHessianEnd (e := e) hA).shiftEquiv ^ n) ψ
    simp only [FrameFields.inner_def, mulField_apply]
    exact hasDerivAt_integral_family (e := e) (f := fun r x => ⟪Z r x (u x), φ x⟫)
      (f' := fun r x => ⟪deriv (fun s => Z s x) r (u x), φ x⟫)
      (fun r => ((contMDiff_slice hZ r).clm_apply u.contMDiff).continuous.inner
        φ.contMDiff.continuous)
      ((((contMDiff_timeDeriv hZ).clm_apply (u.contMDiff.comp contMDiff_snd)).continuous).inner
        (φ.contMDiff.continuous.comp continuous_snd))
      (fun r x => by
        simpa using ((((contDiff_time hZ x).differentiable (by simp) r).hasDerivAt).clm_apply
          (hasDerivAt_const r (u x))).inner ℝ (hasDerivAt_const r (φ x))) r
  have hd : ∀ r, HasDerivAt
      (fun r => ⟪L r ((solvableOperator_extendedHessianEnd hA).embed n u) -
        V r ((solvableOperator_extendedHessianEnd hA).embed n u),
      (ψ : Completion (PairFields e))⟫) 0 r := fun r => by
    simp only [inner_sub_left]
    refine ((hq r).sub (((hVd r).clm_apply (hasDerivAt_const r
      ((solvableOperator_extendedHessianEnd hA).embed n u))).inner ℝ
      (hasDerivAt_const r _))).congr_deriv ?_
    simp
  have := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) s 0
  simpa [V] using this

/-- The multiplications on an order are bounded smooth in the time. -/
theorem isBddSmooth_mulLift (hZ : IsSmoothFamily Z) {R : ℝ} (hl : ∀ t, t ≤ -R → Z t = Z (-R))
    (hr : ∀ t, R ≤ t → Z t = Z R) {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    IsBddSmooth j (mulLift (e := e) hA hZ n hn) := by
  induction j generalizing Z with
  | zero => exact isBddSmooth_zero_mulLift hA hZ hl hr hn
  | succ j ih =>
    refine ⟨(isBddSmooth_zero_mulLift hA hZ hl hr hn).exists_bound, _,
      hasDerivAt_mulLift hA hZ hl hr hn, ih (contMDiff_timeDeriv hZ) (fun r hr' => ?_)
        fun r hr' => ?_⟩
    · exact funext fun x => by
        rw [timeDeriv_eq_zero_of_const hZ hl hr (.inl hr'),
          timeDeriv_eq_zero_of_const hZ hl hr (.inl le_rfl)]
    · exact funext fun x => by
        rw [timeDeriv_eq_zero_of_const hZ hl hr (.inr hr'),
          timeDeriv_eq_zero_of_const hZ hl hr (.inr le_rfl)]

/-- **A moving multiplication is a path of order zero.** -/
theorem exists_isZeroOrderPath_mulField (hZ : IsSmoothFamily Z) {R : ℝ}
    (hl : ∀ t, t ≤ -R → Z t = Z (-R)) (hr : ∀ t, R ≤ t → Z t = Z R) :
    ∃ B, IsZeroOrderPath (e := e) hA (fun t => mulField (Z t) (contMDiff_slice hZ t)) B := by
  set hJ := fun t => isJetBounded_mulField (e := e) (Z t) (contMDiff_slice hZ t)
  set T := fun t => (hJ t).extension
  obtain ⟨C, hC0, hC⟩ := exists_norm_sub_le_of_const hZ hl hr
  have hlip : ∀ s t, ‖T t - T s‖ ≤ C * |t - s| := fun s t =>
    norm_le_of_forall_coe (by positivity) fun u => by
      rw [sub_apply, IsJetBounded.extension_coe, IsJetBounded.extension_coe, ← Completion.coe_sub,
        Completion.norm_coe]
      refine norm_le_mul_of_pointwise (by positivity) fun x => ?_
      rw [FrameFields.coe_sub, Pi.sub_apply, mulField_apply, mulField_apply, ← sub_apply]
      exact ((Z t x - Z s x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hC s t x) (norm_nonneg _))
  have hcont : Continuous T :=
    (LipschitzWith.of_dist_le_mul (K := ⟨C, hC0⟩) fun t s => by
      rw [dist_eq_norm, Real.dist_eq]
      exact hlip s t).continuous
  obtain ⟨D, hD⟩ := exists_bound_of_eventually_const hcont (R := R)
    (fun t ht => ContinuousLinearMap.ext fun x => by
      induction x using Completion.induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih u =>
        simp only [T, IsJetBounded.extension_coe]
        exact congrArg _ (FrameFields.ext' <| funext fun y => by simp [hl t ht]))
    (fun t ht => ContinuousLinearMap.ext fun x => by
      induction x using Completion.induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih u =>
        simp only [T, IsJetBounded.extension_coe]
        exact congrArg _ (FrameFields.ext' <| funext fun y => by simp [hr t ht]))
  refine ⟨.ofNormedAddCommGroup T hcont D hD, fun t u => (hJ t).extension_coe u,
    fun n t => if hn : 2 ≤ n then mulLift hA hZ n hn t else 0,
    fun n hn j => by simpa only [dif_pos hn] using isBddSmooth_mulLift hA hZ hl hr hn j,
    fun n hn t x => ?_⟩
  simp only [dif_pos hn]
  exact (hJ t).inclusion_pow_scaleMap hA hn x

end FarTopology.InstantonClosed.Cylinder
