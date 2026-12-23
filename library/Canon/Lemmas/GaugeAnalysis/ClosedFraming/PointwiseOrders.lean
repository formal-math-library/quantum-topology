/-
Multiplication by a moving field of endomorphisms on the orders of the scale.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.OrderZero
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.Algebra
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.InteriorEstimate

/-!
# Multiplication on the orders

Multiplication by a field of endomorphisms of the values is bounded on every order from the second
by the jet norms of the values of the field on a basis.  So a smooth family of such fields gives
on every order a continuous path of bounded operators, bounded if the family is constant outside
a bounded interval of times.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_norm_scaleMap_pointwise_le`: the bound.
* `FarTopology.InstantonClosed.Cylinder.exists_continuous_pointwise_lifts`: the paths.
-/

open Set Module MeasureTheory UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

/-- A continuous function that is constant before one time and after another is bounded. -/
theorem exists_bound_of_eventually_const {Y : Type*} [NormedAddCommGroup Y] {f : ℝ → Y}
    (hf : Continuous f) {R : ℝ} (hl : ∀ t, t ≤ -R → f t = f (-R))
    (hr : ∀ t, R ≤ t → f t = f R) : ∃ C, ∀ t, ‖f t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -|R|) (b := |R|)).exists_bound_of_continuousOn
    hf.continuousOn
  have h : ∀ s, |s| ≤ |R| → ‖f s‖ ≤ C := fun s hs => hC s (abs_le.1 hs)
  refine ⟨C, fun t => ?_⟩
  rcases le_or_gt t (-R) with ht | ht
  · rw [hl t ht]
    exact h _ (by rw [abs_neg])
  · rcases le_or_gt R t with ht' | ht'
    · rw [hr t ht']
      exact h _ le_rfl
    · exact h t (abs_le.2 ⟨by linarith [le_abs_self R], by linarith [le_abs_self R]⟩)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {A : Form M}
  (hA : IsConnection A)

omit [T2Space M] [ConnectedSpace M] in
/-- The jet norms of zero vanish. -/
theorem jetNorm_zero (e : OrientedFrame o) (n : ℕ) :
    jetNorm e.toFun n (fun _ : M => (0 : imaginaryValues)) = 0 := by
  refine le_antisymm ?_ (jetNorm_nonneg _ _)
  have h := jetNorm_sum_le (F := imaginaryValues) e.isFrame n (∅ : Finset (Fin 1))
    (f := fun _ _ => 0) fun _ => contMDiff_const
  rw [Finset.sum_empty, Finset.sum_empty] at h
  exact h

/-- **Multiplication is bounded on an order by the jet norms of the multiplier** on a basis of the
values. -/
theorem exists_norm_scaleMap_pointwise_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : End ℝ (PairFields e)) (Z : M → imaginaryValues →L[ℝ] imaginaryValues)
      (hK : (solvableOperator_extendedHessianEnd hA).IsScaleBounded n n K),
      ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞ Z →
      (∀ u x, K u x = Z x (u x)) →
      ‖SolvableOperator.scaleMap hK‖ ≤ C * ∑ k, jetNorm e.toFun n
        (fun x => Z x (stdOrthonormalBasis ℝ imaginaryValues k)) := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) hA
  set hT := solvableOperator_extendedHessianEnd (e := e) hA
  obtain ⟨a, ha, hle⟩ := exists_jetNorm_le_norm_shiftEquiv_pow inner_imaginarySymbol
    imaginarySymbol_clifford hY hD hT n
  obtain ⟨b, hb, hge⟩ := exists_norm_shiftEquiv_pow_le_jetNorm hY hD hT n
  set v := stdOrthonormalBasis ℝ imaginaryValues
  choose c hc0 hc using fun k => exists_jetNorm_bilin_le e.isFrame finrank_euclideanSpace_fin
    ((ContinuousLinearMap.smulRightL ℝ imaginaryValues imaginaryValues (innerSL ℝ (v k)))) n hn
  refine ⟨b * a * ∑ k, c k,
    mul_nonneg (mul_nonneg hb ha) (Finset.sum_nonneg fun k _ => hc0 k), fun K Z hK hZ h => ?_⟩
  have hv : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues) ∞ fun x => Z x (v k) := fun k =>
    (ContinuousLinearMap.apply ℝ imaginaryValues (v k)).contMDiff.comp hZ
  set J := ∑ k, jetNorm e.toFun n fun x => Z x (v k) with hJ
  have hJ0 : 0 ≤ J := Finset.sum_nonneg fun k _ => jetNorm_nonneg _ _
  have hKu : ∀ u : PairFields e, jetNorm e.toFun n ⇑(K u) ≤
      (∑ k, c k) * J * jetNorm e.toFun n ⇑u := fun u => by
    have hsum : ⇑(K u) = ∑ k, fun x => ⟪v k, u x⟫ • Z x (v k) := funext fun x => by
      conv_lhs => rw [h, ← v.sum_repr (u x)]
      simp [map_sum, OrthonormalBasis.repr_apply_apply, Finset.sum_apply]
    rw [hsum]
    refine (jetNorm_sum_le e.isFrame n Finset.univ fun k => ?_).trans ?_
    · refine (Manifold.contMDiff_bilin
        ((ContinuousLinearMap.smulRightL ℝ imaginaryValues imaginaryValues (innerSL ℝ (v k))))
        (hv k) u.contMDiff).congr fun x => ?_
      simp [Submodule.coe_inner]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have := hc k (fun x => Z x (v k)) (hv k) (⇑u) u.contMDiff
    simp only [ContinuousLinearMap.smulRightL_apply_apply] at this
    refine this.trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hc0 k)) (jetNorm_nonneg _ _)
    exact Finset.single_le_sum (f := fun j => jetNorm e.toFun n fun x => Z x (v j))
      (fun j _ => jetNorm_nonneg _ _) (Finset.mem_univ k)
  have hsum0 : 0 ≤ ∑ k, c k := Finset.sum_nonneg fun k _ => hc0 k
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  refine (hT.denseRange_embed n).induction_on x (isClosed_le (by fun_prop) (by fun_prop))
    fun u => ?_
  rw [SolvableOperator.scaleMap_embed, SolvableOperator.norm_embed, SolvableOperator.norm_embed]
  calc ‖(hT.shiftEquiv ^ n) (K u)‖ ≤ b * ((∑ k, c k) * J * jetNorm e.toFun n ⇑u) :=
        (hge _).trans (mul_le_mul_of_nonneg_left (hKu u) hb)
    _ ≤ b * ((∑ k, c k) * J * (a * ‖(hT.shiftEquiv ^ n) u‖)) := by gcongr; exact hle u
    _ = _ := by ring

/-- **A smooth family of multiplications is a continuous path of operators on every order**, and
a bounded one where it is constant outside a bounded interval. -/
theorem exists_continuous_pointwise_lifts {Z : ℝ → M → imaginaryValues →L[ℝ] imaginaryValues}
    (hZ : IsSmoothFamily Z) {n : ℕ} (hn : 2 ≤ n) :
    ∃ L : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e), Continuous L ∧
      (∀ t (u : PairFields e), L t ((solvableOperator_extendedHessianEnd hA).embed n u) =
        (solvableOperator_extendedHessianEnd hA).embed n
          (FrameFields.mk e.isFrame (fun x => Z t x (u x))
            ((contMDiff_slice hZ t).clm_apply u.contMDiff))) ∧
      (∀ s t, Z s = Z t → L s = L t) ∧
      ∀ R, (∀ t, t ≤ -R → Z t = Z (-R)) → (∀ t, R ≤ t → Z t = Z R) → ∃ C, ∀ t, ‖L t‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_scaleMap_pointwise_le (e := e) hA hn
  let K : ℝ → End ℝ (PairFields e) := fun t =>
    { toFun := fun u => FrameFields.mk e.isFrame (fun x => Z t x (u x))
        ((contMDiff_slice hZ t).clm_apply u.contMDiff)
      map_add' := fun u v => FrameFields.ext' <| funext fun x => by simp
      map_smul' := fun c u => FrameFields.ext' <| funext fun x => by simp }
  have hK : ∀ t, IsJetBounded (K t) := fun t =>
    isJetBounded_of_pointwise (contMDiff_slice hZ t) fun u x => rfl
  set L := fun t => SolvableOperator.scaleMap ((hK t).isScaleBounded hA hn)
  have hLe : ∀ t u, L t ((solvableOperator_extendedHessianEnd hA).embed n u) =
      (solvableOperator_extendedHessianEnd hA).embed n (K t u) := fun t u =>
    SolvableOperator.scaleMap_embed _ u
  have hcongr : ∀ s t, Z s = Z t → L s = L t := fun s t hst =>
    SolvableOperator.ext_embed (hT := solvableOperator_extendedHessianEnd hA) (m := n) fun u => by
      rw [hLe, hLe]
      exact congrArg _ (FrameFields.ext' <| funext fun x => by simp [K, hst])
  have hdiff : ∀ s t, ‖L t - L s‖ ≤ C * ∑ k, jetNorm e.toFun n
      (fun x => (Z t x - Z s x) (stdOrthonormalBasis ℝ imaginaryValues k)) := fun s t => by
    have hsub := ((hK t).sub (hK s)).isScaleBounded hA hn
    have he : L t - L s = SolvableOperator.scaleMap hsub :=
      SolvableOperator.ext_embed (hT := solvableOperator_extendedHessianEnd hA) (m := n) fun u => by
        rw [sub_apply, hLe, hLe, SolvableOperator.scaleMap_embed, LinearMap.sub_apply, map_sub]
    rw [he]
    exact hC _ _ hsub ((contMDiff_slice hZ t).sub (contMDiff_slice hZ s)) fun u x => by
      simp [K]
  have hcont : Continuous L := continuous_iff_continuousAt.2 fun s => by
    have hfam : ∀ k, IsSmoothFamily fun t x =>
        (Z t x - Z s x) (stdOrthonormalBasis ℝ imaginaryValues k) := fun k =>
      (ContinuousLinearMap.apply ℝ imaginaryValues
        (stdOrthonormalBasis ℝ imaginaryValues k)).contMDiff.comp
          (hZ.sub ((contMDiff_slice hZ s).comp contMDiff_snd))
    have hg := (continuous_finsetSum Finset.univ fun k _ =>
      continuous_jetNorm e (hfam k) n).const_mul C |>.tendsto s
    have hz : jetNorm e.toFun n (fun _ : M => (0 : imaginaryValues)) = 0 := jetNorm_zero e n
    have h0 : ∀ k, jetNorm e.toFun n
        (fun x => (Z s x - Z s x) (stdOrthonormalBasis ℝ imaginaryValues k)) = 0 := fun k => by
      simp only [sub_self, zero_apply]
      exact hz
    simp only [h0, Finset.sum_const_zero, mul_zero] at hg
    exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun t => norm_nonneg _)
      (fun t => hdiff s t) hg)
  exact ⟨L, hcont, hLe, hcongr, fun R hl hr => exists_bound_of_eventually_const hcont
    (fun t ht => hcongr _ _ (hl t ht)) fun t ht => hcongr _ _ (hr t ht)⟩

end FarTopology.InstantonClosed.Cylinder

end
