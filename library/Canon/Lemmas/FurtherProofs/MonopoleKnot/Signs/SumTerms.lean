/-
Terms of order zero on a sum of two bundles over a closed manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.OrderZero
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SliceHessian
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.TimeOperator
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SumPieces

/-!
# Sums of bundles and slices

A square integrable section of a sum of two bundles over a closed manifold is a pair of sections.
Terms of order zero which act on both parts do so over the cylinder, too.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.prodSlice`: sections of a sum as pairs.
* `FurtherProofs.InstantonKnot.MetricBundle.prodTerm`: terms which act on both parts.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.lpProd_sliceTerm`: these terms over the cylinder.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter Manifold MeasureTheory UniformSpace WithLp

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {F : MetricBundle T V} {F' : MetricBundle T V'} {L : V →L[ℝ] V'}

/-- Parallel maps act on the smooth sections over a closed manifold. -/
def IsParallel.mapSections (hL : IsParallel F F' L.toLinearMap) :
    SmoothSection F →L[ℝ] SmoothSection F' :=
  LinearMap.mkContinuous
    { toFun := fun u => .mk F' (fun x => L (u x)) (hL.isSmooth u.isSmooth)
      map_add' := fun u v => DFunLike.ext _ _ fun x => map_add L (u x) (v x)
      map_smul' := fun c u => DFunLike.ext _ _ fun x => map_smul L c (u x) } ‖L‖ fun u => by
    rw [← (SmoothSection.toLp F').norm_map, ← (SmoothSection.toLp F).norm_map u]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(SmoothSection.mk F' _ (hL.isSmooth u.isSmooth)).coeFn_toLp, u.coeFn_toLp]
      with x h1 h2
    rw [h2]
    exact (congrArg norm h1).trans_le (L.le_opNorm _)

/-- Parallel maps act on a square integrable section over the cylinder at each time. -/
theorem IsParallel.coeFn_sliceEquiv_compLpL (hL : IsParallel F F' L.toLinearMap)
    (f : Lp V 2 T.cylinder.volume) : F'.sliceEquiv (L.compLpL 2 T.cylinder.volume f) =ᵐ[volume]
      fun t => hL.mapSections.completion (F.sliceEquiv f t) := by
  have h : F'.sliceEquiv (L.compLpL 2 T.cylinder.volume f) =
      hL.mapSections.completion.compLpL 2 volume (F.sliceEquiv f) := by
    refine (F.cylinder.denseRange_jetValue.comp F.cylinder.denseRange_smoothJet
      F.cylinder.jetValue.continuous).induction_on f (isClosed_eq (by fun_prop) (by fun_prop))
        fun w => Lp.ext ?_
    have hw := MetricBundle.isJet_smoothJet w
    set q := F.cylinder.jetValue (F.cylinder.smoothJet w)
    have hq : q =ᵐ[T.cylinder.volume] w.1 := hw.fst_ae_eq
    have hq' : L.compLpL 2 T.cylinder.volume q =ᵐ[T.cylinder.volume] fun p => L (w.1 p) := by
      filter_upwards [L.coeFn_compLpL (p := 2) q, hq] with x h1 h2
      rw [h1, h2]
    filter_upwards [(hL.cylinder.isSmooth hw.isSmooth).coeFn_sliceEquiv hq',
      hL.mapSections.completion.coeFn_compLpL (p := 2) (F.sliceEquiv q),
      hw.isSmooth.coeFn_sliceEquiv hq] with t h2 h3 h4
    have h5 := hL.mapSections.completion_apply_coe (hw.isSmooth.path t)
    exact h2.trans (Eq.trans h5.symm (h3.trans (congrArg _ h4)).symm)
  rw [h]
  exact hL.mapSections.completion.coeFn_compLpL _

variable (F F') in
/-- Square integrable sections of a sum over a slice are pairs of such sections. -/
def MetricBundle.prodSlice : Completion (SmoothSection (F.prod F')) ≃L[ℝ]
    Completion (SmoothSection F) × Completion (SmoothSection F') :=
  .equivOfInverse
    ((isParallel_fstL (F := F) (F' := F')).mapSections.completion.prod
      (isParallel_sndL (F := F) (F' := F')).mapSections.completion)
    ((isParallel_lpInl (F := F) (F' := F')).mapSections.completion.coprod
      (isParallel_lpInr (F := F) (F' := F')).mapSections.completion)
    (fun x => by
      induction x using Completion.induction_on with
      | hp => exact isClosed_eq (by fun_prop) continuous_id
      | ih u =>
        simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coprod_apply,
          ContinuousLinearMap.completion_apply_coe, ← Completion.coe_add]
        exact congrArg _ (DFunLike.ext _ _ fun x => lpInl_add_lpInr (u x))) fun ⟨x, y⟩ => by
      induction x, y using Completion.induction_on₂ with
      | hp => exact isClosed_eq (by fun_prop) continuous_id
      | ih u v =>
        simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coprod_apply,
          ContinuousLinearMap.completion_apply_coe, ← Completion.coe_add]
        exact Prod.ext
          (congrArg Completion.coe' (DFunLike.ext _ _ fun x => add_zero (u x)))
          (congrArg Completion.coe' (DFunLike.ext _ _ fun x => zero_add (v x)))

variable (F F') in
/-- Terms of order zero which act on both parts of a sum. -/
def MetricBundle.prodTerm : (Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) ×
    (Completion (SmoothSection F') →L[ℝ] Completion (SmoothSection F')) →L[ℝ]
      Completion (SmoothSection (F.prod F')) →L[ℝ] Completion (SmoothSection (F.prod F')) :=
  ((prodSlice F F').symm.arrowCongr (prodSlice F F').symm : _ →L[ℝ] _) ∘L
    ContinuousLinearMap.prodMapL ℝ _ _ _ _

variable {b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {b' : ℝ →ᵇ Completion (SmoothSection F') →L[ℝ] Completion (SmoothSection F')}
  {c : ℝ →ᵇ Completion (SmoothSection (F.prod F')) →L[ℝ] Completion (SmoothSection (F.prod F'))}

/-- The same terms over the cylinder. -/
theorem MetricBundle.lpProd_sliceTerm (h : ∀ t, c t = prodTerm F F' (b t, b' t))
    (f : Lp (WithLp 2 (V × V')) 2 T.cylinder.volume) :
    lpProd V V' T.cylinder.volume ((F.prod F').sliceTerm c f) =
      (F.sliceTerm b).prodMap (F'.sliceTerm b') (lpProd V V' T.cylinder.volume f) := by
  have h0 (t) (x) : prodSlice F F' (c t x) = (b t).prodMap (b' t) (prodSlice F F' x) :=
    (congrArg (fun a => prodSlice F F' (a x)) (h t)).trans ((prodSlice F F').apply_symm_apply _)
  refine Prod.ext (F.sliceEquiv.injective (Lp.ext ?_)) (F'.sliceEquiv.injective (Lp.ext ?_))
  · filter_upwards [(isParallel_fstL (F := F) (F' := F')).coeFn_sliceEquiv_compLpL
        ((F.prod F').sliceTerm c f),
      (isParallel_fstL (F := F) (F' := F')).coeFn_sliceEquiv_compLpL f,
      MetricBundle.coeFn_sliceEquiv_sliceTerm c f,
      MetricBundle.coeFn_sliceEquiv_sliceTerm b (lpProd V V' T.cylinder.volume f).1]
      with t h1 h2 h3 h4
    refine h1.trans (Eq.trans ?_ h4.symm)
    rw [h3]
    exact (congrArg Prod.fst (h0 t _)).trans (congrArg (b t) h2.symm)
  · filter_upwards [(isParallel_sndL (F := F) (F' := F')).coeFn_sliceEquiv_compLpL
        ((F.prod F').sliceTerm c f),
      (isParallel_sndL (F := F) (F' := F')).coeFn_sliceEquiv_compLpL f,
      MetricBundle.coeFn_sliceEquiv_sliceTerm c f,
      MetricBundle.coeFn_sliceEquiv_sliceTerm b' (lpProd V V' T.cylinder.volume f).2]
      with t h1 h2 h3 h4
    refine h1.trans (Eq.trans ?_ h4.symm)
    rw [h3]
    exact (congrArg Prod.snd (h0 t _)).trans (congrArg (b' t) h2.symm)

variable (b b') in
/-- Paths of terms act on both parts of a sum. -/
theorem MetricBundle.exists_prodTerm : ∃ c : ℝ →ᵇ Completion (SmoothSection (F.prod F')) →L[ℝ]
    Completion (SmoothSection (F.prod F')), ∀ t, c t = prodTerm F F' (b t, b' t) :=
  ⟨.ofNormedAddCommGroup (fun t => prodTerm F F' (b t, b' t))
    ((prodTerm F F').continuous.comp (b.continuous.prodMk b'.continuous))
    (‖prodTerm F F'‖ * max ‖b‖ ‖b'‖) fun t => (prodTerm F F').le_of_opNorm_le_of_le le_rfl
      (max_le_max (b.norm_coe_le_norm t) (b'.norm_coe_le_norm t)), fun _ => rfl⟩

end FurtherProofs.InstantonKnot
