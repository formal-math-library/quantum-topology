/-
Sections over near slices and over the cylinders over them.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ValueMaps
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.TimeOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.NearBundles
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Sections over near slices

Two near metric bundles over one closed manifold have the same square integrable sections.  So
sections over the two cylinders are the same paths, and terms of order zero over the slices act on
both in the same way.

## Main definitions

* `FurtherProofs.InstantonKnot.completionEquiv`: the completions of isomorphic spaces.
* `FurtherProofs.InstantonKnot.MetricBundle.IsNear.sectionEquiv`,
  `FurtherProofs.InstantonKnot.MetricBundle.IsNear.sliceChange`: smooth and square integrable
  sections over the slices.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsNear.sliceEquiv_lpEquiv`: **sections over the
  cylinders as paths.**
* `FurtherProofs.InstantonKnot.MetricBundle.IsNear.lpEquiv_symm_diracOperator`: operators over the
  cylinders.
-/

open scoped ContDiff NNReal BoundedContinuousFunction
open MeasureTheory UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- The completions of isomorphic spaces. -/
def completionEquiv {S S' : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup S']
    [NormedSpace ℝ S'] (e : S ≃L[ℝ] S') : Completion S ≃L[ℝ] Completion S' :=
  .equivOfInverse (e : S →L[ℝ] S').completion (e.symm : S' →L[ℝ] S).completion
    (fun x => by
      induction x using Completion.induction_on with
      | hp => exact isClosed_eq (by fun_prop) continuous_id
      | ih x => simp)
    fun x => by
      induction x using Completion.induction_on with
      | hp => exact isClosed_eq (by fun_prop) continuous_id
      | ih x => simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T T' : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {δ δ' : ℝ≥0}

namespace MetricBundle.IsNear

private theorem norm_mk_le (h : F.IsNear F' δ) (v : SmoothSection F) :
    ‖SmoothSection.mk F' v (h.isSmooth_iff.2 v.isSmooth)‖ ≤ (1 + δ) * ‖v‖ := by
  rw [← (SmoothSection.toLp F').norm_map, ← (SmoothSection.toLp F).norm_map v]
  refine le_of_eq_of_le (congrArg norm (Lp.ext ?_)) (h.norm_lpEquiv_le _)
  have h1 := (Measure.absolutelyContinuous_of_le_smul h.volume_le).ae_le
    (SmoothSection.coeFn_toLp v)
  exact (SmoothSection.coeFn_toLp _).trans (.trans (.of_eq (SmoothSection.coe_mk _ _))
    ((h.coeFn_lpEquiv _).trans h1).symm)

/-- **Smooth sections** over near closed manifolds are the same. -/
def sectionEquiv (h : F.IsNear F' δ) : SmoothSection F ≃L[ℝ] SmoothSection F' :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    { toFun := fun v => .mk F' v (h.isSmooth_iff.2 v.isSmooth)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v => .mk F v (h.isSmooth_iff.1 v.isSmooth)
      left_inv := fun _ => DFunLike.ext _ _ fun _ => rfl
      right_inv := fun _ => DFunLike.ext _ _ fun _ => rfl }
    (1 + δ) (1 + δ) h.norm_mk_le h.symm.norm_mk_le

/-- The square integrable sections over near closed manifolds are the same. -/
def sliceChange (h : F.IsNear F' δ) :
    Completion (SmoothSection F) ≃L[ℝ] Completion (SmoothSection F') :=
  completionEquiv h.sectionEquiv

theorem sliceChange_coe (h : F.IsNear F' δ) {v : SmoothSection F} {w : SmoothSection F'}
    (hw : ∀ x, w x = v x) : h.sliceChange v = (w : Completion (SmoothSection F')) := by
  have h1 : h.sectionEquiv v = w := DFunLike.ext _ _ fun x => (hw x).symm
  exact h1 ▸ ContinuousLinearMap.completion_apply_coe
    (h.sectionEquiv : SmoothSection F →L[ℝ] SmoothSection F') v

theorem sliceChange_sliceChange {T'' : MetricFrame I N n} {F'' : MetricBundle T'' V} {δ'' : ℝ≥0}
    (h : F.IsNear F' δ) (h' : F'.IsNear F'' δ') (h'' : F.IsNear F'' δ'')
    (x : Completion (SmoothSection F)) :
    h'.sliceChange (h.sliceChange x) = h''.sliceChange x := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih v =>
    rw [h.sliceChange_coe (v := v) (w := h.sectionEquiv v) fun _ => rfl,
      h'.sliceChange_coe (v := h.sectionEquiv v) (w := h''.sectionEquiv v) fun _ => rfl,
      h''.sliceChange_coe (v := v) (w := h''.sectionEquiv v) fun _ => rfl]

variable (h : F.IsNear F' δ) (hc : F.cylinder.IsNear F'.cylinder δ')

/-- Square integrable sections over the cylinders as functions of the time. -/
theorem sliceEquiv_lpEquiv (f : Lp V 2 T.cylinder.volume) :
    F'.sliceEquiv (hc.lpEquiv V f) = pathEquiv h.sliceChange (F.sliceEquiv f) := by
  refine ((denseRange_jetValue F.cylinder).comp denseRange_smoothJet
    F.cylinder.jetValue.continuous).induction_on f (isClosed_eq (by fun_prop) (by fun_prop))
      fun w => Lp.ext ?_
  have hw := isJet_smoothJet w
  have h1 := hc.isSmooth_iff.2 hw.isSmooth
  filter_upwards [h1.coeFn_sliceEquiv ((hc.coeFn_lpEquiv _).trans
    ((Measure.absolutelyContinuous_of_le_smul hc.volume_le).ae_le hw.fst_ae_eq)),
    hw.isSmooth.coeFn_sliceEquiv hw.fst_ae_eq, coeFn_pathEquiv h.sliceChange
      (F.sliceEquiv (F.cylinder.jetValue (F.cylinder.smoothJet w)))] with t h2 h3 h4
  refine h2.trans (Eq.trans ?_ ((congrArg _ h3).symm.trans h4.symm))
  exact (h.sliceChange_coe fun _ => rfl).symm

/-- Terms of order zero over the cylinders which correspond to each other. -/
theorem sliceTerm_lpEquiv
    {b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    {b' : ℝ →ᵇ Completion (SmoothSection F') →L[ℝ] Completion (SmoothSection F')}
    (hb : ∀ t, b' t = h.sliceChange.arrowCongr h.sliceChange (b t)) (f : Lp V 2 T.cylinder.volume) :
    F'.sliceTerm b' (hc.lpEquiv V f) = hc.lpEquiv V (F.sliceTerm b f) := by
  refine F'.sliceEquiv.injective (Lp.ext ?_)
  have h1 := F'.coeFn_sliceEquiv_sliceTerm b' (hc.lpEquiv V f)
  rw [h.sliceEquiv_lpEquiv hc] at h1 ⊢
  filter_upwards [h1, coeFn_pathEquiv h.sliceChange (F.sliceEquiv f),
    coeFn_pathEquiv h.sliceChange (F.sliceEquiv (F.sliceTerm b f)),
    F.coeFn_sliceEquiv_sliceTerm b f] with t h4 h5 h6 h7
  rw [h4, h5, h6, h7, hb]
  exact congrArg (fun x => h.sliceChange (b t x)) (h.sliceChange.symm_apply_apply _)

variable {V' W : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {G : MetricBundle T.cylinder V'}
  {G' : MetricBundle T'.cylinder V'} {δ'' : ℝ≥0} (hG : G.IsNear G' δ'')

include hc in
/-- **Operators over the cylinders** which correspond to each other. -/
theorem lpEquiv_symm_diracOperator (γ : Fin (n + 1) → V' →L[ℝ] W) (L : V' →L[ℝ] V) (L' : V →L[ℝ] W)
    {b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    {b' : ℝ →ᵇ Completion (SmoothSection F') →L[ℝ] Completion (SmoothSection F')}
    (hb : ∀ t, b' t = h.sliceChange.arrowCongr h.sliceChange (b t)) (J : G.jets) :
    (hG.lpEquiv W).symm (G'.diracOperator γ (L'.compLpL 2 _ ∘L F'.sliceTerm b' ∘L L.compLpL 2 _)
      (hG.jetEquiv J)) = (hG.lpEquiv W).symm (G'.diracOperator γ 0 (hG.jetEquiv J)) +
        L'.compLpL 2 _ (F.sliceTerm b (L.compLpL 2 _ (G.jetValue J))) := by
  rw [diracOperator_eq_add, map_add]
  refine congrArg _ ((ContinuousLinearEquiv.symm_apply_eq _).2 ?_)
  have h1 : L.compLpL 2 _ (G'.jetValue (hG.jetEquiv J)) =
      hc.lpEquiv V (L.compLpL 2 _ (G.jetValue J)) :=
    (congrArg _ (hG.jetValue_jetEquiv J)).trans (compLpL_lpEquiv hG hc L _)
  have h2 := (congrArg (F'.sliceTerm b') h1).trans (h.sliceTerm_lpEquiv hc hb _)
  exact (congrArg (L'.compLpL 2 _) h2).trans (compLpL_lpEquiv hc hG L' _)

end MetricBundle.IsNear

end FurtherProofs.InstantonKnot
