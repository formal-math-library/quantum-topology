/-
Definitions and first lemmas: longer necks.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.MovedEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Line
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.One

/-!
# Longer necks: definitions and first lemmas

## Main definitions

* `FurtherProofs.InstantonKnot.LongNeck.longer X S a`: the metric for which the neck `X` is longer
  by `a`.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.isSmoothFamily_longer`: the metrics depend smoothly on
  the length.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace lateTime_pos_iff)

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear
  NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R]
  {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ}

namespace LongNeck

variable (X : LongNeck T' s T'' s' T r) (S : Slab r) (a : ℝ)

/-- **The metric for which the neck is longer by `a`.**  It is changed in the slab `S`. -/
def longer : T.Stretch :=
  X.isNeckTime.slowed (p := fun t => (S.left a).slowness (t + r))
    ((S.left a).contDiff_slowness.comp (contDiff_id.add contDiff_const))
      fun _ => (S.left a).slowness_pos _

/-- The metric on the left half. -/
theorem longer_left {x : L} (hx : x ∈ X.left.source) : (X.longer S a).toFun (X.left x) =
    (X.isNeckTime_left.slowed (S.left a).contDiff_slowness (S.left a).slowness_pos).toFun x := by
  have h := X.isNeckHalf_left
  rw [longer, MetricFrame.IsNeckTime.slowed_toFun, MetricFrame.IsNeckTime.slowed_toFun,
    h.apply_eq x (h.source_eq.subset hx), sub_add_cancel,
    h.toIsIdentification.gradientSq_eq X.isNeckTime.contMDiff X.isNeckTime_left.contMDiff
      (δ := 1) (c := -r) (one_mul 1) hx]
  filter_upwards [X.left.open_source.mem_nhds hx] with y hy
  rw [Function.comp_apply, h.apply_eq y (h.source_eq.subset hy), one_mul, sub_eq_add_neg]

/-- The metric on the right half. -/
theorem longer_right {a : ℝ} (ha : 0 ≤ a) {x : R} (hx : x ∈ X.right.source) :
    (X.longer S a).toFun (X.right x) = (X.isNeckTime_right.slowed (S.right ha).contDiff_slowness
      (S.right ha).slowness_pos).toFun x := by
  have h := X.isNeckHalf_right
  have h1 (y : R) (hy : y ∈ X.right.source) : X.time (X.right y) = r - s' y := by
    linarith [h.apply_eq y (h.source_eq.subset hy)]
  have h2 : (S.right ha).slowness (s' x) = (S.left a).slowness (2 * r - s' x) := by
    have h3 := (((S.left a).hasDerivAt (2 * r - s' x)).comp (s' x)
      ((hasDerivAt_id (s' x)).const_sub (2 * r))).const_sub (2 * r + a)
    refine congrArg (·⁻¹) (h3.deriv.trans ?_)
    ring
  rw [longer, MetricFrame.IsNeckTime.slowed_toFun, MetricFrame.IsNeckTime.slowed_toFun, h2,
    h1 x hx, h.toIsIdentification.gradientSq_eq X.isNeckTime.contMDiff
      X.isNeckTime_right.contMDiff (δ := -1) (c := r) (by norm_num) hx,
    show r - s' x + r = 2 * r - s' x by ring]
  filter_upwards [X.right.open_source.mem_nhds hx] with y hy
  rw [Function.comp_apply, h1 y hy]
  ring

/-- Off the slab the metric does not change. -/
theorem longer_eq_one {a : ℝ} (ha : 0 ≤ a) {y : M} (hy : X.time y + r ∉ Ioo S.lower S.upper) :
    (X.longer S a).toFun y = 1 :=
  MetricFrame.IsNeckTime.slowed_eq_one _ _ _ (S.slowness_eq_one ha hy)

theorem longer_zero : X.longer S 0 = 1 := by
  refine MetricFrame.Stretch.ext (funext fun y => ?_)
  refine MetricFrame.IsNeckTime.slowed_eq_one _ _ _ ?_
  rw [TimeChange.slowness, show (S.left 0).toFun = id from funext S.flow_zero, deriv_id, inv_one]

/-- **The metrics depend smoothly on the length** of the neck. -/
theorem isSmoothFamily_longer : MetricFrame.IsSmoothFamily (X.longer S) := by
  refine X.isNeckTime.isSmoothFamily_slowed (p := fun a t => (S.left a).slowness (t + r)) ?_
    (fun a => (S.left a).contDiff_slowness.comp (contDiff_id.add contDiff_const)) fun a t =>
      (S.left a).slowness_pos _
  refine ContDiff.inv ?_ fun q => ((S.left q.1).deriv_pos _).ne'
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => fderiv ℝ (S.flow q.1) (q.2 + r) :=
    ContDiff.fderiv (f := fun q t => S.flow q.1 t) (S.contDiff_flow.comp
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) (contDiff_snd.add contDiff_const)
        (by simp)
  exact h1.clm_apply contDiff_const

end LongNeck

end FurtherProofs.InstantonKnot
