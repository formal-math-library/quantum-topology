/-
Jets of fields on a glued manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Edge
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.OtherMetric
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.BoundedSection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.JetMap

/-!
# Jets of fields on a glued manifold

Fields of linear maps on a manifold with a long neck act on sections of class `L²_1` if they do so
on both halves.

* `FurtherProofs.InstantonKnot.LongNeck.isJetField`: the action on the glued manifold.
-/

open scoped ContDiff ENNReal NNReal Topology
open Set MeasureTheory

namespace FurtherProofs.InstantonKnot.LongNeck

open MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R]

section Fields

variable {n : ℕ} {T T₁ T₂ : MetricFrame I M n} {T' T₁' T₂' : MetricFrame I' L n}
  {T'' T₁'' T₂'' : MetricFrame I'' R n} {s : L → ℝ} {s' : R → ℝ} {r : ℝ}
  {X : LongNeck T' s T'' s' T r}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T₁ V} {F' : MetricBundle T₁' V} {F'' : MetricBundle T₁'' V}
  {F₂ : MetricBundle T₂ W} {F₂' : MetricBundle T₂' W} {F₂'' : MetricBundle T₂'' W}
  {Y : M → V →L[ℝ] W} {Y' : L → V →L[ℝ] W} {Y'' : R → V →L[ℝ] W} {C : ℝ≥0}

/-- A smooth section agrees near a point of the left half with one over the left half. -/
private theorem exists_isSmooth_left (X : LongNeck T' s T'' s' T r)
    (hF : F'.IsIdentification F X.left) {u : M → V} (hu : F.IsSmooth u) {y : M}
    (hy : X.time y ≤ 0) : ∃ u', F'.IsSmooth u' ∧ u' =ᶠ[𝓝 (X.left.symm y)] u ∘ X.left := by
  have hr := X.pos
  have hs := X.isNeckTime_left.contMDiff
  obtain ⟨-, h1⟩ := X.apply_left_symm (y := y) (by linarith)
  refine ⟨fun x => edge (1 / 2) (s x / r - 1) • (u ∘ X.left) x, isSmooth_iff.2 fun x => ?_, ?_⟩
  · rcases lt_or_ge (s x) (2 * r) with hx | hx
    · exact .smul (((contDiff_edge _).comp_contMDiff (((contDiff_id.div_const r).sub
        contDiff_const).comp_contMDiff hs)).contMDiffAt) ((hF.isSmoothAt_comp_iff (by
          rwa [X.isNeckHalf_left.source_eq])).2 (hu.isSmoothAt _))
    · refine (isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const hs.continuous).mem_nhds
        (show 7 / 4 * r < s x by linarith)] with z hz
      rw [edge_eq_zero, zero_smul]
      · rfl
      · rw [le_sub_iff_add_le, le_div_iff₀ hr]
        linarith [show 7 / 4 * r < s z from hz]
  · filter_upwards [(isOpen_lt hs.continuous continuous_const).mem_nhds
      (show s (X.left.symm y) < 5 / 4 * r by linarith)] with x hx
    rw [edge_eq_one, one_smul]
    rw [sub_le_iff_le_add, div_le_iff₀ hr]
    linarith [show s x < 5 / 4 * r from hx]

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L]
  [BorelSpace L]

/-- Fields of linear maps on the left half. -/
private theorem isSmoothAt_left (hF : F'.IsIdentification F X.left)
    (hF₂ : F₂'.IsIdentification F₂ X.left) (hY : IsJetField F' F₂' Y' C)
    (h : ∀ x, s x < 2 * r → Y (X.left x) = Y' x) {u : M → V} (hu : F.IsSmooth u) {y : M}
    (hy : X.time y ≤ 0) : F₂.IsSmoothAt (fun x => Y x (u x)) y ∧
      ‖F₂.gradient (fun x => Y x (u x)) y‖ ≤ C * (‖F.gradient u y‖ + ‖u y‖) := by
  obtain ⟨u', hu', h1⟩ := exists_isSmooth_left X hF hu hy
  obtain ⟨h2, h3⟩ := X.apply_left_symm (y := y) (by linarith [X.pos])
  have h4 := X.left.map_target h2
  have h5 := X.left.right_inv h2
  have h6 : (fun x => Y x (u x)) ∘ X.left =ᶠ[𝓝 (X.left.symm y)] fun x => Y' x (u' x) := by
    filter_upwards [h1, X.left.open_source.mem_nhds h4] with x hx hx'
    rw [X.isNeckHalf_left.source_eq] at hx'
    rw [Function.comp_apply, h x hx', hx]
    rfl
  have h7 : F₂.IsSmoothAt (fun x => Y x (u x)) y := by
    rw [← h5, ← hF₂.isSmoothAt_comp_iff h4]
    exact ((hY.isSmooth hu').isSmoothAt _).congr_of_eventuallyEq h6
  refine ⟨h7, ?_⟩
  have h8 := hF₂.gradient_comp h4 (f := fun x => Y x (u x)) (h5.symm ▸ h7.isDiffAt)
  have h9 := hF.gradient_comp h4 (hu.isDiffAt (X.left (X.left.symm y)))
  have h10 := hY.norm_gradient_le (X.left.symm y) hu'
  rw [h5] at h8 h9
  rw [← h8, gradient_congr h6, ← h9, ← gradient_congr h1]
  exact h10.trans_eq (by rw [h1.self_of_nhds.trans (congrArg u h5)])

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I' L] [SigmaCompactSpace L]

/-- The volumes on the left half. -/
private theorem volume_left_le (hF : T₁'.IsIdentification T₁ X.left)
    (hF₂ : T₂'.IsIdentification T₂ X.left) (h : T₂'.volume ≤ (C : ℝ≥0∞) • T₁'.volume) {S : Set M}
    (hS : S ⊆ {y | X.time y ≤ 0}) (hm : MeasurableSet S) :
    T₂.volume S ≤ C * T₁.volume S := by
  have h1 : S ⊆ X.left.target := by
    rw [X.isNeckHalf_left.target_eq]
    exact fun y hy => (hS hy : X.time y ≤ 0).trans_lt X.pos
  rw [← Measure.restrict_eq_self T₁.volume h1, ← Measure.restrict_eq_self T₂.volume h1,
    ← hF.map_restrict, ← hF₂.map_restrict, Measure.map_apply_of_aemeasurable hF.aemeasurable hm,
    Measure.map_apply_of_aemeasurable hF₂.aemeasurable hm]
  exact (Measure.restrict_mono_measure h _ _).trans_eq (by rw [Measure.restrict_smul]; rfl)

variable [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I'' R] [SigmaCompactSpace R]

/-- **Fields of linear maps on a manifold with a long neck** act on sections of class `L²_1` if they
do so on both halves. -/
theorem isJetField (hF' : F'.IsIdentification F X.left) (hF₂' : F₂'.IsIdentification F₂ X.left)
    (hF'' : F''.IsIdentification F X.right) (hF₂'' : F₂''.IsIdentification F₂ X.right)
    (hY' : IsJetField F' F₂' Y' C) (hY'' : IsJetField F'' F₂'' Y'' C)
    (h' : ∀ x, s x < 2 * r → Y (X.left x) = Y' x)
    (h'' : ∀ x, s' x < 2 * r → Y (X.right x) = Y'' x) : IsJetField F F₂ Y C := by
  have key {u : M → V} (hu : F.IsSmooth u) (y : M) : F₂.IsSmoothAt (fun x => Y x (u x)) y ∧
      ‖F₂.gradient (fun x => Y x (u x)) y‖ ≤ C * (‖F.gradient u y‖ + ‖u y‖) :=
    (le_total (X.time y) 0).elim (isSmoothAt_left hF' hF₂' hY' h' hu) fun hy =>
      isSmoothAt_left (X := X.swap) hF'' hF₂'' hY'' h'' hu (neg_nonpos.2 hy)
  refine ⟨Measure.le_iff.2 fun S hS => ?_, hY'.one_le, fun hu => isSmooth_iff.2 fun y =>
    (key hu y).1, fun y => ?_, fun y hu => (key hu y).2⟩
  · have hm : MeasurableSet {y | X.time y ≤ 0} :=
      (isClosed_le X.isNeckTime.contMDiff.continuous continuous_const).measurableSet
    rw [← measure_inter_add_sdiff S hm, Measure.smul_apply, ← measure_inter_add_sdiff S hm,
      smul_eq_mul, mul_add]
    refine add_le_add (volume_left_le hF'.toIsIdentification hF₂'.toIsIdentification hY'.volume_le
      inter_subset_right (hS.inter hm)) (volume_left_le (X := X.swap) hF''.toIsIdentification
        hF₂''.toIsIdentification hY''.volume_le (fun y hy => ?_) (hS.diff hm))
    exact neg_nonpos.2 (le_of_not_ge (show ¬X.time y ≤ 0 from hy.2))
  · rcases le_total (X.time y) 0 with hy | hy
    · obtain ⟨h1, h2⟩ := X.apply_left_symm (y := y) (by linarith [X.pos])
      rw [← X.left.right_inv h1, h' _ (by linarith [X.pos])]
      exact hY'.norm_le _
    · obtain ⟨h1, h2⟩ := X.swap.apply_left_symm (y := y) (by
        rw [swap_time]
        linarith [X.pos])
      rw [swap_time] at h2
      rw [← X.swap.left.right_inv h1]
      refine (congrArg norm (h'' _ (by linarith [X.pos]))).trans_le (hY''.norm_le _)

end Fields

end FurtherProofs.InstantonKnot.LongNeck
