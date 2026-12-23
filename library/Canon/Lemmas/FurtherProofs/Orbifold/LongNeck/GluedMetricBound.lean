/-
The constants of the estimates near glued connections over orbifolds for other metrics.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Field
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Edge
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.GluedBounds
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.MetricBound
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.BoundedSection

/-!
# Constants of the estimates on orbifolds with long necks for other metrics

Let the metric of an orbifold with a long neck be changed on both halves, but not on the neck.  Then
the constants of the estimates near a glued connection for the new metric only depend on those on
the halves.

## Main results

* `FurtherProofs.Orbifold.LongNeck.isJetField`: fields of linear maps.
* `FurtherProofs.Orbifold.LongNeck.isMetricBound_glue`: the constants.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.InstantonKnot (contDiff_edge edge edge_eq_one edge_eq_zero neckSlope)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

open MetricBundle OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I' L] [I'.Boundaryless] {E'' : Type*}
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I'' R] [I''.Boundaryless]

section Fields

variable {n : ℕ} {T T₁ T₂ : MetricFrame I M n} {T' T₁' T₂' : MetricFrame I' L n}
  {T'' T₁'' T₂'' : MetricFrame I'' R n} {s : L → ℝ} {s' : R → ℝ} {r : ℝ}
  {X : LongNeck T' s T'' s' T r}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T₁ V} {F' : MetricBundle T₁' V} {F'' : MetricBundle T₁'' V}
  {F₂ : MetricBundle T₂ W} {F₂' : MetricBundle T₂' W} {F₂'' : MetricBundle T₂'' W}
  {Y : M → V →L[ℝ] W} {Y' : L → V →L[ℝ] W} {Y'' : R → V →L[ℝ] W} {C : ℝ≥0}

omit [I''.Boundaryless] in
/-- A smooth section agrees near a point of the left half with one over the left half. -/
private theorem exists_isSmooth_left (X : LongNeck T' s T'' s' T r)
    (hF : F'.IsIdentification F X.left) {u : M → V} (hu : F.IsSmooth u) {y : M}
    (hy : X.time y ≤ 0) : ∃ u', F'.IsSmooth u' ∧ u' =ᶠ[𝓝 (X.left.symm y)] u ∘ X.left := by
  have hr := X.pos
  have hs := X.isNeckTime_left.contMDiff
  obtain ⟨-, h1⟩ := X.apply_left_symm (y := y) (by linarith)
  refine ⟨fun x => edge (1 / 2) (s x / r - 1) • (u ∘ X.left) x, isSmooth_iff.2 fun x => ?_, ?_⟩
  · rcases lt_or_ge (s x) (2 * r) with hx | hx
    · have h2 : IsSmoothFunction I' fun x => edge (1 / 2) (s x / r - 1) :=
        (contDiff_edge _).comp_contMDiff (((contDiff_id.div_const r).sub
          contDiff_const).comp_contMDiff hs)
      exact .smul (h2.isSmoothFunctionAt x) ((hF.isSmoothAt_comp_iff (by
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

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L]

omit [I''.Boundaryless] in
/-- The bound for a field of linear maps on the left half. -/
private theorem norm_gradient_left_le (hF : F'.IsIdentification F X.left)
    (hF₂ : F₂'.IsIdentification F₂ X.left) (hY : IsJetField F' F₂' Y' C)
    (h : ∀ x, s x < 2 * r → Y (X.left x) = Y' x) {u : M → V} (hu : F.IsSmooth u) {y : M}
    (hy : X.time y ≤ 0) :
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
  have h8 := hF₂.gradient_comp h4 (f := fun x => Y x (u x)) (h5.symm ▸ h7.isDiffAt)
  have h9 := hF.gradient_comp h4 (hu.isDiffAt (X.left (X.left.symm y)))
  have h10 := hY.norm_gradient_le (X.left.symm y) hu'
  rw [h5] at h8 h9
  rw [← h8, gradient_congr h6, ← h9, ← gradient_congr h1]
  exact h10.trans_eq (by rw [h1.self_of_nhds.trans (congrArg u h5)])

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

omit [I''.Boundaryless] in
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

variable [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R] [BorelSpace R] [T2Space M]

/-- **Fields of linear maps on an orbifold with a long neck** which keep smooth sections act on
sections of class `L²_1` if they do so on both halves. -/
theorem isJetField (hF' : F'.IsIdentification F X.left) (hF₂' : F₂'.IsIdentification F₂ X.left)
    (hF'' : F''.IsIdentification F X.right) (hF₂'' : F₂''.IsIdentification F₂ X.right)
    (hY' : IsJetField F' F₂' Y' C) (hY'' : IsJetField F'' F₂'' Y'' C)
    (h' : ∀ x, s x < 2 * r → Y (X.left x) = Y' x)
    (h'' : ∀ x, s' x < 2 * r → Y (X.right x) = Y'' x)
    (hY : ∀ u, F.cover.IsSmooth u → F₂.cover.IsSmooth fun y => Y (proj y) (u y)) :
    IsJetField F F₂ Y C := by
  have key {u : M → V} (hu : F.IsSmooth u) (y : M) :
      ‖F₂.gradient (fun x => Y x (u x)) y‖ ≤ C * (‖F.gradient u y‖ + ‖u y‖) :=
    (le_total (X.time y) 0).elim (norm_gradient_left_le hF' hF₂' hY' h' hu) fun hy =>
      norm_gradient_left_le (X := X.swap) hF'' hF₂'' hY'' h'' hu (neg_nonpos.2 hy)
  refine ⟨Measure.le_iff.2 fun S hS => ?_, hY'.one_le, fun {u} => hY u, fun y => ?_,
    fun {u} y hu => ?_⟩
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
  · have h2 : IsClosed {y | ‖F₂.cover.gradient (fun z => Y (proj z) (u z)) y‖ ≤
        C * (‖F.cover.gradient u y‖ + ‖u y‖)} :=
      isClosed_le (InstantonKnot.MetricBundle.isSmooth_gradient (hY u hu)).continuous_norm
        (continuous_const.mul ((InstantonKnot.MetricBundle.isSmooth_gradient
          hu).continuous_norm.add hu.continuous_norm))
    refine h2.closure_subset_iff.2 (fun z hz => ?_) (dense_regular y)
    obtain ⟨w, hw, hwz⟩ := exists_comp_proj_eventuallyEq hz hu
    have h3 := key hw (proj z)
    have h4 : F₂.gradient (fun x => Y x (w x)) (proj z) =
        F₂.cover.gradient (fun y => Y (proj y) (w (proj y))) z :=
      congrFun (IsSmooth.gradient_comp_proj (w := fun x => Y x (w x)) (hY _ hw)) z
    have h5 : F.gradient w (proj z) = F.cover.gradient (w ∘ proj) z :=
      congrFun hw.gradient_comp_proj z
    have h6 : (fun y => Y (proj y) (w (proj y))) =ᶠ[𝓝 z] fun y => Y (proj y) (u y) :=
      hwz.mono fun y hy => congrArg (Y (proj y)) hy
    rw [h4, h5, InstantonKnot.MetricBundle.gradient_congr h6,
      InstantonKnot.MetricBundle.gradient_congr hwz] at h3
    exact h3.trans_eq (by rw [← hwz.self_of_nhds, Function.comp_apply])

end Fields

variable {T : MetricFrame I M 4} {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4} {s : L → ℝ}
  {s' : R → ℝ} {r : ℝ} {G : T.Stretch} {G' : T'.Stretch} {G'' : T''.Stretch}
  {X : LongNeck T' s T'' s' T r} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {a : L → FormSpace} {b : R → FormSpace} {ε : ℝ} {K : ℝ≥0}

omit [I''.Boundaryless] in
/-- The change of the components on the left half. -/
private theorem componentMap_left (h : X.IsHalfMetric G G') (x : L) (hx : s x < 2 * r) :
    G.componentMap ℍ[ℝ] (X.left x) = G'.componentMap ℍ[ℝ] x ∧
      G.inv.componentMap ℍ[ℝ] (X.left x) = G'.inv.componentMap ℍ[ℝ] x := by
  have h1 := h.apply_eq hx
  have h2 : G.inv.toFun (X.left x) = G'.inv.toFun x := congrArg (·⁻¹) h1
  simp only [MetricFrame.Stretch.componentMap, h1, h2, and_self]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L] [T2Space L]
  [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R] [BorelSpace R] [T2Space R]

/-- **The constants of the estimates at the glued connection** for metrics which are changed on the
halves do not depend on the length of the neck. -/
theorem isMetricBound_glue (h' : X.IsHalfMetric G G') (h'' : X.swap.IsHalfMetric G G'')
    (hF' : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (hF'' : F''.toMetricBundle.IsIdentification F.toMetricBundle X.right)
    (ha : F'.IsConnection a) (hb : F''.IsConnection b) (hK' : F'.IsMetricBound G' a K)
    (hK'' : F''.IsMetricBound G'' b K)
    (hab : ∀ y, |X.time y| ≤ r / 2 → ‖b (X.right.symm y) - a (X.left.symm y)‖ ≤ ε)
    (hε : ε ∈ Icc 0 1) (hr : neckSlope + 3 < r)
    (hsmall : 4 * (K * (neckSlope / (r - 2) + 2 * ε)) ≤ 1) :
    F.IsMetricBound G (X.glue a b) (neckBound K) := by
  obtain ⟨h1, h2, h3⟩ := isSliceBound_glue h' h'' hF' hF'' ha hb hK'.isSliceBound hK''.isSliceBound
    hK'.hasGap hK''.hasGap hK'.isSobolevPiece hK''.isSobolevPiece hab hε hr hsmall
  have h4 : K ≤ neckBound K := by
    rw [neckBound, add_assoc]
    exact (le_mul_of_one_le_left' (by norm_num)).trans le_self_add
  have h5 := (hF'.stretch (G := G) (G' := G') fun x hx => h'.apply_eq (by
    rwa [X.isNeckHalf_left.source_eq] at hx)).forms
  have h6 := (hF''.stretch (G := G) (G' := G'') fun x hx => h''.apply_eq (by
    rwa [X.isNeckHalf_right.source_eq] at hx)).forms
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine ⟨h1, h2, h3, (isJetField hF'.forms h5 hF''.forms h6 hK'.isJetField hK''.isJetField
    (fun x hx => (componentMap_left h' x hx).1)
      (fun x hx => (componentMap_left (X := X.swap) h'' x hx).1) fun u hu => ?_).mono h4,
    (isJetField h5 hF'.forms h6 hF''.forms hK'.isJetField_inv hK''.isJetField_inv
      (fun x hx => (componentMap_left h' x hx).2)
        (fun x hx => (componentMap_left (X := X.swap) h'' x hx).2) fun u hu => ?_).mono h4⟩
  · have h7 : (fun y => G.componentMap ℍ[ℝ] (proj y) (u y)) = G.cover.components u :=
      funext (G.cover.componentMap_apply u)
    rw [h7]
    exact (F.cover.isSmooth_components G.cover).2 hu
  · have h7 : (fun y => G.inv.componentMap ℍ[ℝ] (proj y) (u y)) = G.cover.inv.components u :=
      funext (G.cover.inv.componentMap_apply u)
    rw [h7]
    refine (F.cover.isSmooth_components G.cover).1 ?_
    rwa [G.cover.components_components_inv]

end FurtherProofs.Orbifold.LongNeck
