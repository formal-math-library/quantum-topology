/-
Functions of the slices of a neck as sections over the fields.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SliceCondition
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.FieldSections
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.SliceDerivative
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.Equivariant

/-!
# Functions of the slices as sections

On a neck of a four-manifold the slice of a field at one time depends continuously on the field, for
fields of class `L²_1` and slices in `L²`.  So a function of the pairs on the slice which gauge
transformations multiply by a character is a section over the fields on the four-manifold.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.isSection_slice`: functions of slices are sections.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Neck

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} (N : S.Neck)

/-- Gauge transformations on the slices of a neck. -/
theorem comp_mem_gaugeGroup {g : M → ℂ} (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (hg1 : ∀ x, ‖g x‖ = 1)
    {t : ℝ} (ht : t ∈ N.times) : (fun y => g (N.map (t, y))) ∈ gaugeGroup N.datum.Slice :=
  ⟨fun z => (hg _).comp z ((N.isIdentification_plus.toIsIdentification.contMDiffAt
    (N.source_map ▸ ⟨ht, trivial⟩ : (t, z) ∈ N.map.source)).comp z
      (contMDiffAt_const.prodMk contMDiffAt_id)), fun _ => hg1 _⟩

/-- The slices of a field are not larger than the field. -/
theorem norm_toSection_slice_le (v : M → PairSpace) (t : ℝ) (y : N.datum.Slice) :
    ‖N.datum.toSection (0, N.slice v t) y‖ ≤ ‖v (N.map (t, y))‖ := by
  refine ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_).trans_eq
    ((congrArg norm ((N.datum.slicePair_pathEquiv (N.time v) (N.slice v) (t, y)).symm.trans
      (congrArg slicePair (N.toPath_time_slice v (t, y))))).trans (slicePair.norm_map _))
  simp only [SliceDatum.toSection, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
    Pi.zero_apply, norm_zero, zero_pow two_ne_zero, zero_add, add_le_add_iff_right,
    le_add_iff_nonneg_left]
  positivity

theorem toSection_slice_add (v w : M → PairSpace) (t : ℝ) :
    N.datum.toSection (0, N.slice (v + w) t) =
      N.datum.toSection (0, N.slice v t) + N.datum.toSection (0, N.slice w t) :=
  (congrArg N.datum.toSection (Prod.ext (add_zero _).symm (N.slice_add v w t))).trans
    (N.datum.toSection_add _ _)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- **Equivariant functions of the slices** are sections. -/
theorem isSection_slice {χ : (N.datum.Slice → ℂ) → ℂ} {f : MonopoleFloer.Field N.datum.Slice → ℂ}
    (hf : N.datum.IsEquivariantFunction χ f) {t : ℝ} (ht : t ∈ N.times) :
    S.IsSection (fun g => χ fun y => g (N.map (t, y))) fun v => f (N.slice v t) := by
  obtain ⟨P, hP, hPv⟩ := N.exists_trace (singleton_subset_iff.2 ht)
  obtain ⟨c, hc, hcf⟩ := hf.exists_contDiff
  have hv {v : M → PairSpace} (hv : S.theory.IsField v) := isSmoothField_slice hv.1 ht
  refine ⟨fun {v g} h hg hg1 => ?_, fun {v} h => ?_, N.map '' ({t} ×ˢ univ),
    (isCompact_singleton.prod isCompact_univ).image_of_continuousOn (N.map.continuousOn.mono
      fun p hp => N.source_map ▸ ⟨hp.1 ▸ ht, trivial⟩), fun v h ε hε => ?_⟩
  · rw [slice_gauge hg ht, hf.apply_gaugeField (hv h) (N.comp_mem_gaugeGroup hg hg1 ht)]
  · obtain ⟨a, ha⟩ := hPv v h.1
    refine ⟨fun J => c (a ⟨t, rfl⟩ + P J ⟨t, rfl⟩), hc.comp (contDiff_const.add
      ((ContinuousMap.evalCLM ℝ (⟨t, rfl⟩ : ({t} : Set ℝ)) ∘L P).contDiff)), fun J w hJ =>
        hcf _ (isSmoothField_slice (h.1.add hJ.isSmooth) ht) _ ?_⟩
    filter_upwards [Lp.coeFn_add (a ⟨t, rfl⟩) (P J ⟨t, rfl⟩), ha ⟨t, rfl⟩, hP J w hJ ⟨t, rfl⟩]
      with y h1 h2 h3
    exact h1.trans ((congrArg₂ (· + ·) h2 h3).trans (congrFun (N.toSection_slice_add v w t) y).symm)
  · obtain ⟨a, ha⟩ := hPv v h.1
    obtain ⟨η, hη, h1⟩ :=
      Metric.continuousAt_iff.1 (hc.continuous.continuousAt (x := a ⟨t, rfl⟩)) ε hε
    set r : ℝ := (measureUnivNNReal N.datum.metric.volume : ℝ) ^ ((2 : ENNReal).toReal⁻¹)
    have hr : 0 ≤ r := by positivity
    refine ⟨η / (r + 1), by positivity, fun v' h' hx => ?_⟩
    obtain ⟨a', ha'⟩ := hPv v' h'.1
    rw [hcf _ (hv h') _ (ha' ⟨t, rfl⟩), hcf _ (hv h) _ (ha ⟨t, rfl⟩), ← dist_eq_norm]
    refine h1 ?_
    rw [dist_eq_norm]
    refine (Lp.norm_le_of_ae_bound (C := η / (r + 1)) (by positivity) ?_).trans_lt ?_
    · filter_upwards [Lp.coeFn_sub (a' ⟨t, rfl⟩) (a ⟨t, rfl⟩), ha' ⟨t, rfl⟩, ha ⟨t, rfl⟩]
        with y h1 h2 h3
      have h4 := congrFun (N.toSection_slice_add v (v' - v) t) y
      rw [add_sub_cancel] at h4
      rw [h1, Pi.sub_apply, h2, h3, h4, Pi.add_apply, add_sub_cancel_left]
      exact (N.norm_toSection_slice_le _ _ _).trans (hx _ ⟨(t, y), ⟨rfl, trivial⟩, rfl⟩).le
    · rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm]
      exact mul_lt_mul_of_pos_left (lt_add_one r) hη

end FurtherProofs.MonopoleKnot.SpincBundle.Neck
