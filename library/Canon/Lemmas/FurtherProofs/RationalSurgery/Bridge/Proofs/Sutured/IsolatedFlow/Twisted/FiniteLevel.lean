/-
A level of a function that meets a trace in finitely many points.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.Generic

/-!
# A finite level on a trace

In a chart of a trace it is a line, so by Sard's theorem in one variable almost every value of a
smooth function is regular on it, and a regular level is finite on a compact part.

## Main results

* `Canon.Sutured.exists_finite_level`
-/

noncomputable section

open Set Filter Function Topology MeasureTheory
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.Canon.Sutured

open FurtherProofs.RationalSurgery

@[reducible] private def E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- On a compact set that is a trace where `s` is negative some small negative level of `s` is
finite. -/
theorem exists_finite_level {h s : N → ℝ} {A : Set N} (hA : IsCompact A)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hchart : ∀ y ∈ A, s y < 0 → ∃ e, IsTraceChart h A e ∧ y ∈ e.source) {σ₀ : ℝ} (h0 : 0 < σ₀) :
    ∃ σ ∈ Ioo 0 σ₀, {y ∈ A | s y = -σ}.Finite := by
  set C := A ∩ s ⁻¹' Icc (-σ₀) (-(σ₀ / 2))
  have hC : IsCompact C := hA.inter_right (isClosed_Icc.preimage hs.continuous)
  have hneg : ∀ y ∈ C, s y < 0 := fun y hy => by linarith [(mem_preimage.1 hy.2).2]
  choose e he hye using fun y : C => hchart y y.2.1 (hneg y y.2)
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun y => (e y).source)
    (fun y => (e y).open_source) fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hye ⟨y, hy⟩⟩
  set d : ℝ → E3 := fun r => r • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hd : ContDiff ℝ ∞ d := contDiff_id.smul contDiff_const
  let g : C → ℝ → ℝ := fun y r => s ((e y).symm (d r))
  let U : C → Set ℝ := fun y => d ⁻¹' (e y).target
  have hUo : ∀ y, IsOpen (U y) := fun y => (e y).open_target.preimage hd.continuous
  have hg : ∀ y, DifferentiableOn ℝ (g y) (U y) := fun y =>
    (contMDiffOn_iff_contDiffOn.1 ((hs.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
      (he y).mem_atlas)).comp hd.contMDiff.contMDiffOn fun r hr => hr)).differentiableOn (by simp)
  have hnull : volume (⋃ y ∈ t, g y '' {r ∈ U y | deriv (g y) r = 0}) = 0 := by
    refine (measure_biUnion_null_iff t.countable_toSet).2 fun y _ =>
      addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => 0)
        (fun r hr => ?_) fun r _ => by simp
    have h1 := ((hg y).differentiableAt ((hUo y).mem_nhds hr.1)).hasDerivAt
    rw [hr.2] at h1
    refine HasFDerivAt.hasFDerivWithinAt ?_
    have h2 : (0 : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ 0 := by simp
    rw [h2]
    exact h1.hasFDerivAt
  have hI : (volume (Ioo (-σ₀) (-(σ₀ / 2)))) ≠ 0 :=
    ((isOpen_Ioo.measure_pos volume (nonempty_Ioo.2 (by linarith)))).ne'
  obtain ⟨v, hv, hvN⟩ := not_subset.1 fun hsub => hI (measure_mono_null hsub hnull)
  refine ⟨-v, ⟨by linarith [hv.2], by linarith [hv.1]⟩, ?_⟩
  rw [neg_neg]
  set S := {y ∈ A | s y = v}
  have hS : IsCompact S := hA.inter_right (isClosed_eq hs.continuous continuous_const)
  have hiso : ∀ z ∈ S, {z} ∈ 𝓝[S] z := by
    rintro z ⟨hzA, hzs⟩
    obtain ⟨y, hy, hze⟩ := mem_iUnion₂.1
      (ht ⟨hzA, by simp only [mem_preimage, hzs]; exact Ioo_subset_Icc_self hv⟩)
    have hline : ∀ w ∈ (e y).source, w ∈ A → e y w = d (e y w 2) := fun w hw hwA => by
      obtain ⟨h1, h2⟩ := ((he y).mem_iff w hw).1 hwA
      ext k; fin_cases k <;> simp [d, h1, h2]
    set r := e y z 2
    have hr : r ∈ U y := by
      show d r ∈ (e y).target
      rw [← hline z hze hzA]; exact (e y).map_source hze
    have hgw : ∀ w ∈ (e y).source, w ∈ A → g y (e y w 2) = s w := fun w hw hwA => by
      show s ((e y).symm (d (e y w 2))) = s w
      rw [← hline w hw hwA, (e y).left_inv hw]
    have hder : deriv (g y) r ≠ 0 := fun h0 =>
      hvN (mem_iUnion₂.2 ⟨y, hy, r, ⟨hr, h0⟩, (hgw z hze hzA).trans hzs⟩)
    have hev := ((hg y).differentiableAt ((hUo y).mem_nhds hr)).hasDerivAt.eventually_ne
      (c := v) hder
    have hc : ContinuousAt (fun w => e y w 2) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.comp
        ((e y).continuousAt hze)
    filter_upwards [nhdsWithin_le_nhds ((e y).open_source.mem_nhds hze),
      nhdsWithin_le_nhds (hc.eventually (eventually_nhdsWithin_iff.1 hev)),
      self_mem_nhdsWithin] with w hw hwev hwS
    have hr' : e y w 2 = r := by
      by_contra hne
      exact hwev hne ((hgw w hw hwS.1).trans hwS.2)
    show w = z
    refine (e y).injOn hw hze ?_
    rw [hline w hw hwS.1, hline z hze hzA, hr']
  exact hS.finite (isDiscrete_iff_discreteTopology.2 (discreteTopology_subtype_iff'.2 fun z hz => by
    obtain ⟨O, hO, hzO, hsub⟩ := mem_nhdsWithin.1 (hiso z hz)
    exact ⟨O, hO, Subset.antisymm hsub (singleton_subset_iff.2 ⟨hzO, hz⟩)⟩))

end FurtherProofs.RationalSurgery.Canon.Sutured

end
