/-
Smooth convergence on an open set as convergence near each of its points.
-/
import Canon.Geometry.Manifold.SmoothConvergence
import Canon.Lemmas.Gauge.Patching.SmoothConvergence
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Smooth convergence on open sets

Maps between normed spaces converge with all derivatives on the compact parts of an open set exactly
when they do so near each point of the set.

* `Published3.tendstoSmoothlyOn_iff_tendstoNear`
-/

open Filter Set
open scoped Manifold ContDiff Topology

namespace Published3

variable {ι : Type*} {l : Filter ι} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ι → E → F} {g : E → F} {S : Set E}

/-- Convergence with all derivatives on the compact parts of an open set is convergence near each
of its points. -/
theorem tendstoSmoothlyOn_iff_tendstoNear (hS : IsOpen S) :
    Manifold.TendstoSmoothlyOn 𝓘(ℝ, F) f g l S ↔
      ContDiffOn ℝ ∞ g S ∧ ∀ z ∈ S, SmoothConvergence.TendstoNear l f g z := by
  simp only [Manifold.TendstoSmoothlyOn, contMDiffOn_iff_contDiffOn, extChartAt_model_space_eq_id,
    PartialEquiv.refl_source, mem_univ, true_and, PartialEquiv.refl_coe, Function.id_comp,
    contMDiffWithinAt_iff_contDiffWithinAt, implies_true]
  refine and_congr_right fun hg => forall₂_congr fun z hz => ⟨?_, ?_⟩
  · rintro ⟨K, hK, hKS, hf, hu⟩
    rw [hS.nhdsWithin_eq hz] at hK
    have hV : interior K ⊆ S := interior_subset.trans hKS
    have hf' : ∀ᶠ i in l, ∀ y ∈ interior K, ContDiffAt ℝ ∞ (f i) y := hf.mono fun i hi y hy =>
      (hi y (interior_subset hy)).contDiffAt (hS.mem_nhds (hV hy))
    refine ⟨interior K, isOpen_interior, mem_interior_iff_mem_nhds.2 hK,
      hf'.mono fun i hi y hy => (hi y hy).contDiffWithinAt, hg.mono hV, fun _ j _ ε hε => ?_⟩
    filter_upwards [hf', Metric.tendstoUniformlyOn_iff.1 (hu j) ε hε] with i hi hd y hy
    have h := hd y (interior_subset hy)
    rw [iteratedFDerivWithin_of_isOpen j hS (hV hy), iteratedFDerivWithin_of_isOpen j hS (hV hy),
      dist_comm, dist_eq_norm] at h
    rwa [iteratedFDeriv_sub_apply ((hi y hy).of_le (by exact_mod_cast le_top))
      ((hg.contDiffAt (hS.mem_nhds (hV hy))).of_le (by exact_mod_cast le_top))]
  · intro h
    obtain ⟨W, hW, hd⟩ := h.tendstoUniformlyOn_iteratedFDeriv
    obtain ⟨V, hV, hzV, hf, -⟩ := h
    refine ⟨W ∩ V ∩ S, ?_, inter_subset_right, hf.mono fun i hi y hy =>
      (hi.contDiffAt (hV.mem_nhds hy.1.2)).contDiffWithinAt, fun k => ?_⟩
    · exact inter_mem (mem_nhdsWithin_of_mem_nhds (inter_mem hW (hV.mem_nhds hzV)))
        self_mem_nhdsWithin
    · refine (((hd k).mono fun y hy => hy.1.1).congr (.of_forall fun i y hy =>
        (iteratedFDerivWithin_of_isOpen k hS hy.2).symm)).congr_right fun y hy =>
          (iteratedFDerivWithin_of_isOpen k hS hy.2).symm

end Published3
