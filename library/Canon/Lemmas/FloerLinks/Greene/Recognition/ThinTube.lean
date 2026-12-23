/-
Thin surface tubes.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.TwoHandle
import Canon.Lemmas.Knot.GreatCircleFix
import Canon.Lemmas.Knot.TubeScale

/-!
# Thin surface tubes

Shrinking the discs of a surface tube keeps it a positively oriented surface tube, and a thin
enough one misses a given compact set off the knot.

## Main results

* `FloerLinks.Greene.IsSurfaceTube.scale`: thinner surface tubes.
* `FloerLinks.Greene.exists_scale_notMem`: a thin tube misses a compact set.
-/

open Set Metric Filter Topology
open scoped Manifold

noncomputable section

namespace FloerLinks.Greene

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {K : Knot.Link (𝓡 3) Y 1} {U : Knot.Tube K}

/-- A thinner surface tube is a surface tube. -/
theorem IsSurfaceTube.scale {H₁ H₂ : Set Y} (h : IsSurfaceTube H₁ H₂ U) {c : ℝ} (hc : 0 < c) :
    IsSurfaceTube H₁ H₂ (U.scale c hc.ne') := fun t w => by
  rw [Knot.Tube.scale_apply]
  obtain ⟨h₁, h₂⟩ := h t ((c : ℂ) * w)
  rw [h₁, h₂, Complex.im_ofReal_mul]
  exact ⟨⟨fun h => by nlinarith, fun h => by nlinarith⟩, mul_nonneg_iff_of_pos_left hc⟩

/-- A thin enough tube misses a closed set that misses the knot. -/
theorem exists_scale_notMem {A : Set Y} (hA : IsClosed A) (hdis : ∀ t, K 0 t ∉ A) (R : ℝ) :
    ∃ c : ℝ, ∃ hc : 0 < c, ∀ (t : ℝ) (z : ℂ), ‖z‖ ≤ R → U.scale c hc.ne' 0 (t, z) ∉ A := by
  have hopen : IsOpen {p : ℂ × ℝ | U 0 (p.2, p.1) ∉ A} :=
    hA.isOpen_compl.preimage ((U.contMDiff 0).continuous.comp continuous_swap)
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t ∈ Icc 0 (2 * Real.pi), U 0 (t, z) ∉ A :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      hopen.mem_nhds (show U 0 (t, 0) ∉ A by rw [U.core]; exact hdis t)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ / (|R| + 1), by positivity, fun t z hz => ?_⟩
  have hP : Function.Periodic (fun s => U 0 (s, ((δ / (|R| + 1) : ℝ) : ℂ) * z)) (2 * Real.pi) :=
    fun s => U.periodic 0 s _
  obtain ⟨s, hs, hts⟩ := hP.exists_mem_Ico₀ Real.two_pi_pos t
  rw [Knot.Tube.scale_apply]
  rw [hts]
  refine hball ?_ s (Ico_subset_Icc_self hs)
  rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 : ‖z‖ < |R| + 1 := lt_of_le_of_lt (hz.trans (le_abs_self R)) (lt_add_one _)
  calc δ / (|R| + 1) * ‖z‖ < δ / (|R| + 1) * (|R| + 1) := by gcongr
    _ = δ := by field_simp

end FloerLinks.Greene

end
