/-
Equations of smooth surfaces that are defined on all of space.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Basic

/-!
# Equations of smooth surfaces

## Main result

* `Supplements.exists_equation_of_isSurfaceAt`: near a point a smooth surface has a regular
  equation that is defined on all of space.
-/

open Set FurtherNotions.AnnularCobordism
open scoped ContDiff Topology

namespace Supplements

/-- Near each of its points a smooth surface has a regular equation that is defined on all of space.
-/
theorem exists_equation_of_isSurfaceAt {F : Set (ℂ × ℝ)} {p : ℂ × ℝ} (hF : IsSurfaceAt F p) :
    ∃ g : ℂ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ᶠ q in 𝓝 p, q ∈ F ↔ g q = 0) ∧ ∃ v, fderiv ℝ g p v ≠ 0 := by
  obtain ⟨U, f, hU, hpU, hf, hFU, hfp⟩ := hF
  obtain ⟨χ, hχ, -, hχ1, K, hK, hKU, hχ0⟩ := Manifold.exists_contDiff_eq_one_near
    (isCompact_singleton (x := p)) hU (singleton_subset_iff.2 hpU)
  rw [nhdsSet_singleton] at hχ1
  have hev : (fun q => χ q * f q) =ᶠ[𝓝 p] f := by
    filter_upwards [hχ1] with q hq
    rw [hq, one_mul]
  refine ⟨fun q => χ q * f q, contDiff_iff_contDiffAt.2 fun q => ?_, ?_, ?_⟩
  · by_cases hq : q ∈ U
    · exact hχ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hq))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hq (hKU h)] with x hx
      rw [hχ0 x hx, zero_mul]
  · filter_upwards [hev, hU.mem_nhds hpU] with q hq hqU
    rw [hFU q hqU, hq]
  · rw [hev.fderiv_eq]
    by_contra! h
    exact hfp (ContinuousLinearMap.ext h)

end Supplements
