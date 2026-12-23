/-
The reflection of a thickened manifold in its middle level.
-/
import Canon.Lemmas.Manifold.MobiusBand
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The reflection of a thickened manifold

The map `(y, t) ↦ (y, 1 - t)` of `S × [0, 1]` is smooth and preserves the boundary.  Curves keep
their nonvanishing velocity when they are reflected or run backwards.
-/

open Set
open scoped Manifold ContDiff

namespace unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A curve that is run backwards keeps its nonvanishing velocity. -/
theorem mfderiv_comp_symm_ne_zero {f : unitInterval → M} (hf : ContMDiff (𝓡∂ 1) J ∞ f)
    {t : unitInterval} (h : mfderiv (𝓡∂ 1) J f (symm t) ≠ 0) :
    mfderiv (𝓡∂ 1) J (fun s => f (symm s)) t ≠ 0 := by
  intro h0
  have h1 : HasMFDerivAt (𝓡∂ 1) J (fun s => f (symm s)) (symm (symm t)) 0 := by
    rw [symm_symm, ← h0]
    exact ((hf.comp contMDiff_symm).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := (h1.comp _ (contMDiff_symm.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have h3 : (fun s => f (symm s)) ∘ symm = f := by
    funext s
    simp
  rw [ContinuousLinearMap.zero_comp, h3] at h2
  exact h h2

/-- The reflection of the thickened manifold `M × [0, 1]` in its middle level is smooth. -/
theorem contMDiff_map_symm : ContMDiff (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞
    (Prod.map id symm : M × unitInterval → M × unitInterval) :=
  contMDiff_id.prodMap contMDiff_symm

/-- The reflection of a thickened manifold in its middle level preserves the boundary. -/
theorem map_symm_mem_boundary_iff {p : M × unitInterval} :
    Prod.map id symm p ∈ (J.prod (𝓡∂ 1)).boundary (M × unitInterval) ↔
      p ∈ (J.prod (𝓡∂ 1)).boundary (M × unitInterval) := by
  have h (t : unitInterval) :
      symm t ∈ (𝓡∂ 1).boundary unitInterval ↔ t ∈ (𝓡∂ 1).boundary unitInterval := by
    rw [boundary_Icc]
    change symm t = 0 ∨ symm t = 1 ↔ t = 0 ∨ t = 1
    rw [symm_eq_zero, symm_eq_one, or_comm]
  rw [ModelWithCorners.boundary_prod]
  exact or_congr (and_congr_right fun _ => h p.2) Iff.rfl

/-- A curve in a thickened manifold keeps its nonvanishing velocity under the reflection. -/
theorem mfderiv_map_symm_ne_zero {f : unitInterval → M × unitInterval}
    (hf : ContMDiff (𝓡∂ 1) (J.prod (𝓡∂ 1)) ∞ f) {t : unitInterval}
    (h : mfderiv (𝓡∂ 1) (J.prod (𝓡∂ 1)) f t ≠ 0) :
    mfderiv (𝓡∂ 1) (J.prod (𝓡∂ 1)) (fun s => Prod.map id symm (f s)) t ≠ 0 := by
  intro h0
  have h1 := ((contMDiff_map_symm.comp hf).mdifferentiableAt (x := t) (by simp)).hasMFDerivAt
  have h2 := ((contMDiff_map_symm.mdifferentiableAt (by simp)).hasMFDerivAt.comp _ h1).mfderiv
  have h3 : Prod.map id symm ∘ Prod.map id symm ∘ f = f := by
    funext s
    exact Prod.ext rfl (by simp)
  have h4 : mfderiv (𝓡∂ 1) (J.prod (𝓡∂ 1)) (Prod.map id symm ∘ f) t = 0 := h0
  rw [h4, ContinuousLinearMap.comp_zero, h3] at h2
  exact h h2

end unitInterval
