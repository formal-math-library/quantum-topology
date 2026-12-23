/-
Bilinear forms made alternating.
-/
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-!
# Bilinear forms made alternating

## Main result

* `FurtherNotions.SelfLoops.exists_alternation`.
-/

namespace FurtherNotions.SelfLoops

/-- A bilinear form made alternating. -/
theorem exists_alternation (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ T : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ,
      ∀ A ξ ζ, T A ![ξ, ζ] = A ξ ζ - A ζ ξ := by
  let e : (E →L[ℝ] ℝ) ≃ₗᵢ[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingletonLIE 0
  refine ⟨(ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).comp
    (ContinuousLinearMap.compL ℝ E _ _ e.toContinuousLinearEquiv.toContinuousLinearMap),
    fun A ξ ζ => ?_⟩
  refine (ContinuousAlternatingMap.alternatizeUncurryFin_apply _ _).trans ?_
  rw [Fin.sum_univ_two]
  simp [sub_eq_add_neg, Fin.removeNth, e]

end FurtherNotions.SelfLoops
