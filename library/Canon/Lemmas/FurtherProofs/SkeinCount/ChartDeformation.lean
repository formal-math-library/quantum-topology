/-
Deformations of the shifted conormal of a knot from isotopies of the chart at its end.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.ChartTorus
import Canon.Lemmas.FurtherProofs.SkeinCount.ConormalFrame

/-!
# Deformations from isotopies of the chart

## Main result

* `SkeinCount.exists_isConormalDeformation`: the tori of a family of isotopies are a deformation.
-/

open ConifoldTransition Real
open scoped ContDiff

namespace SkeinCount

variable {γ T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)}

/-- **The tori of a family of isotopies deform the shifted conormal** to a Lagrangian of the
resolved conifold. -/
theorem exists_isConormalDeformation (hF : IsKnotFrame γ T e₁ e₂)
    {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ} (hη : IsKahlerForm η)
    (hdet : ∀ t, 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![γ t, T t, e₁ t, e₂ t])
    {r ε C s₀ : ℝ} {Φ : ℝ → ℝ × ℂ × ℝ × ℂ → ℝ × ℂ × ℝ × ℂ}
    (hΦ : IsChartIsotopy η γ T e₁ e₂ r ε C s₀ Φ) :
    ∃ τ₀, ∀ τ, τ₀ ≤ τ → ∃ C', IsConormalDeformation η γ ε C' fun u =>
      chartTorus γ T e₁ e₂ (Φ u) τ := by
  obtain ⟨τ₀, hτ₀⟩ := exists_chartTorus_facts hF hη hΦ
  refine ⟨τ₀, fun τ hτ => ?_⟩
  obtain ⟨C', h1, h2, h3⟩ := hτ₀ τ hτ
  exact ⟨C', hΦ.rate_pos, h1, h2 ▸ isShiftedConormal_displacedTorus hF hdet (exp_pos τ),
    fun u hu => (h3 u hu).1, fun u hu => (h3 u hu).2.1, fun u hu => (h3 u hu).2.2.1,
    fun k u hu => (h3 u hu).2.2.2 k⟩

end SkeinCount
