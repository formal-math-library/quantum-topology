/-
Nice bordered diagrams of a bordered manifold.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.Proofs.Admissible
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.Proofs.Niceness
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.Proofs.Represents

/-!
# Nice bordered diagrams

Fingers and slides of the β-circles make a bordered diagram nice: the β-circles are a stage on the
capped surface, and the diagram of a stage of bigons and squares is nice and admissible.

## Main results

* `FloerTheory.BorderedUniqueness.exists_isNiceBordered`.
-/

open scoped Manifold ContDiff
open BorderedFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

universe u

/-- A bordered manifold with torus boundary and a diagram has a nice admissible one. -/
theorem exists_isNiceBordered {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {ψ : AnalyticDiagramTest.torusCircle.Surface → M}
    (H : AnalyticBorderedDiagram AnalyticDiagramTest.torusCircle) (hH : H.Represents o ψ) :
    ∃ H' : AnalyticBorderedDiagram AnalyticDiagramTest.torusCircle,
      H'.Represents o ψ ∧ H'.IsAdmissible ∧ Gluing.IsNiceBordered H' ∧ 1 ≤ H'.genus := by
  obtain ⟨Hβ, Θ, b₀, hb₀, hrep⟩ := Nice.exists_isFreeSystem_of_represents hH
  obtain ⟨b₁, hb₁, hc⟩ := hb₀.exists_isCrossed
  obtain ⟨ρ, h₁⟩ := hb₁.exists_isBased hc
  obtain ⟨b₂, h₂, hp₂⟩ := h₁.exists_isPolygonal
  obtain ⟨b₃, h₃, hp₃, G, hG⟩ := h₂.exists_half_le_two hp₂
  exact ⟨_, hrep b₃ h₃.isFreeSystem, h₃.isAdmissible_bordered G hp₃ hG,
    h₃.isNiceBordered_bordered G hp₃ hG, Nat.le_add_right 1 _⟩

end FloerTheory.BorderedUniqueness

end
