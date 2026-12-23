/-
The uniform bounds on the absolute integrals.
-/
import Canon.Lemmas.Jacobi.Universality.GainBall
import Canon.Lemmas.Jacobi.Universality.GainCluster

/-!
# The uniform bounds

The gains at small and at large weights and at the double points give the uniform bounds on the
absolute integrals of a leg-linked graph without small loop.

## Main results

* `Jacobi.Universality.uniformBounds`: the uniform bounds.
-/

noncomputable section

namespace Jacobi.Universality

/-- **The uniform bounds.** -/
theorem uniformBounds {t s : ℕ} {D : Diagram (Fin t) (Fin s)} (hD : D.IsLegLinked) :
    UniformBounds D := by
  refine uniformBounds_of_gains D hD (fun η C => ?_) (fun η C => ?_) fun η C n => ?_
  · obtain ⟨C', β, hβ, h⟩ :=
      exists_smallWeight_gain D (Invariance.isEdgeDirection_edgeTails D) η C
    exact ⟨C', β, hβ, fun γ P r hb S c hS _ hinj hc => h γ P r hb S c hS hinj hc⟩
  · obtain ⟨C', β, hβ, h⟩ := Tree.exists_gain_infinity t s η C
    exact ⟨C', β, hβ, fun γ P r hb S c hS _ hinj hc =>
      h γ P r D D.edgeTails S c hb hD (Invariance.isEdgeDirection_edgeTails D) hS hinj hc⟩
  · obtain ⟨C', β, hβ, h⟩ := Tree.exists_gain_centres t s n η C
    exact ⟨C', β, hβ, fun γ P r hb p ℓ hp hconf S c hS _ hinj hc hℓ =>
      h γ P r p D D.edgeTails S c ℓ hb hp (Invariance.isEdgeDirection_edgeTails D) hS hinj hc hℓ
        hconf⟩

end Jacobi.Universality
