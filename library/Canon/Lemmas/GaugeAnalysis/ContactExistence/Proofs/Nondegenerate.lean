/-
Every closed oriented three-manifold has a nondegenerate contact form.
-/
import Canon.Lemmas.GaugeAnalysis.ContactExistence.Proofs.Existence
import Canon.Lemmas.GaugeAnalysis.Proofs.ContactClauses
import Canon.Lemmas.GaugeAnalysis.ReebGeneric

/-!
# Nondegenerate contact forms exist

A closed connected oriented three-manifold has a positive contact form with nondegenerate Reeb
dynamics, and that form has a spin-c structure.

## Main results

* `GaugeAnalysis.exists_nondegenerate_contactForm`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A closed connected oriented three-manifold has a nondegenerate positive contact form, with
its spin-c structure. -/
theorem exists_nondegenerate_contactForm (o : Manifold.Orientation (𝓡 3) M) :
    ∃ α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ,
      Manifold3.IsContactForm o α ∧ Manifold3.IsNondegenerateReeb α ∧
        ∃ s, Manifold3.IsContactSpinClass o α s := by
  obtain ⟨α, hα⟩ := exists_isContactForm o
  obtain ⟨f, -, -, hf, hn⟩ := exists_smul_isNondegenerateReeb hα
  exact ⟨_, hf, hn, (existsUnique_isContactSpinClass o hf).exists⟩

end GaugeAnalysis
