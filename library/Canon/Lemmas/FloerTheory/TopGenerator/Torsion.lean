/-
Torsion generators of closed diagrams.
-/
import Canon.FloerAnalysis.Naturality.TopGenerator
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Lemmas.HeegaardFloer.DiagramClasses

/-!
# Torsion is a property of the structure

For crossing circles and a point off them a torsion generator makes every generator of its class
torsion.

## Main results

* `FloerTheory.TopGenerator.isTorsionGenerator_of_areInOneSpinClass`.
-/

open Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

namespace FloerTheory.TopGenerator

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β : Fin d → Circle → S} {z : S}

/-- Two generators in one `Spin^c` structure are torsion together. -/
theorem isTorsionGenerator_of_areInOneSpinClass (hα : CurveFamily.IsCurveFamily α)
    (hβ : CurveFamily.IsCurveFamily β) (hαβ : CurveFamily.Crosses α β)
    (hz : z ∈ offCurves (range ∘ α) (range ∘ β)) {y y' : ↥(torus (range ∘ α) ∩ torus (range ∘ β))}
    (hy : IsTorsionGenerator (range ∘ α) (range ∘ β) z y)
    (h : AreInOneSpinClass (range ∘ α) (range ∘ β) z y y') :
    IsTorsionGenerator (range ∘ α) (range ∘ β) z y' := by
  obtain ⟨φ, μ₀, n₀, hμ₀, hn₀⟩ := h
  obtain ⟨φ', -, -, -, hinv⟩ := exists_inverse_class hα hβ hαβ y.2 y'.2 φ
  have hz' : (∀ k, z ∉ range (α k)) ∧ ∀ k, z ∉ range (β k) := by
    simpa [offCurves, curveUnion] using hz
  obtain ⟨m, hm⟩ := CLS.exists_hasClassMultiplicity (a := range ∘ α) (b := range ∘ β)
    hz'.1 hz'.2 φ'
  have h₁ := hy (juxtapose φ φ') (μ₀ + -μ₀) (n₀ + m)
    ((isMaslovIndex_juxtapose hα hβ hαβ y.2 y'.2 y.2 hμ₀ (hinv _ hμ₀) _).2 rfl)
    (isClassMultiplicity_juxtapose hz y.2 y'.2 y.2 hn₀ hm)
  intro ψ μ n hμ hn
  have h₂ := hy (juxtapose (juxtapose φ ψ) φ') (μ₀ + μ + -μ₀) (n₀ + n + m)
    ((isMaslovIndex_juxtapose hα hβ hαβ y.2 y'.2 y.2
      ((isMaslovIndex_juxtapose hα hβ hαβ y.2 y'.2 y'.2 hμ₀ hμ _).2 rfl) (hinv _ hμ₀) _).2 rfl)
    (isClassMultiplicity_juxtapose hz y.2 y'.2 y.2
      (isClassMultiplicity_juxtapose hz y.2 y'.2 y'.2 hn₀ hn) hm)
  omega

end FloerTheory.TopGenerator
