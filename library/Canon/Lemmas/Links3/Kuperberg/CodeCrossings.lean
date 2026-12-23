/-
The circles of a recorded diagram cross transversely.
-/
import Canon.Lemmas.Manifold3.HeegaardCode
import Canon.Published3.Kuperberg.ManifoldCode

/-!
# Codes of diagrams from their crossings

The code of a Heegaard diagram lists every common point of the circles as a transverse crossing. So
one need not show that the circles cross transversely when a code is given.

* `Published3.CrossingCode.isCodeOf_of_crossings`: the code of a diagram from its crossings.
-/

open scoped Manifold ContDiff Real
open Function Set Topology

namespace Published3.CrossingCode

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M] {m n g : ℕ} {X : Type*} {o : Manifold.Orientation I M} {H₁ H₂ : Set M}
  {α : Fin m → Circle → M} {β : Fin n → Circle → M}

/-- A code that lists all common points of the circles as crossings is the code of the diagram. -/
theorem isCodeOf_of_crossings {C : CrossingCode m n X} (h : IsEmbedding (uncurry α) ∧
      IsEmbedding (uncurry β) ∧ range (uncurry α) ⊆ H₁ ∩ H₂ ∧ range (uncurry β) ⊆ H₁ ∩ H₂ ∧
      ∃ (s : Fin g → Fin m) (t : Fin g → Fin n),
        Manifold3.IsHeegaardDiagram g H₁ H₂ (α ∘ s) (β ∘ t))
    (hc : ∃ s t : X → ℝ, (∀ x, s x ∈ Ioo 0 (2 * π) ∧ t x ∈ Ioo 0 (2 * π)) ∧
      (∀ i, (C.lower i).Pairwise fun x y => s x < s y) ∧
      (∀ j, (C.upper j).Pairwise fun x y => t x < t y) ∧
      (∀ i j, ∀ x ∈ C.lower i, x ∈ C.upper j →
        Manifold3.IsHeegaardCrossing o H₁ H₂ (α i) (β j) (Circle.exp (s x)) (Circle.exp (t x))
          (C.sign x)) ∧
      ∀ i j u v, α i u = β j v → ∃ x ∈ C.lower i, x ∈ C.upper j ∧ Circle.exp (s x) = u) :
    C.IsCodeOf o g H₁ H₂ α β := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨⟨h1, h2, h3, h4, h5, fun i j u v huv => ?_⟩, hc⟩
  obtain ⟨s, t, -, -, -, hc, he⟩ := hc
  obtain ⟨x, hi, hj, rfl⟩ := he i j u v huv
  have h := hc i j x hi hj
  have hv : Circle.exp (t x) = v :=
    congrArg Prod.snd (@h2.injective (j, _) (j, v) (h.eq.symm.trans huv))
  exact ⟨C.sign x, hv ▸ h⟩

end Published3.CrossingCode
