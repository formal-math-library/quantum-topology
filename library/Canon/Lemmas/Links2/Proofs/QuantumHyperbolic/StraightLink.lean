import Canon.Published2.Submanifold.SliceChart
import Canon.QuantumHyperbolic.StateSum.Proofs.StraightLink

/-!
# Straight links and slice charts

A subset of a smooth 3-manifold is straight in the sense of the proofs if around each of its points
a smooth chart makes it the axis `x₀ = x₁ = 0`.  After a change of the order of the coordinates such
a chart is an official slice chart of dimension one.

## Main results

* `Published2.Links.QuantumHyperbolic.isStraightLink_iff`: a subset is straight exactly when it has
  slice charts of dimension one around its points.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.QuantumHyperbolic

/-- **Straight links.** A subset of a smooth 3-manifold is straight exactly when it has a slice
chart of dimension one around each of its points. -/
theorem isStraightLink_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {L : Set M} :
    _root_.QuantumHyperbolic.IsStraightLink L ↔
      ∀ p ∈ L, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
        Submanifold.IsSliceChart e L {0}ᶜ ∧ p ∈ e.source := by
  let A := _root_.QuantumHyperbolic.axisLast
  have hA₁ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ A := A.contDiff.contMDiff
  have hA₂ : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ A.symm := A.symm.contDiff.contMDiff
  have hA (v : EuclideanSpace ℝ (Fin 3)) :
      (∀ i ∈ ({0}ᶜ : Set (Fin 3)), v i = 0) ↔ A v 0 = 0 ∧ A v 1 = 0 :=
    .trans (by simp [Fin.forall_fin_succ]) (.rfl : v 1 = 0 ∧ v 2 = 0 ↔ _)
  constructor
  · intro h p hp
    obtain ⟨c, h₁, h₂, hpc, -, -, hc⟩ := h p hp
    refine ⟨c.transHomeomorph A.symm.toHomeomorph,
      ⟨(IsManifold.mem_maximalAtlas_iff_contMDiffOn _).2 ⟨hA₂.comp_contMDiffOn h₁,
        h₂.comp hA₁.contMDiffOn fun x hx => hx⟩, fun x hx => (hc x hx).trans ?_⟩, hpc⟩
    rw [hA]
    simp
  · intro h p hp
    obtain ⟨e, ⟨he, hL⟩, hpe⟩ := h p hp
    obtain ⟨h₁, h₂⟩ := (IsManifold.mem_maximalAtlas_iff_contMDiffOn _).1 he
    have h₃ := (hA _).1 ((hL p hpe).1 hp)
    exact ⟨e.transHomeomorph A.toHomeomorph, hA₁.comp_contMDiffOn h₁,
      h₂.comp hA₂.contMDiffOn fun x hx => hx, hpe, h₃.1, h₃.2, fun q hq => (hL q hq).trans (hA _)⟩

end Published2.Links.QuantumHyperbolic
