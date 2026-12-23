import Canon.FloerAnalysis.DefiniteForm
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FurtherTheory.DefiniteForm.Forget
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FurtherTheory.DefiniteForm.Square

/-!
# Negative definite forms on relative classes

The square of a class of `H²(X, ∂X; ℚ)` is that of its image in `H²(X; ℚ)`.  So the squares of all
relative classes `a ≠ 0` are negative exactly when the form on the image is negative definite and
`H²(X, ∂X; ℚ) → H²(X; ℚ)` is injective.

## Main results

* `FurtherProofs.DInvariant.FurtherTheory.isNegativeDefinite_iff`.
-/

open scoped Manifold ContDiff

open Set AlgebraicTopology FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FurtherTheory

open _root_.FurtherTheory

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
  {oX : Manifold.Orientation (𝓡∂ 4) X}

/-- All relative classes other than zero have negative squares exactly when the form on their
images is negative definite and no relative class other than zero has the image zero. -/
theorem isNegativeDefinite_iff :
    IsNegativeDefinite oX ↔ HasNegativeDefiniteForm oX ∧
      Function.Injective (relativeToAbsolute ℚ X ℚ ((𝓡∂ 4).boundary X) 2) := by
  have h0 := (isLinearMap_relativeToAbsolute ℚ ℚ ((𝓡∂ 4).boundary X) 2).map_zero
  constructor
  · rintro ⟨⟨z, hz⟩, hneg⟩
    refine ⟨?_, (injective_relativeToAbsolute_iff ℚ ℚ _ 2).2 fun a ha => ?_⟩
    · rintro _ ⟨a, rfl⟩ hc
      obtain ⟨q, hq, -⟩ := existsUnique_isCupSquare_of_mem_range oX ⟨a, rfl⟩
      exact ⟨q, hneg a (fun h => hc (by rw [h, h0])) q hq, hq⟩
    · by_contra h
      obtain ⟨q, hq, -⟩ := existsUnique_isCupSquare_of_mem_range oX ⟨a, rfl⟩
      exact (hneg a h q hq).ne (eq_of_isCupSquare hq ⟨z, 0, hz, h0.trans ha.symm, by simp⟩)
  · rintro ⟨hneg, hinj⟩
    refine ⟨Manifold.exists_isFundamentalCycle_halfSpace (m := 3) oX, fun a ha q hq => ?_⟩
    obtain ⟨q', hq', h⟩ := hneg _ ⟨a, rfl⟩ fun h => ha (hinj (h.trans h0.symm))
    exact eq_of_isCupSquare hq h ▸ hq'

end FurtherProofs.DInvariant.FurtherTheory

end
