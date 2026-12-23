import Canon.AlgebraicTopology.RelativeToAbsolute
import Canon.Lemmas.FloerAnalysis.SpinCFour.Algebra
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Components.FundamentalCycle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.CupSquare

/-!
# The square of a class with a relative lift

On a compact oriented four-manifold `X` a class of `H²(X; ℚ)` has a square exactly when it comes
from `H²(X, ∂X; ℚ)`, and then it has only one.

## Main results

* `FurtherProofs.DInvariant.FurtherTheory.eq_of_isCupSquare`,
  `FurtherProofs.DInvariant.FurtherTheory.existsUnique_isCupSquare_of_mem_range`. -/

open scoped Manifold ContDiff

open Set AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FurtherTheory

open _root_.FurtherTheory

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}
  {c : relativeCohomology ℚ X ℚ (∅ : Set X) 2}

variable [T2Space X] [CompactSpace X]

/-- In a compact manifold the square of a class depends neither on the relative lift nor on the
fundamental cycle. -/
theorem eq_of_isCupSquare {q q' : ℚ} (h : IsCupSquare oX c q) (h' : IsCupSquare oX c q') :
    q = q' := by
  obtain ⟨z, hz, hq⟩ := h.eq_cupValue
  obtain ⟨z', φ, hz', hc, rfl⟩ := h'
  rw [← hq φ hc]
  exact hz.linearCombination_eq_of_boundary hz'
    ⟨_, cochainCup_mem_relativeCocycles (LinearMap.mul ℚ ℚ) φ.2 φ.2⟩

variable (oX) in
/-- A class that comes from the classes relative to the boundary has exactly one square. -/
theorem existsUnique_isCupSquare_of_mem_range
    (hc : c ∈ range (relativeToAbsolute ℚ X ℚ ((𝓡∂ 4).boundary X) 2)) :
    ∃! q, IsCupSquare oX c q := by
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_halfSpace (m := 3) oX
  obtain ⟨a, rfl⟩ := hc
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  exact ⟨_, ⟨z, φ, hz, rfl, rfl⟩, fun q hq => eq_of_isCupSquare hq ⟨z, φ, hz, rfl, rfl⟩⟩

end FurtherProofs.DInvariant.FurtherTheory

end
