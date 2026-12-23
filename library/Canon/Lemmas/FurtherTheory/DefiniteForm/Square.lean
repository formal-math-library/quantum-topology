/-
Squares of the classes of a compact four-manifold that lift relative to the boundary.
-/
import Canon.AlgebraicTopology.RelativeToAbsolute
import Canon.Lemmas.FloerAnalysis.SpinCFour.Algebra
import Canon.Lemmas.NegativeDefiniteFilling.Components.FundamentalCycle
import Canon.Lemmas.NegativeDefiniteFilling.CupSquare

/-!
# The square of a class with a relative lift

On a compact oriented four-manifold `X` a class of `H²(X; ℚ)` has a square exactly when it comes
from `H²(X, ∂X; ℚ)`, and then it has only one.

## Main results

* `FurtherTheory.eq_of_isCupSquare`, `FurtherTheory.existsUnique_isCupSquare_of_mem_range`.
* `FurtherTheory.eq_zero_of_isCupSquare_zero`.
* `FurtherTheory.exists_isCupSquare_iff`.
-/

open scoped Manifold ContDiff
open Set AlgebraicTopology FloerAnalysis

noncomputable section

namespace FurtherTheory

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}
  {c : relativeCohomology ℚ X ℚ (∅ : Set X) 2}

/-- A class with a square comes from the classes relative to the boundary. -/
theorem mem_range_of_isCupSquare {q : ℚ} (h : IsCupSquare oX c q) :
    c ∈ range (relativeToAbsolute ℚ X ℚ ((𝓡∂ 4).boundary X) 2) := by
  obtain ⟨-, φ, -, hφ, -⟩ := h
  exact ⟨Submodule.Quotient.mk φ, hφ⟩

/-- The class zero has no square but zero. -/
theorem eq_zero_of_isCupSquare_zero {q : ℚ} (h : IsCupSquare oX 0 q) : q = 0 := by
  obtain ⟨z, -, hq⟩ := h.eq_cupValue
  exact (hq 0 (map_zero _)).symm.trans (by simp [cupValue])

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

/-- The classes that have a square are those that come from the classes relative to the
boundary. -/
theorem exists_isCupSquare_iff :
    (∃ q, IsCupSquare oX c q) ↔
      c ∈ range (relativeToAbsolute ℚ X ℚ ((𝓡∂ 4).boundary X) 2) :=
  ⟨fun ⟨_, h⟩ => mem_range_of_isCupSquare h,
    fun h => (existsUnique_isCupSquare_of_mem_range oX h).exists⟩

end FurtherTheory

end
