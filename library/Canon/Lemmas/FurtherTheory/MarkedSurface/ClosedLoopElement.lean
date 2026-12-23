/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MarkedSurface.BandGraph.LoopElementUnique
import Canon.Lemmas.MarkedSurface.BandGraph.LoopPathExists

/-!
# Every closed loop has one element

On a surface whose marked points lie on the boundary every closed loop, with any number of
contractible kinks, has exactly one loop element: a loop that does not contract is homotopic to
one that follows a closed path of triangles.

## Main results

* `FurtherTheory.existsUnique_isLoopElement_closedLoop`: existence and uniqueness.
-/

open Cluster ClusterAlgebra MarkedSurface
open scoped Manifold

noncomputable section

namespace FurtherTheory

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*} {T : ι → Arc (𝓡∂ 2) M}
  {P F : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]

/-- **Every closed loop has exactly one element**, whatever its number of kinks. -/
theorem existsUnique_isLoopElement_closedLoop (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S)
    (R : Realisation o T) (S₀ : SemifieldSeed P F ι)
    (ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})) (k : ℕ) :
    ∃! z : F, IsLoopElement R S₀ ζ k z := by
  by_cases hζ : ζ.Nullhomotopic
  · exact ⟨(-1) ^ k * (-2), (isLoopElement_iff_of_nullhomotopic hbd hζ k _).2 rfl,
      fun z hz => (isLoopElement_iff_of_nullhomotopic hbd hζ k z).1 hz⟩
  · obtain ⟨d, c, η, hη, hc⟩ := R.exists_followsLoop_of_not_nullhomotopic hζ
    obtain ⟨z, hz, -⟩ := hc.existsUnique_isLoopElement (S₀ := S₀) hbd k
    exact existsUnique_of_exists_of_unique ⟨z, hz.of_homotopic hη.symm⟩ fun a b ha hb =>
      ha.unique hb

end FurtherTheory

end
