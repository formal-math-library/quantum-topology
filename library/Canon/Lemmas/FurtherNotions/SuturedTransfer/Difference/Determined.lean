import Canon.Lemmas.FurtherNotions.SuturedTransfer.Difference.OneBasePoint

/-!
# The difference of two systems of orientations

On a balanced diagram with a connected surface and two or more circles in each family, two systems
of orientations have a difference, and it is determined at the `Spin^c` structures of the
generators.

## Main results

* `FurtherNotions.SuturedTransfer.exists_isDifference_unique`: existence and uniqueness.
-/

open scoped Manifold ContDiff
open Set Sutured HeegaardFloer
open SurfaceFloerData (IsDifference)

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [ConnectedSpace D.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}

/-- **Two systems of orientations have exactly one difference** at every `Spin^c` structure with a
generator. -/
theorem exists_isDifference_unique (hd : 2 ≤ D.size) (or or' : T.Orientations) :
    ∃ δ : γ.Spinc → C(OnePoint ((𝓡∂ 3).interior M), Circle) →* ℤˣ, IsDifference or or' δ ∧
      ∀ δ', IsDifference or or' δ' →
        ∀ (x : D.Generator) (s : γ.Spinc), D.IsGeneratorSpinc x s → δ' s = δ s :=
  let ⟨δ, hδ⟩ := exists_isDifference_of_connected hd or or'
  ⟨δ, hδ, fun _ h x _ hs => isDifference_unique h hδ hs fun _ hP =>
    exists_loop_of_isPeriodicDomain hd x hP⟩

end FurtherNotions.SuturedTransfer

end
