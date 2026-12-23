import Canon.Lemmas.Sutured.CappedDiagram.Counts
import Canon.Published3.HeegaardFloer.HatCountedClass

/-!
# Classes counted by the hat differential: two versions that agree

For a capped balanced diagram the library says by `Sutured.BalancedDiagram.Capping.IsCountedHat`
that a class of Whitney disks on the closed surface is counted by the hat differential. This is the
official `Published3.IsHatCounted` with the basepoint in the cap.

## Main results

* `Published3.Links.isCountedHat_iff_isHatCounted`
-/

open HeegaardFloer Set
open scoped Manifold ContDiff

namespace Published3.Links

/-- **Classes counted by the hat differential** of a capped balanced diagram are the official
ones of the closed surface, with the circles of the diagram and the basepoint in the cap. -/
theorem isCountedHat_iff_isHatCounted {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {γ : Sutured.SuturedManifold o}
    {D : Sutured.BalancedDiagram γ} [Nonempty D.Surface] {K : Set D.Surface} {C : D.Capping K}
    {x y : SymmetricProductSpace C.Closed D.size}
    (φ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper)) x y) :
    C.IsCountedHat φ ↔ IsHatCounted (range ∘ C.lower) (range ∘ C.upper) ![C.base] φ :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨fun μ => ⟨h2 μ, fun h => h ▸ h1⟩, h3⟩,
    fun ⟨h, h3⟩ => ⟨(h 1).2 rfl, fun μ => (h μ).1, h3⟩⟩

end Published3.Links
