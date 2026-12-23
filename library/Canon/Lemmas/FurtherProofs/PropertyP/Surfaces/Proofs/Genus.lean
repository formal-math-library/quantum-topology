/-
The genus and the fundamental group of a closed connected oriented surface.
-/
import Canon.Lemmas.FurtherTheory.OddTheory.SurfaceHomology
import Canon.Lemmas.Surface.StandardGroup
import Canon.Surface.Basic.Witnesses.TorusNotSphere

/-!
# The genus of a closed surface

## Main results

* `FurtherProofs.PropertyP.exists_isOfType`: a closed connected oriented surface has a genus.
* `FurtherProofs.PropertyP.nonempty_fundamentalGroup_mulEquiv`: its fundamental group.
-/

open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

/-- A closed connected oriented surface has a genus. -/
theorem exists_isOfType {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ConnectedSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) : ∃ n : ℕ, Surface.IsOfType S n 0 0 := by
  obtain ⟨n, hn⟩ := FurtherTheory.OddTheory.exists_isOfType_connectedComponent
    { carrier := S, orientation := o } (Classical.arbitrary S)
  exact ⟨n, hn.of_homeomorph ((Homeomorph.setCongr
    (PreconnectedSpace.connectedComponent_eq_univ _)).trans (Homeomorph.Set.univ S))⟩

/-- The fundamental group of a closed surface of genus `n`. -/
theorem nonempty_fundamentalGroup_mulEquiv {S : Type*} [TopologicalSpace S] {n : ℕ}
    (hS : Surface.IsOfType S n 0 0) (x : S) :
    Nonempty (FundamentalGroup S x ≃* PresentedGroup {Surface.surfaceRelator n}) := by
  obtain ⟨e⟩ := hS.nonempty_homeomorph_standard
  obtain ⟨E⟩ := Surface.nonempty_fundamentalGroup_standard_mulEquiv n (e x)
  exact ⟨(MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective e x)).trans E⟩

end FurtherProofs.PropertyP
