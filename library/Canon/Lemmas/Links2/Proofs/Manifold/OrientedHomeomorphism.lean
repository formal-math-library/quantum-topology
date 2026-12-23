import Canon.Bridge.Proofs.Manifold.OrientedHomeomorph
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Continuous maps that preserve orientation

`Canon.IsTopologicallyOrientationPreserving` reads from the local degree in charts whether a
continuous map of oriented manifolds preserves orientation.  It is meant for homeomorphisms and for
open embeddings.  For a homeomorphism it is `Manifold.Orientation.HomeomorphPreserves`; for an open
embedding it says the same of the homeomorphism onto the image.

## Main results

* `isTopologicallyOrientationPreserving_iff`: the two notions agree for homeomorphisms.
* `isTopologicallyOrientationPreserving_iff_of_isOpenEmbedding`: an open embedding preserves
  orientation exactly when the homeomorphism onto its image does.
-/

open Topology
open scoped Manifold

namespace Published2.Links.OrientedHomeomorphism

variable {n : ℕ} {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

/-- A homeomorphism of oriented manifolds of the same dimension has local degree `+1` in charts at
every interior point exactly when it preserves orientation in the official sense, for all
orientations of the two manifolds, which may have boundary or corners. -/
theorem isTopologicallyOrientationPreserving_iff (o : Canon.ManifoldOrientation I M)
    (o' : Canon.ManifoldOrientation J N) (h : M ≃ₜ N) :
    Canon.IsTopologicallyOrientationPreserving o o' h ↔
      (Manifold.Orientation.ofOther o).HomeomorphPreserves (Manifold.Orientation.ofOther o') h :=
  (Manifold.Orientation.ofOther o).homeomorphPreserves_toOther_iff (Manifold.Orientation.ofOther o')
    h

/-- An open embedding of oriented manifolds of the same dimension has local degree `+1` in charts
at every interior point exactly when the homeomorphism onto its image, an open subset with the
orientation of the ambient manifold, preserves orientation in the official sense. -/
theorem isTopologicallyOrientationPreserving_iff_of_isOpenEmbedding
    (o : Canon.ManifoldOrientation I M) (o' : Canon.ManifoldOrientation J N) {f : M → N}
    (hf : IsOpenEmbedding f) :
    Canon.IsTopologicallyOrientationPreserving o o' f ↔
      (Manifold.Orientation.ofOther o).HomeomorphPreserves
        ((Manifold.Orientation.ofOther o').restrictOpens ⟨Set.range f, hf.isOpen_range⟩)
        hf.toHomeomorph := by
  rw [← Manifold.Orientation.homeomorphPreserves_toOther_iff]
  exact ⟨fun h => ⟨hf.toHomeomorph.continuous, h.2⟩, fun h => ⟨hf.continuous, h.2⟩⟩

end Published2.Links.OrientedHomeomorphism
