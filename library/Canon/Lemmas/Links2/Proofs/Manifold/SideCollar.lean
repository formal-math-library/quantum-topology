import Canon.Manifold.BicollarSide
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Sides

/-!
# Collars of the boundary surface of a region

`Canon.IsSideCollar C U` says that `C : F × ℝ → X` is a collar, on both sides, of the boundary of
an open set `U` of a 3-manifold, with `U` on the side of the negative levels.  It is the official
notion `Manifold.IsBicollarBounding` for surfaces in 3-manifolds.

## Main result

* `Published2.Links.Manifold.isSideCollar_iff`
-/

open scoped ContDiff Manifold

namespace Published2.Links.Manifold

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- **Collars on both sides.**  For every surface `F`, every map `C` of `F × ℝ` to a 3-manifold and
every subset `U`, the map is a collar with `U` on its negative side exactly when it is an official
bicollar bounding `U`. -/
theorem isSideCollar_iff {C : F × ℝ → X} {U : Set X} :
    Canon.IsSideCollar C U ↔ Manifold.IsBicollarBounding (𝓡 2) (𝓡 3) C U :=
  ⟨fun h => ⟨h.isLocalDiffeomorph, h.injective, h.isOpen, h.frontier_eq, h.mem_iff⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.2.2, h.2.2.1, h.2.2.2.1⟩⟩

end Published2.Links.Manifold
