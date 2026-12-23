/-
Smooth 3-manifolds cut along a surface and glued again.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Regluing
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Smooth regluing

An oriented 3-manifold is cut along the middle of a smooth collar and glued again after a
diffeomorphism of the surface.

## Main definitions

* `InstantonKnot.IsSmoothlyReglued`: the smooth form of `InstantonKnot.IsReglued`.
-/

open scoped Manifold ContDiff
open Set Topology

namespace FurtherProofs.InstantonKnot

variable {S Y Z : Type*}
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) 1 Y]
  [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) 1 Z]

/-- The oriented manifold `Z` is `Y` cut along the middle of the smooth collar `u` and glued again
after the diffeomorphism `φ`, by the bijection `Ψ`, which is smooth and keeps the orientation off
the middle. -/
structure IsSmoothlyReglued (o : Manifold.Orientation (𝓡 3) Y) (o' : Manifold.Orientation (𝓡 3) Z)
    (u : S × ℝ → Y) (v : S × ℝ → Z) (φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S) (Ψ : Y ≃ Z) : Prop
    extends IsReglued u v φ.toHomeomorph Ψ where
  isLocalDiffeomorph_source : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u
  isLocalDiffeomorph_target : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ v
  isLocalDiffeomorphAt : ∀ y ∉ range fun p => u (p, 0), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ y
  preservesAt : ∀ y ∉ range fun p => u (p, 0), o.PreservesAt o' Ψ y

/-- A manifold is cut along a surface and glued again as it was. -/
theorem IsSmoothlyReglued.refl (o : Manifold.Orientation (𝓡 3) Y) {u : S × ℝ → Y}
    (hu : IsOpenEmbedding u) (hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u) :
    IsSmoothlyReglued o o u u (.refl (𝓡 2) S ∞) (.refl Y) :=
  { IsReglued.refl hu with
    isLocalDiffeomorph_source := hs
    isLocalDiffeomorph_target := hs
    isLocalDiffeomorphAt := fun y _ => (Diffeomorph.refl (𝓡 3) Y ∞).isLocalDiffeomorph y
    preservesAt := fun y _ => o.preservesAt_id y }

end FurtherProofs.InstantonKnot
