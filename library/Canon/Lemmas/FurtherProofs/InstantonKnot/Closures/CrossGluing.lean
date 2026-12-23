/-
Two 3-manifolds cut along a surface each and glued crosswise.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Regluing
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Crosswise gluing

Excision compares the Floer homology of two closed 3-manifolds, cut along two copies of one surface,
with that of the manifold in which the sides of the cuts are joined crosswise.

## Main definitions

* `InstantonKnot.IsCrossGluing`: two manifolds cut along a surface each and glued crosswise.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S Y₁ Y₂ Z : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₁]
  [TopologicalSpace Y₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₂]
  [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]

/-- By the bijection `Ψ` the manifold `Z` is made of `Y₁` and `Y₂`, cut along the middles of the
collars `u₁` and `u₂` of one surface and glued crosswise: the collar `v₁` of `Z` begins in `Y₁` and
ends in `Y₂`, and `v₂` begins in `Y₂` and ends in `Y₁`. -/
structure IsCrossGluing [IsManifold (𝓡 3) 1 Y₁] [IsManifold (𝓡 3) 1 Y₂] [IsManifold (𝓡 3) 1 Z]
    (o₁ : Manifold.Orientation (𝓡 3) Y₁) (o₂ : Manifold.Orientation (𝓡 3) Y₂)
    (o : Manifold.Orientation (𝓡 3) Z) (u₁ : S × ℝ → Y₁) (u₂ : S × ℝ → Y₂) (v₁ v₂ : S × ℝ → Z)
    (Ψ : Y₁ ⊕ Y₂ ≃ Z) : Prop where
  isReglued : IsReglued
    (fun q : (S ⊕ S) × ℝ => Sum.map (fun p => u₁ (p, q.2)) (fun p => u₂ (p, q.2)) q.1)
    (fun q => Sum.elim (fun p => v₁ (p, q.2)) (fun p => v₂ (p, q.2)) q.1)
    (Homeomorph.sumComm S S) Ψ
  isLocalDiffeomorph_left : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u₁
  isLocalDiffeomorph_right : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u₂
  isLocalDiffeomorph_fst : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ v₁
  isLocalDiffeomorph_snd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ v₂
  isLocalDiffeomorphAt_inl : ∀ y ∉ range (fun p => u₁ (p, 0)),
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun x => Ψ (.inl x)) y
  isLocalDiffeomorphAt_inr : ∀ y ∉ range (fun p => u₂ (p, 0)),
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun x => Ψ (.inr x)) y
  preservesAt_inl : ∀ y ∉ range (fun p => u₁ (p, 0)), o₁.PreservesAt o (fun x => Ψ (.inl x)) y
  preservesAt_inr : ∀ y ∉ range (fun p => u₂ (p, 0)), o₂.PreservesAt o (fun x => Ψ (.inr x)) y

end FurtherProofs.InstantonKnot
