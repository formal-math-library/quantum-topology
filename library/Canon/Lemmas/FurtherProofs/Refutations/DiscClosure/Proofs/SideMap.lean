/-
The map of a side of a manifold to a closure of its sutured copy.
-/
import Canon.Bridge.Proofs.Sutured.PieceBridge.Copy
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CappedGenus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.ClosureOrientation

/-!
# Sides in closures

A sutured manifold is a copy of the side of a function on a manifold without boundary.  So this side
has a map to the closures of the sutured manifold.

## Main definitions

* `FurtherProofs.DiscClosure.sideMap`: this map.

## Main results

* `FurtherProofs.DiscClosure.isLocalDiffeomorphAt_sideMap`
-/

open Set Function Topology Filter Sutured FurtherProofs.InstantonKnot
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DiscClosure

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o₀ : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} {e : M → N}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}

/-- The interior points of the copy are those off the edge. -/
theorem isInteriorPoint_iff (hc : γ.IsSideCopy o₀ h s e) (x : M) :
    (𝓡∂ 3).IsInteriorPoint x ↔ 0 < h (e x) := by
  have h1 : 0 ≤ h (e x) := hc.range_eq.subset (mem_range_self x)
  rw [← not_iff_not, ← (𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint, not_lt]
  refine ⟨fun hx => (hc.image_boundary.subset ⟨x, hx, rfl⟩).le, fun hx => ?_⟩
  obtain ⟨x', hx', hxx'⟩ := hc.image_boundary.superset (hx.antisymm h1)
  exact hc.isEmbedding.injective hxx' ▸ hx'

variable [Nonempty M] (C : γ.Closure oY)

/-- The map of the side to the closure. -/
def sideMap (e : M → N) (y : N) : Y := C.inclM (invFun e y)

variable {C}

/-- The map of the side on the points of the copy. -/
theorem sideMap_apply (hc : γ.IsSideCopy o₀ h s e) (x : M) : sideMap C e (e x) = C.inclM x :=
  congrArg C.inclM (leftInverse_invFun hc.isEmbedding.injective x)

/-- Every point of the side has a copy, which goes to the same point of the closure. -/
theorem exists_sideMap_eq (hc : γ.IsSideCopy o₀ h s e) {y : N} (hy : 0 ≤ h y) :
    ∃ x, e x = y ∧ sideMap C e y = C.inclM x := by
  obtain ⟨x, rfl⟩ := hc.range_eq.superset hy
  exact ⟨x, rfl, sideMap_apply hc x⟩

/-- The map of the side is continuous. -/
theorem continuousOn_sideMap (hc : γ.IsSideCopy o₀ h s e) :
    ContinuousOn (sideMap C e) {y | 0 ≤ h y} := by
  refine C.inclM.continuous.comp_continuousOn (hc.isEmbedding.isInducing.continuousOn_iff.2
    (continuousOn_id.congr fun y hy => ?_))
  exact invFun_eq (hc.range_eq.superset hy)

/-- **The map of the side to the closure** is a local diffeomorphism off the edge. -/
theorem isLocalDiffeomorphAt_sideMap (hc : γ.IsSideCopy o₀ h s e) {y : N} (hy : 0 < h y) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (sideMap C e) y := by
  obtain ⟨x, rfl, hx⟩ := exists_sideMap_eq (C := C) hc hy.le
  have h1 := (isInteriorPoint_iff hc x).2 hy
  exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
    ((hc.preservesAt x h1).isLocalDiffeomorphAt h1 (.of_forall hc.contMDiff))
    (isLocalDiffeomorphAt_inclM C h1) (.of_forall (sideMap_apply hc))

end FurtherProofs.DiscClosure

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
