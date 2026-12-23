/-
Families of stages of ribbon graphs over a surface.
-/
import Canon.Lemmas.RibbonGraph.Surface.Locality.Invariance

/-!
# Families of stages of ribbon graphs over a surface

The proofs move a ribbon graph in `M × [0, 1]` through a family of stages, which stands still near
the ends of the ribbon graph.  An official isotopy, `RibbonGraphB.SurfaceDiagram.IsIsotopy`, moves
only the points inside a ball, which may touch the ends.  If it stands still near the ends, it is
the same as a family of stages that moves only the points inside a ball.

## Main result

* `Published2.Links.SurfaceIsotopy.isIsotopy_iff`
-/

open CategoryTheory Filter FurtherNotions.CouponTurn RibbonGraphB Set TopologicalSpace
open scoped ContDiff Manifold Topology

universe v u

namespace Published2.Links.SurfaceIsotopy

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- **Families of stages.**  A family of maps that stands still near the ends is an official isotopy
from `S` to `S'` exactly when it is a family of stages of `S` that moves only points inside a ball
and leads from `S` to `S'`. -/
theorem isIsotopy_iff {S S' : SurfaceDiagram U A B} {H : ℝ → M × ℝ → M × ℝ}
    (hH : ∀ top, ∀ a ∈ (if top then B else A).pts,
      ∀ᶠ q in 𝓝 ((a.1.proj, level top) : M × ℝ), ∀ t, H t q = q) :
    SurfaceDiagram.IsIsotopy H S S' ↔ S.IsStageFamily H ∧
      (∃ K : Set (M × ℝ), Nonempty (K ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        K ⊆ closure (U : Set M) ×ˢ Icc (0 : ℝ) 1 ∧ ∀ t, ∀ q ∉ interior K, H t q = q) ∧
      forgetParameters S'.figure = forgetParameters (S.figure.mapSpace (H 1)) :=
  ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨h1, h2, hH, h4⟩, h3, h5⟩,
    fun ⟨h, h3, h5⟩ => ⟨h.contMDiff, h.zero, h3, h.stage, h5⟩⟩

end Published2.Links.SurfaceIsotopy
