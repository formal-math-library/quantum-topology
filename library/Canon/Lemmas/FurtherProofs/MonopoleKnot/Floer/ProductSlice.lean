/-
The product of a closed surface and the circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.MappingTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Tubes
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.TorusBundle.Existence

/-!
# The product of a closed surface and the circle

The boundary of a tube about a closed surface is the product of the surface and the circle.  It is a
closed oriented three-manifold, with coordinates and with a map to the circle.

## Main result

* `FurtherProofs.MonopoleKnot.exists_productSlice`
-/

open scoped Manifold ContDiff
open Manifold3 (IsMappingTorusMap)
open FurtherProofs.PropertyP (IsCircleMap)

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- **The product of a closed surface and the circle** as an oriented three-manifold. -/
theorem exists_productSlice {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (oS : Manifold.Orientation (𝓡 2) S) {g : ℕ} (hS : Surface.IsOfType S g 0 0) :
    ∃ (M : BordismB.ClosedOrientedManifold 3) (q : S × ℝ → M.carrier)
      (e : M.carrier ≃ₜ S × Circle) (θ : M.carrier → ℂ), ConnectedSpace M.carrier ∧
      IsMappingTorusMap oS (Diffeomorph.refl (𝓡 2) S ∞) M.orientation q ∧
      (∀ s x, e (q (s, x)) = (s, Circle.exp (-(2 * Real.pi * x)))) ∧ IsCircleMap θ ∧
      ∀ s x, θ (q (s, x)) = Complex.exp (2 * Real.pi * x * .I) := by
  have := hS.compactSpace
  have := hS.t2Space
  have := hS.connectedSpace
  obtain ⟨M, q, hq⟩ := Manifold3.exists_closedOrientedManifold_isMappingTorus (d := 2) (by simp) oS
    oS.preserves_diffeomorph_refl
  obtain ⟨e, he⟩ := Join.exists_homeomorph_prod_circle hq
  obtain ⟨θ, hθ, hθq⟩ := exists_height hq
  refine ⟨M, q, e, θ, hq.surjective.connectedSpace hq.isPresentation.continuous, hq, he,
    ⟨hθ, hq.surjective.forall.2 fun p => ?_⟩, hθq⟩
  exact (congrArg norm (hθq p.1 p.2)).trans
    (by exact_mod_cast Complex.norm_exp_ofReal_mul_I (2 * Real.pi * p.2))

end FurtherProofs.MonopoleKnot
