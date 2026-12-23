/-
The values of the first Chern classes of the structures with non-zero monopole homology.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps
import Canon.MonopoleFloer.SuturedHomology

/-!
# Monopole homology measures surfaces

The first Chern class of a spin-c structure assigns a number to each surface of a closed
three-manifold.  The structures whose monopole group does not vanish bound the genus of surfaces.

## Main definition

* `MonopoleKnot.IsChernFunction N o w K`: the function `K` gives the values of such a class.
-/

open scoped Manifold ContDiff Polynomial TensorProduct
open MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open PropertyP (IsCircleMap)

/-- The function `K` gives the values of the first Chern class of a structure whose monopole group
does not vanish with complex coefficients.  No bundle is chosen, so the curve `w` plays no part. -/
def IsChernFunction (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] (o : Manifold.Orientation (𝓡 3) N) (_w : Set N) (K : (N → ℂ) → ℂ) :
    Prop :=
  ∃ (_ : T2Space N) (_ : CompactSpace N) (s : Manifold.VectorFieldClass (𝓡 3) N)
    (A : ModuleCat.{0} ℤ[X]), IsCheckHomology o s A ∧ Nontrivial (ℂ ⊗[ℤ] A) ∧
      ∀ θ, IsCircleMap θ → ∃ k : ℤ, HasChernValue o s θ k ∧ K θ = k

end FurtherProofs.MonopoleKnot
