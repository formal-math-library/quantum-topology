import Canon.Lemmas.FloerAnalysis.CONT.Transport.SymmetricMap
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Order.CompletePartialOrder

/-!
# Tori under a biholomorphism of surfaces

A biholomorphism that carries one family of subsets to another, up to a numbering, carries the
product torus of the first to that of the second.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Sutured.image_torus_symMap`: the image of the torus.
-/

open scoped Manifold ContDiff Topology

open Set Filter

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Sutured

open HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.Transport

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d : ℕ} {σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'} {a : Fin d → Set S} {a' : Fin d → Set S'}
  {π : Equiv.Perm (Fin d)}

/-- The torus goes onto the torus. -/
theorem image_torus_symMap (ha : ∀ k, a' k = σ '' a (π k)) :
    realDiffeomorph (symMap (d := d) σ) '' torus a = torus a' :=
  subset_antisymm (mapsTo_iff_image_subset.1 (mapsTo_symMap ha))
    fun x hx => ⟨_, mapsTo_symMap_symm ha hx, (symMap σ).apply_symm_apply x⟩

end FurtherProofs.DInvariant.FarFloer.Sutured
