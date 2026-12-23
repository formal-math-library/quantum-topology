import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Stabilisations of simply connected bordisms

Removing the centre of a four-dimensional ball does not change the fundamental group, and the two
punctured pieces of a sum meet in a punctured four-space, so the sum of simply connected bordisms
is simply connected; in particular stabilisations are.
-/

open Set Function Topology Metric Module

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.HandleCalculus

/-- An injective local diffeomorphism on an open set embeds it openly. -/
theorem isOpenEmbedding_domRestrict {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 4) M] [ChartedSpace (EuclideanHalfSpace 4) N] {f : M → N}
    {U : Set M} (hU : IsOpen U) (hf : IsLocalDiffeomorphOn (𝓡∂ 4) (𝓡∂ 4) ∞ f U)
    (hfi : InjOn f U) : IsOpenEmbedding (U.domRestrict f) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuousOn_iff_continuous_domRestrict.1 fun x hx =>
      (hf ⟨x, hx⟩).contMDiffAt.continuousAt.continuousWithinAt)
    (fun x y e => Subtype.ext (hfi x.2 y.2 e)) fun V hV => isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [domRestrict_apply, ← hf.isLocalHomeomorphOn.map_nhds_eq x.2]
  refine Filter.mem_map.2 (Filter.mem_of_superset
    ((hU.isOpenMap_subtype_val V hV).mem_nhds ⟨x, hx, rfl⟩) ?_)
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, hy, rfl⟩

end FurtherProofs.DInvariant.HandleCalculus
