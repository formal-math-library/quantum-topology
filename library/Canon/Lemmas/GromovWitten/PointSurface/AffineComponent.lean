/-
Affine open sets of a curve contain no component of the surface of its points.
-/
import Canon.Lemmas.GromovWitten.PointSurface.OpenSets
import Mathlib.Geometry.Manifold.Complex

/-!
# Affine open sets contain no component

The regular functions on an affine open set of a curve separate its complex points.  On a compact
component of the surface of the points they are constant, so that the component does not lie over
the affine open set.

## Main results

* `GromovWitten.IsPointSurface.exists_notMem_pointsIn`
-/

open CategoryTheory AlgebraicGeometry Set StableMappingClass.Moduli
open StatementNotions.SchemePoints
open scoped Manifold Topology

namespace GromovWitten

/-- **An affine open set of a curve does not contain a component** of the surface of its points. -/
theorem IsPointSurface.exists_notMem_pointsIn {n : ℕ} {N : NodalCurve n}
    {X : Over (Spec (CommRingCat.of ℂ))} {q : N.carrier → analyticPoints X}
    (h : IsPointSurface N q) {U : X.left.Opens} (hU : IsAffineOpen U) (y : N.carrier) :
    ∃ x ∈ connectedComponent y, q x ∉ pointsIn U := by
  by_contra! hy
  have := ChartedSpace.locallyConnectedSpace ℂ N.carrier
  -- a point of an affine open set is determined by the values of the regular functions
  have hq {x} (hx : x ∈ connectedComponent y) : q x = q y := by
    suffices he : evalHom (q x) (hy x hx) = evalHom (q y) (hy y mem_connectedComponent) from
      toHom_injective (by rw [← eq_specMap_evalHom hU _ (hy x hx), he, eq_specMap_evalHom hU])
    ext s
    obtain ⟨F, -, hF⟩ := h.exists_function s
    have h₁ {z} (hz : z ∈ connectedComponent y) : F z = evalHom (q z) (hy z hz) s :=
      (hF z (hy z hz)).2.trans (dif_pos (hy z hz))
    rw [← h₁ hx, ← h₁ mem_connectedComponent]
    exact MDifferentiableOn.apply_eq_of_isPreconnected_isCompact_isOpen (I := 𝓘(ℂ))
      (fun z hz => (hF z (hy z hz)).1.mdifferentiableWithinAt) isPreconnected_connectedComponent
      isClosed_connectedComponent.isCompact isOpen_connectedComponent hx mem_connectedComponent
  have : (𝓝[≠] y).NeBot := ⟨fun hb => by
    have h₁ := (ComplementaryLemmas.order_eq_top_iff (f := fun _ => 1) y).2 (by rw [hb]; trivial)
    exact WithTop.zero_ne_top (((meromorphicOrderAt_const _ 1).trans
      (if_neg one_ne_zero)).symm.trans h₁)⟩
  exact infinite_of_mem_nhds y (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
    ((h.finite_fibre (q y)).subset fun _ => hq)

end GromovWitten
