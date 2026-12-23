/-
Knot groups have unique products.
-/
import Canon.Bridge.Proofs.Knot.ExteriorIrreducible
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.GroupTheory.TreeSpelling.UniqueProds
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.TubeExteriorBoundary
import Canon.Lemmas.FurtherProofs.KnotContact.Group.Proofs.Indicable

/-!
# Knot groups have unique products

The exterior of a knot in the three-sphere is a compact irreducible 3-manifold with boundary, and it
lies in `ℝ³` when the projection is from a point of the knot.  So the group of the knot is locally
indicable.

## Main results

* `Knot.Link.isLocallyIndicable_fundamentalGroup`, `Knot.Link.uniqueProds_fundamentalGroup`.
-/

open Set Topology Metric
open scoped Manifold ContDiff

namespace Knot.Link

variable (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)

/-- The group of a knot in the three-sphere is locally indicable. -/
theorem isLocallyIndicable_fundamentalGroup (x : K.complement) :
    TreeSpelling.IsLocallyIndicable (FundamentalGroup K.complement x) := by
  obtain ⟨T⟩ := Tube.nonempty_sphere K
  have := isCompact_iff_compactSpace.1 T.isCompact_exterior
  have := pathConnectedSpace_complement_knot K
  have : ConnectedSpace T.exterior :=
    (Function.RightInverse.surjective T.exteriorRetraction_exteriorInclusion).connectedSpace
      T.exteriorRetraction.continuous
  have hne : (TopManifold.boundary 3 T.exterior).Nonempty := by
    have hz : T 0 (0, 1) ∈ T.boundaryTorus 0 := ⟨(0, 1), ⟨mem_univ _, by simp⟩, rfl⟩
    exact ⟨⟨_, T.boundaryTorus_subset_exterior 0 hz⟩, T.mem_boundary_exterior hz⟩
  -- projection from a point of the knot
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have hδ : IsLocalHomeomorphOn (fun y : T.exterior => stereographic' 3 (K 0 0) y)
      (TopManifold.boundary 3 T.exterior)ᶜ := by
    refine IsLocalHomeomorphOn.comp (g := stereographic' 3 (K 0 0))
      (t := (stereographic' 3 (K 0 0)).source) (fun x hx => ⟨_, hx, rfl⟩)
      ((Manifold3.isLocalHomeomorphOn_val T.exterior).mono fun y hy => ?_) fun y _ => ?_
    · rw [mem_compl_iff, T.boundary_exterior, ← T.frontier_exterior] at hy
      exact by_contra fun h => hy ⟨subset_closure y.2, h⟩
    · rw [stereographic'_source]
      exact fun h => (K.mem_complement _).1 (T.exterior_subset_coe_complement y.2) 0 0 h.symm
  let y := T.exteriorRetraction x
  refine (Manifold3.isLocallyIndicable_fundamentalGroup T.isOrientableManifold_exterior
    T.isIrreducible_exterior_other.toManifold3 hne hδ y).of_injective
    ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x (T.exteriorHomotopyEquiv y)).trans
      (FundamentalGroup.mulEquivOfHomotopyEquiv T.exteriorHomotopyEquiv y).symm).toMonoidHom
    (MulEquiv.injective _)

/-- The group of a knot in the three-sphere has unique products. -/
theorem uniqueProds_fundamentalGroup (x : K.complement) :
    UniqueProds (FundamentalGroup K.complement x) :=
  (K.isLocallyIndicable_fundamentalGroup x).uniqueProds

end Knot.Link
