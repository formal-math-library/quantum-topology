/-
The octahedral state sum of a fundamental shadow link.
-/
import Canon.Lemmas.TuraevViro.LevelThreeFactor
import Canon.TuraevViro.Invariant
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.CellHomeomorph
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.ExteriorComplement
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.Independence
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.OctahedralStateSum
import Canon.Lemmas.Topology.FundamentalShadowLink.ModelSpace

/-!
# The octahedral state sum of a fundamental shadow link

The complement of a fundamental shadow link is cut into octahedra. The sum over the colours of
their edges is the `SO(3)` Turaev–Viro state sum of a triangulation of the exterior of the link. At
the roots of unity at which that state sum is an invariant of the exterior, every triangulation has
the same one.

* `Published.Links.OctahedralSum.octahedralSum_eq`: the two state sums agree, for every
  triangulation of every exterior.
* `Published.Links.OctahedralSum.octahedralSum_eq_cellTriangulation`: at every level and every unit,
  for the triangulation by octahedra.
* `Published.Links.OctahedralSum.invariant_eq`: the state sum over all the colours is a multiple.
-/

namespace Published.Links.OctahedralSum

open TuraevViro

variable {r g : ℕ} (D : FundamentalShadowLink g)

/-- The octahedral sum `TuraevViro.ShadowLink.octahedralSum` at `A²` is the `SO(3)` Turaev–Viro
state sum `TuraevViro.GluedTetrahedra.turaevViroSO3` at `A` of the triangulation of the exterior of
the link by octahedra that are cut into tetrahedra, at every level `r ≥ 2`. -/
theorem octahedralSum_eq_cellTriangulation (hr : 2 ≤ r) (A : ℂˣ) :
    ShadowLink.octahedralSum r (A ^ 2) D =
      (ShadowLink.cellTriangulation D).turaevViroSO3 r A :=
  (ShadowLink.turaevViroSO3_octahedralTriangulation r D hr A).symm

variable {M : Type} [TopologicalSpace M] (hM : Manifold3.IsExterior D.link M)
  (T : GluedTetrahedra M) (ho : Odd r) (hr : 3 ≤ r) {A : ℂˣ} (hA : IsPrimitiveRoot A (2 * r))

include hM ho hr hA

/-- The octahedral sum `TuraevViro.ShadowLink.octahedralSum` of a fundamental shadow link is its
`SO(3)` Turaev–Viro invariant: at an odd level `r ≥ 3` and a primitive root `A` of order `2r` it is
the state sum `TuraevViro.GluedTetrahedra.turaevViroSO3` of every triangulation of every exterior of
the link. -/
theorem octahedralSum_eq : ShadowLink.octahedralSum r (A ^ 2) D = T.turaevViroSO3 r A := by
  obtain ⟨e⟩ := hM.nonempty_interior_homeomorph D.isClosedManifold_space
  have : CompactSpace D.Space := inferInstanceAs (CompactSpace (Quot D.Glued))
  have := hM.compactSpace
  obtain ⟨-, _, ⟨_⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1
    (hM.isTopologicalManifold D.isClosedManifold_space)
  let := D.cellChartedSpace
  have := D.t2Space_cellSpace
  have := D.compactSpace_cellSpace
  have := FundamentalShadowLink.connectedSpace_linkCompl D
  let e₀ : ↥(TopManifold.boundary 3 D.CellSpace)ᶜ ≃ₜ ↥D.linkᶜ :=
    (Homeomorph.setCongr (congrArg compl D.boundary_cellSpace)).trans
      (FundamentalShadowLink.interiorHomeomorph D)
  have : ConnectedSpace ↥(TopManifold.boundary 3 D.CellSpace)ᶜ :=
    e₀.symm.surjective.connectedSpace e₀.symm.continuous
  rw [octahedralSum_eq_cellTriangulation D (by omega)]
  exact (T.turaevViroSO3_eq_of_interior_homeomorph ⟨e.trans e₀.symm⟩
    (ShadowLink.cellTriangulation D) ho hr A hA).symm

/-- The state sum `TuraevViro.GluedTetrahedra.invariant` of an exterior of a fundamental shadow link
over all the colours is a multiple of the octahedral sum `TuraevViro.ShadowLink.octahedralSum`,
which is over the even colours. The factor depends on the triangulation only: it is the number of
its admissible colourings of level `3`, divided by `2` for each vertex that is not ideal. -/
theorem invariant_eq : T.invariant r A =
    (T.admissibleColourings 3).card / 2 ^ Nat.card T.Vertex *
      ShadowLink.octahedralSum r (A ^ 2) D := by
  rw [octahedralSum_eq D hM T ho hr hA]
  exact T.turaevViro_eq_card_mul_turaevViroSO3 ho hr hA

end Published.Links.OctahedralSum
