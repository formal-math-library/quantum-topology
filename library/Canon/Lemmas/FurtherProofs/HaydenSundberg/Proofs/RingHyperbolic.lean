/-
The fused knot and its rings form a hyperbolic link.
-/
import Canon.Bridge.Proofs.Hyperbolic.Knot
import Canon.Bridge.Proofs.Knot.SphereCarrier
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.RingDrilling.Angles
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.RingDrilling.Complement
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Rings.GridRun
import Canon.Lemmas.FurtherProofs.HaydenSundberg.TwistSphere

/-!
# The hyperbolic link of the fused knot and its rings

The fused knot and its rings are the link of a grid diagram, whose complement is glued from `43`
ideal tetrahedra of a complete hyperbolic structure.

## Main results

* `FurtherProofs.HaydenSundberg.isHyperbolic_ringLink_ringedKnot`
-/

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- The arcs of the grid diagram in the join of two cycles. -/
theorem joinEdges_ringedGrid : ringedGrid.joinEdges = RingDrilling.gridEdges := by
  decide +kernel

/-- **The smooth fused knot and its rings form a hyperbolic link** of the 3-sphere. -/
theorem isHyperbolic_ringLink_ringedKnot :
    (ringLink isTwistSites_ringSite.toSphere
      (disjoint_carrier_toSphere disjoint_ringedKnot)).IsHyperbolic := by
  obtain ⟨v, hv⟩ := RingDrilling.exists_hasHyperbolicVolume_idealTable
  obtain ⟨e, he⟩ := exists_isotopicB_ringedGrid
  obtain ⟨f⟩ := (Knot.Link.isotopic_toSphere_iff.2 he).nonempty_homeomorph_complement
  obtain ⟨g⟩ := ringedGrid.nonempty_homeomorph_compl_link
  obtain ⟨h⟩ := RingDrilling.nonempty_homeomorph_space joinEdges_ringedGrid
  rw [Knot.sphereImage_eq_carrier_ofPeriodOne ringedGrid.link e] at g
  rw [← toSphere_ringLink isTwistSites_ringSite disjoint_ringedKnot]
  exact Knot.Link.isHyperbolic_of_hasHyperbolicVolume
    (hv.congr ((f.trans (g.trans h)).symm))

end FurtherProofs.HaydenSundberg

end
