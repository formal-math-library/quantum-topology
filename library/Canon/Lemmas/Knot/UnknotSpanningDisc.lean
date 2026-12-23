/-
The spanning disc of the unknot in the exterior of the standard tube.
-/
import Canon.Lemmas.Manifold3.BoundaryIncompressible
import Canon.Lemmas.Manifold3.BoundaryParallel
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.Manifold3.UnknotExterior
import Canon.Lemmas.Surgery.UnknotSurgery
import Canon.Lemmas.Knot.TubeExteriorBoundary

/-!
# The spanning disc of the unknot

The unknot of `S³` is the great circle `x₂ = x₃ = 0`, and `Knot.SphereTube.tube 0` is its standard
tube.  The exterior of this tube is the solid torus `x₂² + x₃² ≥ 1/2`; the disc `x₃ = 0`,
`x₂ > 0` spanned by the unknot meets it in the spanning disc of the exterior, whose boundary is
the parallel `t ↦ tube 0 0 (t, 1)` of the tube.

## Main statements

* `Knot.SphereTube.isProperSubmanifold_spanningDisc`, `Knot.SphereTube.nonempty_spanningDisc`,
  `Knot.SphereTube.isTwoSided_spanningDisc`, `Knot.SphereTube.isPi1Injective_spanningDisc`,
  `Knot.SphereTube.isLoopIncompressible_spanningDisc`,
  `Knot.SphereTube.isBoundaryIncompressible_spanningDisc`: the spanning disc is a properly
  embedded surface of the exterior of the tube, not empty, two-sided, injective on fundamental
  groups, incompressible and boundary-incompressible.
* `Knot.SphereTube.isCompact_spanningDisc`,
  `Knot.SphereTube.not_isBoundaryParallelRel_spanningDisc`: it is compact and not
  boundary-parallel.
* `Knot.SphereTube.isEssentialDisc_spanningDisc`: it is an essential disc of the exterior.
* `Knot.SphereTube.boundary_exterior`: the boundary torus of the tube is the boundary of the
  exterior as a topological `3`-manifold.
* `Knot.SphereTube.image_spanningDisc_inter_boundaryTorus`: it meets the boundary torus exactly
  in the parallel of the tube.
-/

open Metric Manifold3

namespace Knot.SphereTube

/-- The exterior of the standard tube of the great circle is the solid torus
`x₂² + x₃² ≥ 1/2` of `S³`. -/
noncomputable def exteriorHomeomorph : (tube 0).exterior ≃ₜ UnknotExterior.carrier :=
  Homeomorph.setCongr Surgery.Unknot.exterior_tube_zero

/-- The spanning disc of the unknot in the exterior of its standard tube: the points of the
exterior with `x₃ = 0` and `x₂ > 0`. -/
def spanningDisc : Set (tube 0).exterior := {y | y.1.1 3 = 0 ∧ 0 < y.1.1 2}

theorem coe_exteriorHomeomorph (y : (tube 0).exterior) : (exteriorHomeomorph y).1 = y.1 := rfl

theorem exteriorHomeomorph_image_spanningDisc :
    exteriorHomeomorph '' spanningDisc = UnknotExterior.spanningDisc :=
  UnknotExterior.image_eq_of_forall_mem_iff exteriorHomeomorph fun _ => Iff.rfl

theorem exteriorHomeomorph_image_boundaryTorus :
    exteriorHomeomorph '' (Subtype.val ⁻¹' (tube 0).boundaryTorus 0) = UnknotExterior.boundary := by
  refine UnknotExterior.image_eq_of_forall_mem_iff exteriorHomeomorph fun y => ?_
  rw [Set.mem_preimage, Surgery.Unknot.boundaryTorus_tube_zero]
  exact Iff.rfl

/-- The boundary of the exterior of the standard tube of the great circle, as a `3`-dimensional
manifold, is the boundary torus of the tube. -/
theorem boundary_exterior :
    TopManifold.boundary 3 (tube 0).exterior = Subtype.val ⁻¹' (tube 0).boundaryTorus 0 :=
  (tube 0).boundary_exterior_knot

/-- The spanning disc of the unknot is compact. -/
theorem isCompact_spanningDisc : IsCompact spanningDisc := by
  have h := UnknotExterior.isCompact_spanningDisc.image exteriorHomeomorph.symm.continuous
  rwa [← exteriorHomeomorph_image_spanningDisc, Transport.symm_image_image] at h

/-- The spanning disc of the unknot is a proper `2`-dimensional submanifold of the exterior. -/
theorem isProperSubmanifold_spanningDisc : TopManifold.IsProperSubmanifold 3 2 spanningDisc := by
  rw [← TopManifold.isProperSubmanifold_image_homeomorph exteriorHomeomorph,
    exteriorHomeomorph_image_spanningDisc]
  exact UnknotExterior.isProperSubmanifold_spanningDisc

/-- The spanning disc of the unknot is two-sided in the exterior. -/
theorem isBicollared_spanningDisc :
    Topology.IsBicollared (Subtype.val : spanningDisc → (tube 0).exterior) := by
  rw [← Transport.isBicollared_image_iff exteriorHomeomorph, exteriorHomeomorph_image_spanningDisc]
  exact UnknotExterior.isBicollared_spanningDisc

/-- The spanning disc of the unknot is two-sided in the exterior, compatibly with the boundary
torus. -/
theorem isTwoSidedRel_spanningDisc :
    IsTwoSidedRel (Subtype.val ⁻¹' (tube 0).boundaryTorus 0) spanningDisc := by
  rw [← Transport.isTwoSidedRel_image_iff exteriorHomeomorph,
    exteriorHomeomorph_image_boundaryTorus, exteriorHomeomorph_image_spanningDisc]
  exact UnknotExterior.isTwoSidedRel_spanningDisc

/-- The spanning disc of the unknot is incompressible in the exterior. -/
theorem isLoopContractible_spanningDisc : IsLoopContractible spanningDisc := by
  rw [← Transport.isLoopContractible_image_iff exteriorHomeomorph,
    exteriorHomeomorph_image_spanningDisc]
  exact UnknotExterior.isLoopContractible_spanningDisc

/-- The spanning disc of the unknot is boundary-incompressible in the exterior. -/
theorem isBoundaryIncompressibleRel_spanningDisc :
    IsBoundaryIncompressibleRel (Subtype.val ⁻¹' (tube 0).boundaryTorus 0) spanningDisc := by
  rw [← Transport.isBoundaryIncompressibleRel_image_iff exteriorHomeomorph,
    exteriorHomeomorph_image_boundaryTorus, exteriorHomeomorph_image_spanningDisc]
  exact UnknotExterior.isBoundaryIncompressibleRel_spanningDisc

/-- The spanning disc of the unknot is an essential disc of the exterior of the standard tube:
the exterior of the unknot has an essential disc. -/
theorem isEssentialDisc_spanningDisc : IsEssentialDisc spanningDisc := by
  rw [← isEssentialDisc_image_iff exteriorHomeomorph, exteriorHomeomorph_image_spanningDisc]
  exact UnknotExterior.isEssentialDisc_spanningDisc

/-- The spanning disc of the unknot is not parallel into the boundary torus. -/
theorem not_isBoundaryParallelRel_spanningDisc :
    ¬ IsBoundaryParallelRel (Subtype.val ⁻¹' (tube 0).boundaryTorus 0) spanningDisc := by
  rw [← Transport.isBoundaryParallelRel_image_iff exteriorHomeomorph,
    exteriorHomeomorph_image_boundaryTorus, exteriorHomeomorph_image_spanningDisc]
  exact UnknotExterior.not_isBoundaryParallelRel_spanningDisc

/-- The spanning disc of the unknot is not empty. -/
theorem nonempty_spanningDisc : spanningDisc.Nonempty := by
  have h : (UnknotExterior.spanningDisc ∩ UnknotExterior.boundary).Nonempty := by
    rw [← UnknotExterior.range_longitude]
    exact Set.range_nonempty _
  rw [← Set.image_nonempty (f := exteriorHomeomorph), exteriorHomeomorph_image_spanningDisc]
  exact h.mono Set.inter_subset_left

/-- The spanning disc of the unknot is two-sided in the exterior of the standard tube. -/
theorem isTwoSided_spanningDisc : IsTwoSided spanningDisc := by
  change IsTwoSidedRel (TopManifold.boundary 3 ↥(tube 0).exterior) spanningDisc
  rw [boundary_exterior]
  exact isTwoSidedRel_spanningDisc

/-- The fundamental group of the spanning disc of the unknot, a disc, injects into that of the
exterior of the standard tube. -/
theorem isPi1Injective_spanningDisc : IsPi1Injective spanningDisc := by
  rw [← isPi1Injective_image_iff exteriorHomeomorph, exteriorHomeomorph_image_spanningDisc,
    ← isPi1Injective_image_iff UnknotExterior.homeomorph,
    UnknotExterior.homeomorph_image_spanningDisc]
  exact SolidTorus.isPi1Injective_spanningDisc

/-- The spanning disc of the unknot is incompressible in the exterior of the standard tube: every
simple closed curve of it bounds a disc in it, as in every disc. -/
theorem isLoopIncompressible_spanningDisc : IsLoopIncompressible spanningDisc := by
  rw [← Transport.isLoopIncompressible_image_iff exteriorHomeomorph,
    exteriorHomeomorph_image_spanningDisc,
    ← Transport.isLoopIncompressible_image_iff UnknotExterior.homeomorph,
    UnknotExterior.homeomorph_image_spanningDisc]
  exact SolidTorus.isLoopIncompressible_spanningDisc

/-- The spanning disc of the unknot is boundary-incompressible in the exterior of the standard
tube. -/
theorem isBoundaryIncompressible_spanningDisc : IsBoundaryIncompressible spanningDisc :=
  isBoundaryIncompressibleRel_spanningDisc.isBoundaryIncompressible_of_isProperSubmanifold
    isProperSubmanifold_spanningDisc boundary_exterior

/-- The spanning disc of the unknot meets the boundary torus of the standard tube exactly in the
parallel `t ↦ tube 0 0 (t, 1)` of the tube. -/
theorem image_spanningDisc_inter_boundaryTorus :
    Subtype.val '' spanningDisc ∩ (tube 0).boundaryTorus 0 =
      Set.range fun t : ℝ => tube 0 0 (t, 1) := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hb⟩
    have hmem : exteriorHomeomorph x ∈ UnknotExterior.spanningDisc ∩ UnknotExterior.boundary := by
      refine ⟨hx, ?_⟩
      rw [← exteriorHomeomorph_image_boundaryTorus]
      exact ⟨x, hb, rfl⟩
    rw [← UnknotExterior.range_longitude] at hmem
    obtain ⟨u, hu⟩ := hmem
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    refine ⟨t, ?_⟩
    have h1 : (UnknotExterior.longitude (Circle.exp t)).1 = x.1 := by
      rw [hu]
      rfl
    rw [UnknotExterior.coe_longitude] at h1
    rw [← h1]
    exact Surgery.Unknot.tubeMap_zero_eq t 1
  · rintro ⟨t, rfl⟩
    have h0 : tube 0 0 (t, 1) = (UnknotExterior.longitude (Circle.exp t)).1 := by
      rw [UnknotExterior.coe_longitude]
      exact Surgery.Unknot.tubeMap_zero_eq t 1
    have hmem : UnknotExterior.longitude (Circle.exp t) ∈
        UnknotExterior.spanningDisc ∩ UnknotExterior.boundary := by
      rw [← UnknotExterior.range_longitude]
      exact ⟨_, rfl⟩
    show tube 0 0 (t, 1) ∈ _
    rw [h0]
    refine ⟨⟨exteriorHomeomorph.symm (UnknotExterior.longitude (Circle.exp t)), ?_, rfl⟩, ?_⟩
    · exact hmem.1
    · rw [Surgery.Unknot.boundaryTorus_tube_zero]
      exact hmem.2

end Knot.SphereTube
