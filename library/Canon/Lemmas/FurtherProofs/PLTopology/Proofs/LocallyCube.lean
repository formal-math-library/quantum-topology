import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.ManifoldCharts
import Canon.Lemmas.Topology.PiecewiseLinear.PolytopeCut

/-!
# Charts of compact piecewise-linear manifolds

A set is locally a cube at a point exactly when its germ there is isomorphic to that of space or of
the orthant at the origin.  So a finite complex is a combinatorial manifold with boundary exactly
when its polyhedron is locally a cube.

## Main results

* `PLTopology.isLocallyCube_iff`: sets that are locally cubes.
* `PLTopology.isCombinatorialManifoldWithBoundary_iff_isLocallyCube`: combinatorial manifolds.
* `PLTopology.isCompactPolyhedron_of_isLocallyCube`: compact manifolds are polyhedra.
-/

open Set Filter Topology Canon Geometry.SimplicialComplex PLBlob

namespace PLTopology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- A set is locally a cube where it has a chart in space or in the orthant. -/
theorem isLocallyCube_iff {k : ℕ} {P : Set V} {x : V} (hx : x ∈ P) :
    IsLocallyCube k P x ↔ IsPLManifoldAt k P x := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := exists_sameGerm_orthant h hx
    exact (isPLManifoldAt_model (.inr rfl) hy.symm.choose_spec.choose_spec.mem).of_sameGerm hy
  · rintro ⟨R, rfl | rfl, h⟩
    · exact isLocallyCube_of_sameGerm h (isLocallyCube_of_mem_nhds univ_mem)
    · exact isLocallyCube_of_sameGerm h (isLocallyCube_orthant fun _ ↦ le_rfl)

/-- A finite complex is a combinatorial manifold with boundary if and only if its polyhedron is
locally a cube. -/
theorem isCombinatorialManifoldWithBoundary_iff_isLocallyCube [DecidableEq V] {k : ℕ}
    {K : Geometry.SimplicialComplex ℝ V} (hK : K.faces.Finite) :
    K.IsCombinatorialManifoldWithBoundary k ↔ ∀ x ∈ K.space, IsLocallyCube k K.space x :=
  (isCombinatorialManifoldWithBoundary_iff hK).trans
    (forall₂_congr fun _ hx ↦ (isLocallyCube_iff hx).symm)

/-- A compact set that is locally a cube is a compact polyhedron. -/
theorem isCompactPolyhedron_of_isLocallyCube {k : ℕ} {P : Set V} (hP : IsCompact P)
    (h : ∀ x ∈ P, IsLocallyCube k P x) : IsCompactPolyhedron P := by
  choose! B hBP hB e using h
  obtain ⟨t, htP, ht⟩ := hP.elim_nhdsWithin_subcover B hB
  have hPB : P = ⋃ x : t, B x := by
    refine Subset.antisymm (ht.trans ?_) (iUnion_subset fun x ↦ hBP x (htP x x.2))
    exact iUnion₂_subset fun x hx ↦ subset_iUnion (fun x : t ↦ B x) ⟨x, hx⟩
  rw [hPB]
  refine GluingSpines.isCompactPolyhedron_iUnion fun x ↦ ?_
  obtain ⟨e⟩ := e x (htP x x.2)
  obtain ⟨G, hG⟩ := exists_extension e.symm
  have : B x = G '' cube k := by
    refine Subset.antisymm (fun z hz ↦ ⟨e ⟨z, hz⟩, (e ⟨z, hz⟩).2, ?_⟩) ?_
    · rw [hG, e.symm_apply_apply]
    · rintro _ ⟨w, hw, rfl⟩
      exact hG ⟨w, hw⟩ ▸ (e.symm ⟨w, hw⟩).2
  rw [this]
  exact GluingSpines.isCompactPolyhedron_image (isCompactPolyhedron_Icc 0 1)
    ((isPL_iff_isPiecewiseAffineOn hG).1 e.symm.isPL)

end PLTopology
