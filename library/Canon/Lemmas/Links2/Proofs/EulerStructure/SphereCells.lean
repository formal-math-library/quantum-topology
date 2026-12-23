/-
The triangulated sphere of the proofs has the CW structure of the boundary of a simplex.
-/
import Canon.Lemmas.EulerStructure.SphereCanonical
import Canon.Lemmas.Links2.SphereCells

/-!
# The cells of the triangulated sphere

The proofs use a CW structure on the sphere `Sⁿ` whose cells are the faces of the boundary of a
simplex.  It is a boundary of a simplex in the official sense, and every other CW structure on the
sphere with this property comes from it by a homeomorphism of the sphere.

## Main results

* `Published2.Links.EulerStructure.isSimplexBoundary_sphereTriangulationCW`
* `Published2.Links.EulerStructure.exists_homeomorph_sphereTriangulationCW`
-/

open Set Metric Topology

namespace Published2.Links.EulerStructure

open SphereCells (IsSimplexBoundary)
open TriangulationCells (openSimplex)

universe u

variable {X : Type u} [TopologicalSpace X] {T : TriangulationB X}

/-- In the CW structure of a triangulated space the open cell of a simplex consists of the points
whose positive barycentric coordinates are those at the vertices of the simplex. -/
theorem openCell_eq_openSimplex {d : ℕ} (s : T.Simplex d) :
    letI := T.cwComplex
    RelCWComplex.openCell (C := (univ : Set X)) (D := ∅) d (ULift.up s) = openSimplex T s.1 := by
  have hc (x : stdSimplex ℝ (Fin (d + 1))) :
      (T.toHomeomorph.symm (s.toSingular x)).1 = stdSimplex.map s.vertex x :=
    congrArg Subtype.val (T.toHomeomorph.symm_apply_apply _)
  have hv {i : Fin T.numVertices} (hi : i ∈ s.1) : ∃ j, s.vertex j = i :=
    (Finset.range_orderEmbOfFin s.1 s.2.2).ge hi
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨y, hy, rfl⟩ i
    obtain ⟨x, hx, hpos, -⟩ := s.cellFun_eq (ball_subset_closedBall hy)
    change 0 < (T.toHomeomorph.symm (s.cellFun y)).1 i ↔ _
    rw [hx, hc]
    refine ⟨fun h => by_contra fun hi => h.ne' ((AbstractSimplicialComplex.map_mem_closedFace
      s.vertex (Finset.orderEmbOfFin_mem _ _) x).2 i hi), fun hi => ?_⟩
    obtain ⟨j, rfl⟩ := hv hi
    rw [s.map_vertex_apply]
    exact hpos.1 hy j
  · have hp' := (T.complex.realization_subset_stdSimplex (T.toHomeomorph.symm p).2)
    obtain ⟨x, hx⟩ := s.mem_range_toSingular (y := T.toHomeomorph.symm p)
      ⟨hp', fun i hi => le_antisymm (not_lt.1 fun h => hi ((hp i).1 h)) (hp'.1 i)⟩
    rw [T.toHomeomorph.apply_symm_apply] at hx
    rw [← hx]
    refine s.toSingular_mem_openCell fun j => ?_
    rw [← s.map_vertex_apply, ← hc, hx]
    exact (hp _).2 (Finset.orderEmbOfFin_mem _ _ _)

/-- **The triangulated sphere** of the proofs has the official CW structure of the boundary of a
simplex. -/
theorem isSimplexBoundary_sphereTriangulationCW (n : ℕ) :
    letI := Manifold.sphereTriangulationCW n
    IsSimplexBoundary n :=
  ⟨Manifold.sphereTriangulation n, fun _ => Iff.rfl,
    fun _ => ⟨Equiv.ulift, fun c => openCell_eq_openSimplex c.down⟩⟩

/-- **Every boundary of a simplex is the triangulated sphere**: a CW structure on the sphere which
is officially that of the boundary of a simplex agrees with the CW structure of the proofs up to a
homeomorphism of the sphere, which maps open cells onto open cells. -/
theorem exists_homeomorph_sphereTriangulationCW {n : ℕ}
    (c : CWComplex (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)))
    (h : @IsSimplexBoundary n c) :
    ∃ φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∀ k (e : c.cell k), ∃ e' : (Manifold.sphereTriangulationCW n).cell k,
        φ '' (c.map k e '' ball 0 1) = (Manifold.sphereTriangulationCW n).map k e' '' ball 0 1 := by
  obtain ⟨T, hT, hc⟩ := h
  obtain ⟨φ, hφ⟩ := SphereCells.exists_homeomorph (T' := Manifold.sphereTriangulation n) hT
    fun _ => Iff.rfl
  refine ⟨φ, fun k e => ?_⟩
  obtain ⟨f, hf⟩ := hc k
  obtain ⟨s, hs⟩ := hφ k (f e)
  exact ⟨ULift.up s, (congrArg (φ '' ·) (hf e)).trans (hs.trans (openCell_eq_openSimplex s).symm)⟩

end Published2.Links.EulerStructure
