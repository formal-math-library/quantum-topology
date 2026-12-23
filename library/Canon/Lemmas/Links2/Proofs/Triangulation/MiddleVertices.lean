/-
The middle vertices of a flag subdivision are the frontier of a derived neighbourhood.
-/
import Canon.Lemmas.Links2.Proofs.Triangulation.FlagSubdivision
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonCycles
import Canon.Published2.InducedSubcomplex
import Canon.Published2.SimplicialNeighbourhood

/-!
# The middle vertices of a subdivision

Let `T'` be the barycentric subdivision of a smooth triangulation `T`, with the vertex `v` at the
barycentre of the simplex `F v`, and let `C` be a set of vertices of `T`.  The proofs call `v` a
middle vertex if `F v` has a vertex in `C` but not all of them.  The vertices `v` of `T'` for which
`F v` lies in `C` span the subdivision of the full subcomplex on `C`, and the middle vertices are
those of the official frontier of its simplicial neighbourhood.

## Main result

* `Published2.Links.FlagSubdivision.mem_middleVertices_iff`
-/

open Canon (SmoothTriangulation)
open Canon.SmoothTriangulation (middleVertices)
open Published2.SimplicialNeighbourhood (frontier)
open scoped Manifold

namespace Published2.Links.FlagSubdivision

/-- For every subdivision `T'` of a smooth triangulation `T` by flags and every set `C` of vertices
of `T`, the middle vertices are the vertices of the official frontier of the simplicial
neighbourhood in `T'` of the full subcomplex on the vertices at barycentres of simplices in `C`. -/
theorem mem_middleVertices_iff {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) 1 M]
    {T T' : SmoothTriangulation n M} {F : Fin T'.numVertices → Finset (Fin T.numVertices)}
    (h : T.IsFlagSubdivision T' F) (C : Finset (Fin T.numVertices)) (v : Fin T'.numVertices) :
    v ∈ middleVertices F C ↔ {v} ∈ (frontier T'.complex.toPreAbstractSimplicialComplex
      (inducedSubcomplex T'.complex.toPreAbstractSimplicialComplex {w | F w ⊆ C})).faces := by
  have hL : ∀ w, {w} ∈ (inducedSubcomplex T'.complex.toPreAbstractSimplicialComplex
      {w | F w ⊆ C}).faces ↔ F w ⊆ C := fun w =>
    ⟨fun hw => hw.2 (Finset.mem_coe.2 (Finset.mem_singleton_self w)), fun hw =>
      ⟨T'.complex.singleton_mem w, by simpa using hw⟩⟩
  rw [middleVertices, Finset.mem_filter]
  constructor
  · rintro ⟨-, hv, hC⟩
    have hF : ∀ v, F v ∈ T.complex.faces := fun v =>
      mem_faces_of_barycentre (h.nonempty v) (vertex_eq h v ▸ Subtype.coe_prop _)
    -- the vertex at the barycentre of the face in `C`
    obtain ⟨w, hw⟩ := exists_eq h
      ((T.complex.isRelLowerSet_faces (hF v)).2 Finset.inter_subset_left hC)
    have hwv : F w ⊆ F v := hw.le.trans Finset.inter_subset_left
    refine ⟨⟨Finset.singleton_nonempty v, {v, w}, mem_faces_of_chain h (Finset.insert_nonempty _ _)
      (fun u _ => hF u) (by simp [hwv]), by simp, w, by simp,
      (hL w).2 (hw.le.trans Finset.inter_subset_right)⟩, fun u hu => ?_⟩
    rwa [Finset.mem_singleton.1 hu, hL]
  · rintro ⟨⟨-, t, ht, hvt, w, hw, hwC⟩, hv⟩
    have hv' := hv v (Finset.mem_singleton_self v)
    rw [hL] at hwC hv'
    have hwv := (h.chain t ht w hw v (Finset.singleton_subset_iff.1 hvt)).resolve_right fun hvw =>
      hv' (hvw.trans hwC)
    exact ⟨Finset.mem_univ v, hv', (h.nonempty w).mono (Finset.subset_inter hwv hwC)⟩

end Published2.Links.FlagSubdivision
