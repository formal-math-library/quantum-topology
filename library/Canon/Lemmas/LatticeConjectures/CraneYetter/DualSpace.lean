/-
The vertices of a triangulation realise its gluing.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualRealisation
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualPiecesTriangulation
import Canon.Lemmas.LatticeConjectures.CraneYetter.OffEdges

/-!
# The cellulated space dual to a triangulation

The vertices of the tetrahedra of a triangulation of class `C¹` of a closed three-manifold
realise its gluing, as the tetrahedra at a simplex are connected through the triangles at it.
Every simplex is on a tetrahedron, so the space cellulated by the dual curves is the manifold.

## Main results

* `LatticeConjectures.IsGluingOf.isRealisation`: the vertices realise the gluing.
* `LatticeConjectures.IsGluingOf.nonempty_homeomorph_cellulatedSpace`: the homeomorphism.
-/

open TriangulationB
open scoped Manifold

namespace LatticeConjectures

universe u w

variable {Y : Type w} [TopologicalSpace Y] {τ : TriangulationB Y} {oτ : τ.Orientation 3}
  {G : DualCellulation.Gluing (Tet.{u} τ) (Tri τ) (Edg τ)}

/-- The vertices of the tetrahedron of a lifted ordered tetrahedron. -/
theorem image_toFun_eq (σ : Tet.{u} τ) :
    Finset.univ.image σ.down.toFun = (τ.ordTetrahedronEquiv σ.down).1 := by
  rw [← τ.coe_vertex_ordTetrahedronEquiv σ.down]
  exact Finset.image_orderEmbOfFin_univ _ _

/-- The vertices of a face of a lifted ordered tetrahedron. -/
theorem image_erase_toFun_eq (σ : Tet.{u} τ) (j : Fin 4) :
    (Finset.univ.erase j).image σ.down.toFun = ((τ.ordTetrahedronEquiv σ.down).face j).1 := by
  change _ = (τ.ordTetrahedronEquiv σ.down).1.erase ((τ.ordTetrahedronEquiv σ.down).vertex j)
  rw [Finset.image_erase (by
    rw [← τ.coe_vertex_ordTetrahedronEquiv σ.down]
    exact (τ.ordTetrahedronEquiv σ.down).vertex.injective), image_toFun_eq,
    τ.vertex_ordTetrahedronEquiv]

variable [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) 1 Y]

/-- **The vertices of a triangulation of class `C¹` of a closed three-manifold realise its
gluing.** -/
theorem IsGluingOf.isRealisation (hG : IsGluingOf τ oτ G) (hτ : τ.IsOfClass (𝓡 3) 1) :
    G.IsRealisation fun σ => σ.down.toFun := by
  let φ : Tet.{u} τ ≃ τ.Simplex 3 := Equiv.ulift.trans τ.ordTetrahedronEquiv
  refine ⟨fun σ => ?_, fun σ σ' h => φ.injective (Subtype.ext ?_), fun σ σ' j j' h r => ?_,
    fun t χ ht hχ σ σ' h h' => ?_⟩
  · rw [← τ.coe_vertex_ordTetrahedronEquiv σ.down]
    exact (τ.ordTetrahedronEquiv σ.down).vertex.injective
  · exact (image_toFun_eq σ).symm.trans (h.trans (image_toFun_eq σ'))
  · rw [← hG.face_apply, ← hG.face_apply, h]
  rw [image_toFun_eq] at h h'
  have key := eq_of_eq_across_triangles hτ
    (⟨t, τ.down_closed _ (φ σ).2.1 t h ht, (Nat.succ_pred_eq_of_pos ht.card_pos).symm⟩ :
      τ.Simplex (t.card - 1)) (fun s => χ (φ.symm s)) (fun s s' i i' he hsub => propext ?_)
    (φ σ) (φ σ') h h'
  · simpa using key.mp
  have hstep : ∀ s s' i i', s.face i = s'.face i' → t ⊆ (s.face i).1 →
      χ (φ.symm s) → χ (φ.symm s') := fun s s' i i' he hsub => by
    refine hχ _ _ i i' ((hG.face_eq_iff _ _ i i').2 ?_) ?_
    · change (φ (φ.symm s)).face i = (φ (φ.symm s')).face i'
      rwa [φ.apply_symm_apply, φ.apply_symm_apply]
    · rw [image_erase_toFun_eq]
      change t ⊆ ((φ (φ.symm s)).face i).1
      rwa [φ.apply_symm_apply]
  exact ⟨hstep s s' i i' he hsub, hstep s' s i' i he.symm (he ▸ hsub)⟩

/-- **The cellulated space dual to a triangulation of class `C¹` of a closed three-manifold is
the manifold.** -/
theorem IsGluingOf.nonempty_homeomorph_cellulatedSpace [Finite (Tet.{u} τ)]
    [DecidableEq (Tet.{u} τ)] (hG : IsGluingOf τ oτ G) (hτ : τ.IsOfClass (𝓡 3) 1) :
    Nonempty (Y ≃ₜ (ofSystem G.dualSystem).cellulatedSpace) := by
  obtain ⟨e⟩ := DualCellulation.Gluing.nonempty_homeomorph_realisation (hG.isRealisation hτ)
  have hset : (⋃ σ : Tet.{u} τ, AbstractSimplicialComplex.closedFace
      (Finset.univ.image σ.down.toFun)) =
      ⋃ s ∈ τ.faces, AbstractSimplicialComplex.closedFace s := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun σ => ?_) (Set.iUnion₂_subset fun s hs => ?_)
    · rw [image_toFun_eq]
      exact Set.subset_biUnion_of_mem (u := fun s => AbstractSimplicialComplex.closedFace s)
        (τ.ordTetrahedronEquiv σ.down).2.1
    · obtain ⟨u, hu⟩ := exists_tetrahedron_superset τ
        (⟨s, hs, (Nat.succ_pred_eq_of_pos (τ.nonempty_of_mem s hs).card_pos).symm⟩ :
          τ.Simplex (s.card - 1))
      refine Set.subset_iUnion_of_subset (ULift.up (τ.ordTetrahedronEquiv.symm u)) ?_
      rw [image_toFun_eq, Equiv.apply_symm_apply]
      exact AbstractSimplicialComplex.closedFace_mono hu
  exact ⟨(τ.toHomeomorph.symm.trans (Homeomorph.setCongr hset.symm)).trans e⟩

end LatticeConjectures
