/-
The three-cells of the cellulation dual to a triangulation are its vertices.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualGraphTriangulation
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualPieces
import Canon.Lemmas.LatticeConjectures.CraneYetter.TopFaces

/-!
# The pieces of the cellulation dual to a triangulation

For the gluing of a triangulated closed three-manifold the surface of the thickened dual graph
cut along the dual curves has as many pieces as the triangulation has vertices, when the
tetrahedra at each vertex are connected through the triangles at it.

## Main results

* `LatticeConjectures.natCard_pieces_eq_numVertices`: pieces and vertices.
-/

open TriangulationB

namespace LatticeConjectures

universe u w

variable {Y : Type w} [TopologicalSpace Y] {τ : TriangulationB Y} {oτ : τ.Orientation 3}
  {G : DualCellulation.Gluing (Tet.{u} τ) (Tri τ) (Edg τ)}

/-- The vertices of a face of a tetrahedron, in increasing order. -/
theorem IsGluingOf.face_apply (hG : IsGluingOf τ oτ G) (σ : Tet.{u} τ) (j : Fin 4) (r : Fin 3) :
    ![(G.face σ j).1.1, (G.face σ j).1.2.1, (G.face σ j).1.2.2] r =
      σ.down.toFun (j.succAbove r) := by
  rw [hG.1 σ]
  fin_cases j <;> fin_cases r <;> rfl

/-- Faces of the gluing are equal exactly when they are equal in the triangulation. -/
theorem IsGluingOf.face_eq_iff (hG : IsGluingOf τ oτ G) (σ σ' : Tet.{u} τ) (j j' : Fin 4) :
    G.face σ j = G.face σ' j' ↔
      (τ.ordTetrahedronEquiv σ.down).face j = (τ.ordTetrahedronEquiv σ'.down).face j' := by
  have hv : ∀ (σ : Tet.{u} τ) j r, ![(G.face σ j).1.1, (G.face σ j).1.2.1, (G.face σ j).1.2.2] r =
      ((τ.ordTetrahedronEquiv σ.down).face j).vertex r := fun σ j r => by
    rw [hG.face_apply, Simplex.face_vertex, τ.vertex_ordTetrahedronEquiv]
  refine ⟨fun h => Subtype.ext ?_, fun h => ?_⟩
  · rw [← Finset.image_orderEmbOfFin_univ _ ((τ.ordTetrahedronEquiv σ.down).face j).2.2,
      ← Finset.image_orderEmbOfFin_univ _ ((τ.ordTetrahedronEquiv σ'.down).face j').2.2]
    exact Finset.image_congr fun r _ => (hv σ j r).symm.trans (h ▸ hv σ' j' r)
  · have he : ∀ r, ![(G.face σ j).1.1, (G.face σ j).1.2.1, (G.face σ j).1.2.2] r =
        ![(G.face σ' j').1.1, (G.face σ' j').1.2.1, (G.face σ' j').1.2.2] r := fun r => by
      rw [hv, hv, h]
    exact Subtype.ext (Prod.ext (he 0) (Prod.ext (he 1) (he 2)))

/-- **The pieces of the dual cellulation are the vertices of the triangulation.** -/
theorem natCard_pieces_eq_numVertices [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [Finite (Tet.{u} τ)] [DecidableEq (Tet.{u} τ)]
    (hG : IsGluingOf τ oτ G)
    (star : ∀ (v : Fin τ.numVertices) (χ : τ.Simplex 3 → Prop),
      (∀ s s' i i', s.face i = s'.face i' → v ∈ (s.face i).1 → χ s = χ s') →
        ∀ s₁ s₂, v ∈ s₁.1 → v ∈ s₂.1 → χ s₁ = χ s₂) :
    Nat.card (Quot (ofSystem G.dualSystem).AreAdjacent) = τ.numVertices := by
  classical
  let φ : Tet.{u} τ ≃ τ.Simplex 3 := Equiv.ulift.trans τ.ordTetrahedronEquiv
  have hv : ∀ σ i, (φ σ).vertex i = σ.down.toFun i := fun σ =>
    τ.vertex_ordTetrahedronEquiv σ.down
  have hmem : ∀ (s : τ.Simplex 3) i, s.vertex i ∈ s.1 := fun s i =>
    Finset.orderEmbOfFin_mem _ _ _
  rw [G.natCard_quot_areAdjacent (fun σ i => σ.down.toFun i), Nat.card_fin]
  · intro v
    obtain ⟨s, hs⟩ := exists_tetrahedron_superset τ
      (⟨{v}, τ.complex.singleton_mem v, Finset.card_singleton v⟩ : τ.Simplex 0)
    obtain ⟨i, hi⟩ := exists_vertex_eq (hs (Finset.mem_singleton_self v))
    exact ⟨φ.symm s, i, ((hv _ i).symm.trans (by rw [φ.apply_symm_apply])).trans hi⟩
  · intro σ σ' j j' h r
    rw [← hG.face_apply, ← hG.face_apply, h]
  · intro χ hχ σ σ' i i' (hvv : σ.down.toFun i = σ'.down.toFun i') hσ
    have key := star (σ.down.toFun i)
      (fun s => ∀ m, s.vertex m = σ.down.toFun i → χ (φ.symm s) m) ?_
      (φ σ) (φ σ') (hv σ i ▸ hmem _ i) (hvv ▸ hv σ' i' ▸ hmem _ i')
    · have h : ∀ m, (φ σ).vertex m = σ.down.toFun i → χ (φ.symm (φ σ)) m := fun m hm => by
        rw [φ.symm_apply_apply]
        rwa [(φ σ).vertex.injective (hm.trans (hv σ i).symm)]
      simpa using key.mp h i' ((hv σ' i').trans hvv.symm)
    have hstep : ∀ s s' j j', s.face j = s'.face j' → σ.down.toFun i ∈ (s.face j).1 →
        (∀ m, s.vertex m = σ.down.toFun i → χ (φ.symm s) m) →
        ∀ m, s'.vertex m = σ.down.toFun i → χ (φ.symm s') m := by
      intro s s' j j' hf hm hs m hm'
      obtain ⟨r, hr⟩ := exists_vertex_eq hm
      have hr' : s'.vertex (j'.succAbove r) = σ.down.toFun i := by
        rw [← Simplex.face_vertex, ← hf, hr]
      rw [s'.vertex.injective (hm'.trans hr'.symm)]
      refine hχ (φ.symm s) _ j _ ?_ r (hs _ ((Simplex.face_vertex s j r).symm.trans hr))
      exact (hG.face_eq_iff _ _ j j').2 ((φ.apply_symm_apply s).symm ▸
        (φ.apply_symm_apply s').symm ▸ hf)
    exact fun s s' j j' hf hm => propext ⟨hstep s s' j j' hf hm,
      hstep s' s j' j hf.symm (hf ▸ hm)⟩

end LatticeConjectures
