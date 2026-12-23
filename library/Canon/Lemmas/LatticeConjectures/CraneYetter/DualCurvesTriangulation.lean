import Canon.Lemmas.LatticeConjectures.CraneYetter.DualCurves
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualPiecesTriangulation
import Canon.Lemmas.LatticeConjectures.CraneYetter.OffEdges

/-!
# The two-cells of the cellulation dual to a triangulation are its edges

For the gluing of a triangulation of class `C¹` of a closed three-manifold the plaquettes of the
dual graph correspond to the edges of the triangulation: the tetrahedra at each edge are connected
through the triangles at it.

## Main results

* `LatticeConjectures.IsGluingOf.plaquetteEdge_bijective`: plaquettes and edges.
-/

open TriangulationB
open scoped Manifold

namespace LatticeConjectures

universe u w

namespace DualCellulation

/-- Two vertices off a face are off a second face that forms a pair with it. -/
theorem exists_pair_avoiding : ∀ j c d : Fin 4, c < d → c ≠ j → d ≠ j → ∃ r,
    (sortPair j (j.succAbove r)).1 < (sortPair j (j.succAbove r)).2 ∧
      c ≠ (sortPair j (j.succAbove r)).1 ∧ c ≠ (sortPair j (j.succAbove r)).2 ∧
      d ≠ (sortPair j (j.succAbove r)).1 ∧ d ≠ (sortPair j (j.succAbove r)).2 := by
  decide

end DualCellulation

open DualCellulation

variable {Y : Type w} [TopologicalSpace Y] {τ : TriangulationB Y} {oτ : τ.Orientation 3}
  {G : DualCellulation.Gluing (Tet.{u} τ) (Tri τ) (Edg τ)}

/-- **The plaquettes of the dual graph are the edges of the triangulation.** -/
theorem IsGluingOf.plaquetteEdge_bijective [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) 1 Y] [Finite (Tet.{u} τ)]
    (hτ : τ.IsOfClass (𝓡 3) 1) (hG : IsGluingOf τ oτ G) :
    Function.Bijective G.plaquetteEdge := by
  classical
  let φ : Tet.{u} τ ≃ τ.Simplex 3 := Equiv.ulift.trans τ.ordTetrahedronEquiv
  have hv : ∀ σ i, (φ σ).vertex i = σ.down.toFun i := fun σ =>
    τ.vertex_ordTetrahedronEquiv σ.down
  have hmem : ∀ {k : ℕ} (s : τ.Simplex k) i, s.vertex i ∈ s.1 := fun s i =>
    Finset.orderEmbOfFin_mem _ _ _
  -- the edge on two faces lies in the tetrahedron, and two of its vertices off two faces make it
  have hsub : ∀ σ a b, a < b → (τ.ordEdgeEquiv (G.edgeAt σ a b)).1 ⊆ (φ σ).1 := by
    intro σ a b hab
    obtain ⟨c, d, hcd, h1, h2, h3, h4, -⟩ := exists_offPair a b hab
    change ({(G.edgeAt σ a b).1.1, (G.edgeAt σ a b).1.2} : Finset _) ⊆ _
    rw [hG.2.2 σ a b c d hab hcd h1 h2 h3 h4, Finset.insert_subset_iff,
      Finset.singleton_subset_iff, ← hv, ← hv]
    exact ⟨hmem _ c, hmem _ d⟩
  have heq : ∀ σ a b c d (q : Edg τ), a < b → c < d → c ≠ a → c ≠ b → d ≠ a → d ≠ b →
      σ.down.toFun c = q.1.1 → σ.down.toFun d = q.1.2 → G.edgeAt σ a b = q :=
    fun σ a b c d q hab hcd h1 h2 h3 h4 hc hd =>
      Subtype.ext ((hG.2.2 σ a b c d hab hcd h1 h2 h3 h4).trans (Prod.ext hc hd))
  have hat : ∀ (σ : Tet.{u} τ) (q : Edg τ), (τ.ordEdgeEquiv q).1 ⊆ (φ σ).1 →
      ∃ c d, c < d ∧ σ.down.toFun c = q.1.1 ∧ σ.down.toFun d = q.1.2 := by
    intro σ q hq
    obtain ⟨c, hc⟩ := exists_vertex_eq (t := φ σ) (hq (Finset.mem_insert_self _ _))
    obtain ⟨d, hd⟩ := exists_vertex_eq (t := φ σ)
      (hq (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    refine ⟨c, d, ?_, (hv σ c).symm.trans hc, (hv σ d).symm.trans hd⟩
    exact (φ σ).vertex.strictMono.lt_iff_lt.1 (hc ▸ hd ▸ q.2.1)
  apply G.plaquetteEdge_bijective_of
  · intro q
    obtain ⟨s, hs⟩ := exists_tetrahedron_superset τ (τ.ordEdgeEquiv q)
    obtain ⟨c, d, hcd, hc, hd⟩ := hat (φ.symm s) q (by rwa [φ.apply_symm_apply])
    obtain ⟨a, b, hab, h1, h2, h3, h4, -⟩ := exists_offPair c d hcd
    exact ⟨φ.symm s, a, b, hab, heq _ a b c d q hab hcd h1.symm h3.symm h2.symm h4.symm hc hd⟩
  · intro q χ hχ σ a b σ' a' b' hab hab' hq hq'
    have key := eq_of_eq_across_triangles hτ (τ.ordEdgeEquiv q) (fun s => χ (φ.symm s)) ?_
      (φ σ) (φ σ')
      (hq ▸ hsub σ a b hab) (hq' ▸ hsub σ' a' b' hab')
    · simp only [φ.symm_apply_apply] at key
      exact key.mp
    have hstep : ∀ s s' j j', s.face j = s'.face j' →
        (τ.ordEdgeEquiv q).1 ⊆ (s.face j).1 → χ (φ.symm s) → χ (φ.symm s') := by
      intro s s' j j' hf hm
      have hm' : (τ.ordEdgeEquiv q).1 ⊆ (φ (φ.symm s)).1 := by
        rw [φ.apply_symm_apply]
        exact hm.trans (Finset.erase_subset _ _)
      obtain ⟨c, d, hcd, hc, hd⟩ := hat (φ.symm s) q hm'
      have hoff : ∀ x, (φ.symm s).down.toFun x ∈ (s.face j).1 → x ≠ j := fun x hx e => by
        subst e
        rw [← hv, φ.apply_symm_apply] at hx
        exact (Finset.mem_erase.1 hx).1 rfl
      obtain ⟨r, hr, h1, h2, h3, h4⟩ := exists_pair_avoiding j c d hcd
        (hoff c (hm (hc ▸ Finset.mem_insert_self _ _)))
        (hoff d (hm (hd ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
      refine hχ _ _ j j' r ?_ (heq _ _ _ c d q hr hcd h1 h2 h3 h4 hc hd)
      refine (hG.face_eq_iff _ _ _ _).2 ?_
      change (φ (φ.symm s)).face j = (φ (φ.symm s')).face j'
      rw [φ.apply_symm_apply, φ.apply_symm_apply, hf]
    exact fun s s' j j' hf hm => propext ⟨hstep s s' j j' hf hm,
      hstep s' s j' j hf.symm (hf ▸ hm)⟩

end LatticeConjectures
