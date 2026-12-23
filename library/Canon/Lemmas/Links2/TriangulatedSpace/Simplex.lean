import Canon.Triangulation.FundamentalClass
import Canon.Triangulation.TwistedBoundary

/-!
# The vertices and edges of a simplex of a triangulation

A simplex of a triangulation, regarded as a singular simplex through the order of its vertices,
carries the vertices of the standard simplex to its own vertices, and the straight paths between
them to the edges of the triangulation.
-/

namespace Published2.TriangulatedSpace

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {n : ℕ}

/-- Two vertices of a simplex span a simplex. -/
theorem pair_mem_faces {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces)
    {v w : Fin T.numVertices} (hv : v ∈ s) (hw : w ∈ s) : {v, w} ∈ T.complex.faces :=
  T.down_closed s hs _ (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw))
    (Finset.insert_nonempty _ _)

/-- The vertices of a face of a simplex are vertices of the simplex. -/
theorem face_vertex_mem (s : T.Simplex (n + 1)) (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (s.face i).vertex j ∈ s.1 :=
  Finset.mem_of_mem_erase (Finset.orderEmbOfFin_mem _ _ _)

/-- A simplex of the triangulation, as a singular simplex, carries the vertices of the standard
simplex to its vertices. -/
theorem toSingular_vertex (s : T.Simplex n) (i : Fin (n + 1)) :
    s.toSingular (stdSimplex.vertex i) = T.vertex (s.vertex i) := by
  refine congrArg T.toHomeomorph (Subtype.ext ?_)
  rw [AbstractSimplicialComplex.coe_vertex]
  exact congrArg Subtype.val (stdSimplex.map_vertex (S := ℝ) s.vertex i)

/-- Different simplices of the triangulation are different singular simplices. -/
theorem toSingular_injective : Function.Injective fun s : T.Simplex n => s.toSingular :=
  fun s s' h => by
    have hv : ⇑s.vertex = s'.vertex := funext fun i => by
      have := congrArg (fun x : T.complex.stdRealization => x.1 (s.vertex i))
        (T.toHomeomorph.injective ((toSingular_vertex s i).symm.trans
          ((congrArg (· (stdSimplex.vertex i)) h).trans (toSingular_vertex s' i))))
      simpa [AbstractSimplicialComplex.coe_vertex, Pi.single_apply] using this
    refine Subtype.ext (Finset.coe_injective ?_)
    rw [← Finset.range_orderEmbOfFin s.1 s.2.2, ← Finset.range_orderEmbOfFin s'.1 s'.2.2]
    exact congrArg Set.range hv

/-- The faces of a simplex of the triangulation are its faces as a singular simplex. -/
theorem toSingular_map_succAbove (s : T.Simplex (n + 1)) (i : Fin (n + 2))
    (x : stdSimplex ℝ (Fin (n + 1))) :
    s.toSingular (stdSimplex.map i.succAbove x) = (s.face i).toSingular x := by
  refine congrArg T.toHomeomorph (Subtype.ext ?_)
  change (stdSimplex.map s.vertex (stdSimplex.map i.succAbove x) : Fin T.numVertices → ℝ) = _
  rw [stdSimplex.map_comp_apply]
  exact congrArg (fun f => (stdSimplex.map f x : Fin T.numVertices → ℝ))
    (funext fun j => (s.face_vertex i j).symm)

/-- A simplex of the triangulation, as a singular simplex, carries the point of parameter `t` on
the segment between two vertices of the standard simplex to the point of parameter `t` on the
edge of the triangulation. -/
theorem toSingular_eq_edgePath (s : T.Simplex n) {v w : Fin T.numVertices}
    (h : {v, w} ∈ T.complex.faces) {i j : Fin (n + 1)} (hv : s.vertex i = v) (hw : s.vertex j = w)
    (t : unitInterval) {x : stdSimplex ℝ (Fin (n + 1))} (hx : (x : Fin (n + 1) → ℝ) =
      (1 - (t : ℝ)) • (stdSimplex.vertex i : stdSimplex ℝ (Fin (n + 1))) +
        (t : ℝ) • (stdSimplex.vertex j : stdSimplex ℝ (Fin (n + 1)))) :
    s.toSingular x = T.edgePath h t := by
  subst hv hw
  have h' (k : Fin (n + 1)) : FunOnFinite.linearMap ℝ ℝ s.vertex
      (stdSimplex.vertex (S := ℝ) k) = (T.complex.vertex (s.vertex k) : Fin T.numVertices → ℝ) := by
    rw [← stdSimplex.map_coe, stdSimplex.map_vertex, AbstractSimplicialComplex.coe_vertex]
    rfl
  refine congrArg T.toHomeomorph (Subtype.ext ?_)
  change (stdSimplex.map s.vertex x : Fin T.numVertices → ℝ) =
    (1 - (t : ℝ)) • (T.complex.vertex (s.vertex i) : Fin T.numVertices → ℝ) +
      (t : ℝ) • (T.complex.vertex (s.vertex j) : Fin T.numVertices → ℝ)
  rw [stdSimplex.map_coe, hx, map_add, map_smul, map_smul, h', h']

end Published2.TriangulatedSpace
