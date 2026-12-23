import Canon.Lemmas.Topology.TetrahedralGluing.Cells
import Canon.Topology.ThreeManifold.TuraevViro.Coloring

/-!
# The edges of a gluing of tetrahedra

The proofs form the classes of all unordered pairs of corners of a tetrahedron, equal ones allowed,
under the gluing of the faces; the classes of two different corners are the edges,
`TetrahedralGluing.EdgeCell`.  Officially the edges, `TetrahedralGluing.Edge`, are the classes of
the edges of the tetrahedra.

## Main results

* `Published2.Links.GluingCells.edgeCellEquiv`: the bijection of the two kinds of edges; it
  takes the class of a pair of corners to the class of the edge that joins them
  (`Published2.Links.GluingCells.edgeCellEquiv_cell`).
-/

noncomputable section

namespace Published2.Links.GluingCells

open TetrahedralGluing TuraevViro

variable {τ : Type} (K : TetrahedralGluing τ)

/-- The edge of the proofs that an official edge is. -/
private def ofEdge : K.Edge → K.EdgeCell :=
  Quot.lift (fun x => ⟨K.cell (x.1, (x.2 : Sym2 (Fin 4))), x.2.2⟩) fun _ _ ⟨a, ha, h1, h2⟩ =>
    Subtype.ext (Quot.sound ⟨a, ha, Prod.ext h1 h2.symm⟩)

open Classical in
/-- The official edge that a class of pairs of corners is, if the corners are different. -/
private def toEdge : K.Cell → Option K.Edge :=
  Quot.lift (fun x => if h : x.2.IsDiag then none else some (Quot.mk _ (x.1, ⟨x.2, h⟩))) <| by
    rintro x _ ⟨a, ha, rfl⟩
    have hd : (x.2.map (K.vertexMap (x.1, a))).IsDiag ↔ x.2.IsDiag :=
      Sym2.isDiag_map (K.vertexMap (x.1, a)).injective
    by_cases h : x.2.IsDiag
    · rw [dif_pos h, dif_pos (hd.2 h)]
    · rw [dif_neg h, dif_neg (hd.not.2 h)]
      exact congrArg some (Quot.sound ⟨a, ha, rfl, rfl⟩)

private theorem toEdge_ofEdge (e : K.Edge) : toEdge K (ofEdge K e).1 = some e := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep e
  exact dif_neg x.2.2

/-- The edges of a gluing in the sense of the proofs, the classes of pairs of different corners of a
tetrahedron, are the official edges, for every gluing. -/
def edgeCellEquiv : K.EdgeCell ≃ K.Edge :=
  (Equiv.ofBijective (ofEdge K) ⟨fun e e' h => Option.some_injective _ (by
    rw [← toEdge_ofEdge, h, toEdge_ofEdge]), by
      rintro ⟨c, hc⟩
      obtain ⟨x, rfl⟩ := Quot.exists_rep c
      exact ⟨Quot.mk _ (x.1, ⟨x.2, hc⟩), rfl⟩⟩).symm

/-- The bijection takes the class of two different corners of a tetrahedron to the official edge
between them. -/
theorem edgeCellEquiv_cell (t : τ) (i j : Fin 4) (h : i ≠ j) :
    edgeCellEquiv K ⟨K.cell (t, s(i, j)), by simpa using h⟩ = K.edge t i j h :=
  (edgeCellEquiv K).eq_symm_apply.1 rfl

end Published2.Links.GluingCells
