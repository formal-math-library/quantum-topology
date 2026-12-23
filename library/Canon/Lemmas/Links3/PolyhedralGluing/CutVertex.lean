import Canon.Lemmas.Links3.PolyhedralGluing.VertexOf
import Canon.Published3.PolyhedralGluing.Cut

/-!
# The old vertices of polyhedra cut along a surface

* `Published3.PolyhedralGluing.vertexOf_segment_eq`: a vertex of the old polyhedra is one vertex
  after cutting.
-/

namespace Published3.PolyhedralGluing

open Surface.CutSide

variable {D : Type*} [Finite D] {G : PolyhedralGluing D}

/-- **The old vertices** are not cut. -/
theorem vertexOf_segment_eq (S : G.Surface) {d e : D} (h : G.vertexOf d = G.vertexOf e) :
    (G.cut S).vertexOf (segment ⟨d, 0⟩) = (G.cut S).vertexOf (segment ⟨e, 0⟩) := by
  refine G.eq_of_vertexOf_eq (f := fun d => (G.cut S).vertexOf (segment ⟨d, 0⟩)) (fun d => ?_)
    (fun d h => ?_) h
  · have h1 : (G.cut S).next ((G.cut S).flip (segment ⟨d, 0⟩)) =
        segment ⟨G.next (G.flip d), 0⟩ := dif_neg (by simp [S.count_flip])
    rw [← h1, vertexOf_next_flip]
  · have h1 : (G.cut S).glue (segment ⟨d, 0⟩) = _ := if_neg h
    have h2 : (G.cut S).next ((G.cut S).glue (segment ⟨d, 0⟩)) =
        segment ⟨G.next (G.glue d), 0⟩ := by
      rw [h1]
      exact dif_neg (by simp [S.count_glue])
    rw [← h2, vertexOf_next_glue]
    exact fun h3 => h (congrArg Sigma.fst (Sum.inl.inj (h1.symm.trans h3)))

end Published3.PolyhedralGluing
