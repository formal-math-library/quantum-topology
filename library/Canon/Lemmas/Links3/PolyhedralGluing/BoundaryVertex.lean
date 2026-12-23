import Canon.Lemmas.Links3.PolyhedralGluing.Passes
import Canon.Lemmas.Links3.PolyhedralGluing.VertexOf
import Canon.Published3.PolyhedralGluing.Pattern
import Mathlib.Data.Sym.Sym2

/-!
# The ends of an edge in the boundary

* `Published3.PolyhedralGluing.IsBoundaryEdge.exists_glue_eq`: the ends of an edge in the boundary
  lie in the boundary.
-/

namespace Published3.PolyhedralGluing

variable {D : Type*} [Finite D] (G : PolyhedralGluing D)

/-- The two ends of an edge do not depend on the dart. -/
theorem ends_apply {s : Equiv.Perm D} (hs : s ∈ Subgroup.closure {G.flip, G.glue}) (d : D) :
    s(G.vertexOf (s d), G.vertexOf (G.next (s d))) = s(G.vertexOf d, G.vertexOf (G.next d)) := by
  induction hs using Subgroup.closure_induction generalizing d with
  | mem s hs =>
    obtain rfl | rfl := hs
    · rw [Sym2.eq_swap, G.vertexOf_next_flip, ← G.vertexOf_next_flip (G.flip d), G.flip_flip]
    · by_cases h : G.glue d = d
      · rw [h]
      · rw [Sym2.eq_swap, G.vertexOf_next_glue h, ← G.vertexOf_next_glue (d := G.glue d),
          G.glue_glue]
        exact fun h1 => h (G.glue.injective h1)
  | one => rfl
  | mul s t _ _ hs ht => exact (hs _).trans (ht d)
  | inv s _ hs => simpa using (hs (s⁻¹ d)).symm

variable {G}

/-- **The ends of an edge in the boundary** are corners of faces that are not glued. -/
theorem IsBoundaryEdge.exists_glue_eq {d : D} (h : G.IsBoundaryEdge d) :
    ∃ e, G.glue e = e ∧ G.vertexOf e = G.vertexOf d := by
  obtain ⟨s, hs, h⟩ := h
  have h1 : G.vertexOf d ∈ s(G.vertexOf (s d), G.vertexOf (G.next (s d))) :=
    G.ends_apply hs d ▸ Sym2.mem_mk_left _ _
  obtain h1 | h1 := Sym2.mem_iff.1 h1
  · exact ⟨_, h, h1.symm⟩
  · exact ⟨_, by_contra fun h2 => G.glue_ne_of_sameCycle ⟨-1, by simp⟩ h2 h, h1.symm⟩

end Published3.PolyhedralGluing
