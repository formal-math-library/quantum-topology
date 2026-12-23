import Canon.Published3.PolyhedralGluing.Vertex

/-!
# The vertices at which the darts start

* `Published3.PolyhedralGluing.vertexOf_next_flip`,
  `Published3.PolyhedralGluing.vertexOf_next_glue`: the next dart around a vertex starts at the same
  vertex.
* `Published3.PolyhedralGluing.eq_of_vertexOf_eq`: quantities that do not change around a vertex.
* `Published3.PolyhedralGluing.vertexOf_apply_eq_iff`: isomorphisms carry vertices to vertices.
-/

namespace Published3.PolyhedralGluing

variable {D : Type*} [Finite D] (G : PolyhedralGluing D)

/-- The next dart around a vertex of a polyhedron starts at the same vertex. -/
theorem vertexOf_next_flip (d : D) : G.vertexOf (G.next (G.flip d)) = G.vertexOf d :=
  (Quotient.sound (s := G.startSetoid) (.rel d _ (Or.inl rfl))).symm

/-- The side after the one to which a side is glued starts at the same vertex. -/
theorem vertexOf_next_glue {d : D} (h : G.glue d ≠ d) :
    G.vertexOf (G.next (G.glue d)) = G.vertexOf d :=
  (Quotient.sound (s := G.startSetoid) (.rel d _ (Or.inr ⟨h, rfl⟩))).symm

/-- What does not change around the vertices of the polyhedra and through the glued faces is the
same for two darts at one vertex. -/
theorem eq_of_vertexOf_eq {α : Type*} {f : D → α} (h1 : ∀ d, f (G.next (G.flip d)) = f d)
    (h2 : ∀ d, G.glue d ≠ d → f (G.next (G.glue d)) = f d) {d e : D}
    (h : G.vertexOf d = G.vertexOf e) : f d = f e := by
  refine Setoid.eqvGen_le (s := Setoid.ker f) ?_ (Quotient.exact h)
  rintro d _ (rfl | ⟨h, rfl⟩)
  · exact (h1 d).symm
  · exact (h2 d h).symm

private theorem vertexOf_apply_eq {D' : Type*} [Finite D'] {G : PolyhedralGluing D}
    {G' : PolyhedralGluing D'} {e : D ≃ D'} (hn : ∀ d, G'.next (e d) = e (G.next d))
    (hf : ∀ d, G'.flip (e d) = e (G.flip d)) (hg : ∀ d, G'.glue (e d) = e (G.glue d)) {d d' : D}
    (h : G.vertexOf d = G.vertexOf d') : G'.vertexOf (e d) = G'.vertexOf (e d') := by
  refine G.eq_of_vertexOf_eq (f := fun d => G'.vertexOf (e d)) (fun d => ?_) (fun d h => ?_) h
  · rw [← hn, ← hf, vertexOf_next_flip]
  · rw [← hn, ← hg, vertexOf_next_glue]
    rwa [hg, e.injective.ne_iff]

/-- **Isomorphisms carry vertices to vertices.** -/
theorem vertexOf_apply_eq_iff {D' : Type*} [Finite D'] {G : PolyhedralGluing D}
    {G' : PolyhedralGluing D'} {e : D ≃ D'} (hn : ∀ d, G'.next (e d) = e (G.next d))
    (hf : ∀ d, G'.flip (e d) = e (G.flip d)) (hg : ∀ d, G'.glue (e d) = e (G.glue d)) {d d' : D} :
    G'.vertexOf (e d) = G'.vertexOf (e d') ↔ G.vertexOf d = G.vertexOf d' := by
  refine ⟨fun h => ?_, vertexOf_apply_eq hn hf hg⟩
  have h1 := vertexOf_apply_eq (e := e.symm) (G := G') (G' := G) (fun d => ?_) (fun d => ?_)
    (fun d => ?_) h
  · simpa using h1
  all_goals
    obtain ⟨d, rfl⟩ := e.surjective d
    simp [hn, hf, hg]

end Published3.PolyhedralGluing
