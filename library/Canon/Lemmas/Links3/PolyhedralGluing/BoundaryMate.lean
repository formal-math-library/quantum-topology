import Canon.Published3.PolyhedralGluing.Boundary

/-!
# The other side in the boundary on an edge

* `Published3.PolyhedralGluing.boundaryMate_of_flip`: at an edge of one polyhedron.
* `Published3.PolyhedralGluing.boundaryMate_of_glue`: at an edge of two polyhedra.
-/

namespace Published3.PolyhedralGluing

variable {D : Type*} [Finite D] {G : PolyhedralGluing D}

/-- The other side is on the same edge. -/
theorem exists_eq_boundaryMate (d : {d // G.glue d = d}) :
    ∃ s ∈ Subgroup.closure {G.flip, G.glue}, s d = (G.boundaryMate d : D) :=
  (G.existsUnique_ne_side d.2).choose_spec.1.2.2

/-- The other side is the only other one in the boundary on the same edge. -/
theorem boundaryMate_eq {d e : {d // G.glue d = d}} (h : e ≠ d)
    (hs : ∃ s ∈ Subgroup.closure {G.flip, G.glue}, s d = (e : D)) : G.boundaryMate d = e :=
  Subtype.ext ((G.existsUnique_ne_side d.2).unique (G.existsUnique_ne_side d.2).choose_spec.1
    ⟨fun he => h (Subtype.ext he), e.2, hs⟩)

/-- At an edge that lies on one polyhedron, both faces of this polyhedron are in the boundary. -/
theorem boundaryMate_of_flip {d : {d // G.glue d = d}} (h : G.glue (G.flip d) = G.flip d) :
    G.boundaryMate d = ⟨G.flip d, h⟩ :=
  boundaryMate_eq (fun e => G.flip_ne d (congrArg Subtype.val e))
    ⟨G.flip, Subgroup.subset_closure (Or.inl rfl), rfl⟩

/-- At an edge between two polyhedra one passes through the glued face between them. -/
theorem boundaryMate_of_glue {d : {d // G.glue d = d}} (h : G.glue (G.flip d) ≠ G.flip d)
    (h' : G.glue (G.flip (G.glue (G.flip d))) = G.flip (G.glue (G.flip d))) :
    G.boundaryMate d = ⟨G.flip (G.glue (G.flip d)), h'⟩ := by
  have hf : G.flip ∈ Subgroup.closure {G.flip, G.glue} := Subgroup.subset_closure (Or.inl rfl)
  have hg : G.glue ∈ Subgroup.closure {G.flip, G.glue} := Subgroup.subset_closure (Or.inr rfl)
  refine boundaryMate_eq (fun e => h ?_) ⟨G.flip * G.glue * G.flip, ?_, rfl⟩
  · rw [← G.flip_flip (G.glue _)]
    exact congrArg G.flip (congrArg Subtype.val e)
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hf hg) hf

end Published3.PolyhedralGluing
