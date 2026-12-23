import Canon.Lemmas.Links2.Proofs.TriangleGluing.Closed
import Canon.Lemmas.Links2.TriangleGluing.Merge
import Canon.Lemmas.Topology.TriangleGluing.Merge

/-!
# The 3-1 move on closed gluings of triangles

The proofs merge three triangles `inr 0`, `inr 1`, `inr 2` around a vertex, which is the corner `k`
of `inr k`, to one triangle `inr ()`.  This is the official 3-1 move on these triangles, with the
vertices numbered as they are: the move can be performed in one sense exactly when it can in the
other, and the surfaces after the move agree.

## Main results

* `Published2.Links.ClosedTriangleGluing.canMerge_iff`: the same triangles can be merged.
* `Published2.Links.ClosedTriangleGluing.merge_partner`,
  `Published2.Links.ClosedTriangleGluing.merge_vertexMap`: the surfaces after the move agree.
-/

namespace Published2.Links.ClosedTriangleGluing

open Published2.TriangleGluing _root_.ClosedTriangleGluing

variable {τ : Type} {L : ClosedTriangleGluing (τ ⊕ Fin 3)}

/-- **The same triangles can be merged**: the triangles `inr k` surround a vertex at their corners
`k` in the sense of the proofs exactly when the official 3-1 move can be performed on them, with the
vertices numbered as they are. -/
theorem canMerge_iff : L.CanMerge ↔ (equiv _ L).CanMerge Sum.inr fun _ => 1 := by
  refine ⟨fun h => ⟨Sum.inr_injective, fun k l hkl => (h k l hkl).1, fun k l hkl => ?_⟩,
    fun h k l hkl => ⟨h.partner_eq k l hkl, Equiv.ext fun a => h.vertexMap_apply hkl a⟩⟩
  exact (congrArg (· k) (h k l hkl).2).trans (Equiv.swap_apply_left k l)

/-- The triangles after the move: in the proofs the new triangle is called `inr ()`, officially
`none`. -/
def mergedEquiv (τ : Type) : τ ⊕ Unit ≃ Option {x : τ ⊕ Fin 3 // x ∉ Set.range Sum.inr} where
  toFun := Sum.elim (fun x => some ⟨.inl x, by simp⟩) fun _ => none
  invFun x := x.elim (.inr ()) fun x => x.1.map id fun _ => ()
  left_inv := by rintro (x | x) <;> rfl
  right_inv := by
    rintro (_ | ⟨x | x, hx⟩)
    · rfl
    · rfl
    · exact (hx ⟨x, rfl⟩).elim

/-- A side of the new triangles comes from the same old side. -/
private theorem sideBefore_mergedEquiv (s : (τ ⊕ Unit) × Fin 3) :
    sideBefore Sum.inr (fun _ => 1) (Prod.map (mergedEquiv τ) id s) = sideUp s := by
  obtain ⟨x | x, a⟩ := s <;> rfl

/-- With the vertices numbered as they are, the new triangles have the vertices of the old ones. -/
private theorem vertexBefore_one (s : Option {x : τ ⊕ Fin 3 // x ∉ Set.range Sum.inr} × Fin 3) :
    vertexBefore Sum.inr (fun _ => 1) s = 1 := by
  obtain ⟨_ | x, a⟩ := s <;> rfl

/-- **The surfaces after the move agree**: the same sides are glued. -/
theorem merge_partner (h : L.CanMerge) (s : (τ ⊕ Unit) × Fin 3) :
    (merge (canMerge_iff.1 h)).partner (Prod.map (mergedEquiv τ) id s) =
      Prod.map (mergedEquiv τ) id (h.merge.partner s) := by
  refine sideBefore_injective (e := fun _ => 1) Sum.inr_injective ?_
  rw [sideBefore_partner, sideBefore_mergedEquiv, sideBefore_mergedEquiv]
  exact (sideUp_sideDown (h.isRim_partner (isRim_sideUp s))).1.symm

/-- **The surfaces after the move agree**: the sides are glued with the same ends together. -/
theorem merge_vertexMap (h : L.CanMerge) (s : (τ ⊕ Unit) × Fin 3) :
    (merge (canMerge_iff.1 h)).vertexMap (Prod.map (mergedEquiv τ) id s) = h.merge.map s := by
  ext1 a
  have := vertexBefore_vertexMap (canMerge_iff.1 h) (Prod.map (mergedEquiv τ) id s) a
  rwa [vertexBefore_one, vertexBefore_one, sideBefore_mergedEquiv] at this

end Published2.Links.ClosedTriangleGluing
