/-
The walk around an edge of glued ideal tetrahedra and the official walk around an edge.
-/
import Canon.Lemmas.Links2.Proofs.GluedTriangulation.IdealGlue
import Canon.Published2.EdgeDegree

/-!
# Walking around an edge of glued tetrahedra

In the proofs a walk around an edge of matched ideal tetrahedra goes through flags: a tetrahedron
with the two faces by which the walk enters and leaves it, and with an order of the ends of the edge
between them.  Without this order a flag is a place of the official walk, and the steps are the
same.

## Main results

* `Published2.Links.IdealGluing.corner_next`: the steps agree.
* `Published2.Links.IdealGluing.eq_next_iff`: the official step and the gluing of the ends of the
  edge determine the step of the proofs.
-/

namespace Published2.Links.IdealGluing

variable {ι : Type*} {D : Canon.IdealGluing ι}

/-- The place of the official walk that a flag gives: its tetrahedron with the two faces. -/
def corner (F : Canon.IdealGluing.Flag ι) : EdgeDegree.Corner ι :=
  ⟨(F.1, F.2 2, F.2 3), F.2.injective.ne (by decide)⟩

/-- Every place of the official walk comes from a flag. -/
theorem corner_surjective :
    Function.Surjective (corner : Canon.IdealGluing.Flag ι → EdgeDegree.Corner ι) := by
  have h : ∀ a b : Fin 4, a ≠ b → ∃ τ : Equiv.Perm (Fin 4), τ 2 = a ∧ τ 3 = b := by decide
  rintro ⟨⟨i, a, b⟩, hab⟩
  obtain ⟨τ, rfl, rfl⟩ := h a b hab
  exact ⟨(i, τ), rfl⟩

/-- **The next flag around an edge lies over the next place of the official walk**, for all flags of
all matched ideal tetrahedra. -/
theorem corner_next (h : D.IsMatched) (F : Canon.IdealGluing.Flag ι) :
    corner (D.next F) = EdgeDegree.next (pairing D h) (corner F) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_)) <;>
    simp [corner, EdgeDegree.next, Canon.IdealGluing.next]

/-- The next flag around an edge is the one over the next place of the official walk in which the
first end of the edge is the one glued to the first end before. -/
theorem eq_next_iff (h : D.IsMatched) (F F' : Canon.IdealGluing.Flag ι) :
    F' = D.next F ↔ corner F' = EdgeDegree.next (pairing D h) (corner F) ∧
      F'.2 0 = (pairing D h).vertexMap (F.1, F.2 3) (F.2 0) := by
  have h0 : (D.next F).2 0 = (pairing D h).vertexMap (F.1, F.2 3) (F.2 0) :=
    congrArg (D.perm F.1 (F.2 3) * F.2) (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide))
  rw [← corner_next, ← h0]
  refine ⟨fun e => e ▸ ⟨rfl, rfl⟩, fun ⟨e, e0⟩ => ?_⟩
  have e' := congrArg Subtype.val e
  have e1 : F'.1 = (D.next F).1 := congrArg (fun x => x.1) e'
  have e2 : F'.2 2 = (D.next F).2 2 := congrArg (fun x => x.2.1) e'
  have e3 : F'.2 3 = (D.next F).2 3 := congrArg (fun x => x.2.2) e'
  refine Prod.ext e1 (Equiv.ext fun k => ?_)
  obtain ⟨j, hj⟩ := (D.next F).2.surjective (F'.2 1)
  have hj1 : j = 1 := by
    fin_cases j
    · exact F'.2.injective (e0.trans hj)
    · rfl
    · exact F'.2.injective (e2.trans hj)
    · exact F'.2.injective (e3.trans hj)
  fin_cases k
  · exact e0
  · exact (hj1 ▸ hj).symm
  · exact e2
  · exact e3

end Published2.Links.IdealGluing
