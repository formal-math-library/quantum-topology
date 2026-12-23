import Canon.CombinatorialMap.Basic
import Canon.Lemmas.Graph.PlaneFrontier

/-!
# The exchange of the two darts of an edge

The proofs about plane graphs name the darts of a graph with the edges `E` by the pairs in
`E × Bool`, and exchange the two darts of an edge by `CombinatorialMapB.edgeFlip E`.  Together with
any rotation this is an official combinatorial map, and in every official combinatorial map the
darts can be named in this way.
-/

namespace Published3.Links.EdgeFlip

open Equiv CombinatorialMapB

/-- The permutation `edgeFlip` exchanges the ends of the edges in an official combinatorial map with
any given rotation. -/
theorem exists_map_flip_eq {E : Type*} [Finite E] (σ : Perm (E × Bool)) :
    ∃ M : CombinatorialMapB (E × Bool) (Quotient (Perm.SameCycle.setoid σ)) E
        (Quotient (Perm.SameCycle.setoid (σ⁻¹ * edgeFlip E))),
      M.rot = σ ∧ M.flip = edgeFlip E ∧ M.edge = Prod.fst :=
  ⟨{ rot := σ
     flip := edgeFlip E
     vert := Quotient.mk _
     edge := Prod.fst
     face := Quotient.mk _
     flip_flip := edgeFlip_edgeFlip
     flip_ne := edgeFlip_ne
     vert_surjective := Quotient.mk_surjective
     edge_surjective := fun e => ⟨(e, false), rfl⟩
     face_surjective := Quotient.mk_surjective
     vert_eq_iff := fun _ _ => Quotient.eq
     edge_eq_iff := fun ⟨e, b⟩ ⟨e', b'⟩ => by
       rw [edgeFlip_apply]
       cases b <;> cases b' <;> simp [eq_comm]
     face_eq_iff := fun _ _ => Quotient.eq }, rfl, rfl, rfl⟩

/-- In an official combinatorial map the darts can be named by an edge and a bit so that `flip`
becomes `edgeFlip`. -/
theorem exists_equiv_flip {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F) :
    ∃ φ : D ≃ E × Bool, (∀ d, (φ d).1 = M.edge d) ∧ ∀ d, φ (M.flip d) = edgeFlip E (φ d) := by
  classical
  choose s hs using M.edge_surjective
  have h (d : D) : d = s (M.edge d) ∨ d = M.flip (s (M.edge d)) :=
    (M.edge_eq_iff _ _).1 (hs (M.edge d))
  have hf (d : D) : M.edge (M.flip d) = M.edge d :=
    (M.edge_eq_iff _ _).2 (.inr (M.flip_flip d).symm)
  refine ⟨{ toFun := fun d => (M.edge d, decide (d = s (M.edge d)))
            invFun := fun x => if x.2 then s x.1 else M.flip (s x.1)
            left_inv := fun d => ?_
            right_inv := fun ⟨e, b⟩ => ?_ }, fun _ => rfl, fun d => ?_⟩
  · by_cases hd : d = s (M.edge d)
    · simp [← hd]
    · simpa [hd] using ((h d).resolve_left hd).symm
  · cases b <;> simp [hf, hs, M.flip_ne]
  · change (M.edge (M.flip d), decide (M.flip d = s (M.edge (M.flip d)))) =
      (M.edge d, !decide (d = s (M.edge d)))
    rw [hf]
    by_cases hd : d = s (M.edge d)
    · simp [← hd, M.flip_ne]
    · have h' : M.flip d = s (M.edge d) :=
        (congrArg M.flip ((h d).resolve_left hd)).trans (M.flip_flip _)
      simp [hd, h']

end Published3.Links.EdgeFlip
