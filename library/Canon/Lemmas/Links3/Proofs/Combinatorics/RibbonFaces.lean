import Canon.Combinatorics.RibbonGraph.BollobasRiordan
import Canon.Other.Proofs.Knot.Tangle.ArcDiagram
import Canon.Other.Proofs.Lemmas.Knot.StateCircles

/-!
# The faces of a combinatorial map

`Canon.RegionTree.numFaces arc turn` counts the faces of a combinatorial map, given by the map `arc`
that exchanges the two ends of every edge and the map `turn` that goes to the next half-edge at a
vertex. The boundary circles of a ribbon graph are the same faces, with one circle more for every
vertex at which no half-edge lies.

## Main results

* `Published3.Links.numBoundary_univ_eq`: the boundary circles of a ribbon graph.
* `Published3.Links.exists_ribbonGraph_numBoundary_eq`: every combinatorial map is that of a ribbon
  graph whose boundary circles are its faces.
-/

namespace Published3.Links

open Combinatorics

/-- The classes under a permutation are its cycles, fixed points included. -/
theorem numClassesUnder_perm {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    Canon.numClassesUnder σ id = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) := by
  rw [Canon.numClassesUnder_eq_card_quotient σ.injective Function.injective_id]
  refine Nat.card_congr (Quotient.congr (Equiv.refl _) fun a b => ?_)
  constructor
  · intro h
    show σ.SameCycle a b
    induction h with
    | rel a b h =>
      rcases h with rfl | rfl
      · exact Equiv.Perm.sameCycle_apply_right.2 (.refl σ a)
      · exact .refl σ a
    | refl a => exact .refl σ a
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  · intro h
    obtain ⟨k, -, rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq' (f := σ) h
    clear h
    induction k with
    | zero => exact .refl _
    | succ k ih =>
      refine .trans _ _ _ ih (.rel _ _ (Or.inl ?_))
      rw [pow_succ', Equiv.Perm.mul_apply]

section Boundary

variable {V H : Type} [Finite V] [Fintype H] [DecidableEq H] (G : RibbonGraph V H)

/-- **The faces of a ribbon graph.** The boundary circles of the surface of a ribbon graph are the
faces of its combinatorial map, together with one circle for every vertex at which no half-edge
lies. -/
theorem numBoundary_univ_eq :
    G.numBoundary Set.univ =
      Canon.RegionTree.numFaces G.flip G.next + (Set.range G.vert)ᶜ.ncard := by
  have h : (fun x => G.next (G.flip x)) = G.next * G.flipOn Set.univ := by
    funext x
    simp [RibbonGraph.flipOn]
  rw [RibbonGraph.numBoundary, Canon.RegionTree.numFaces, h, numClassesUnder_perm]

end Boundary

/-- **The faces of a combinatorial map.** An involution `arc` without fixed points and a permutation
`turn` of finitely many half-edges are the exchange of the ends of the edges and the cyclic orders
of a ribbon graph, with the cycles of `turn` for its vertices, and the faces of the combinatorial
map are as many as the boundary circles of this ribbon graph. -/
theorem exists_ribbonGraph_numBoundary_eq {H : Type} [Fintype H] [DecidableEq H]
    (arc turn : Equiv.Perm H) (h₁ : ∀ x, arc (arc x) = x) (h₂ : ∀ x, arc x ≠ x) :
    ∃ G : RibbonGraph (Quotient (Equiv.Perm.SameCycle.setoid turn)) H,
      G.flip = arc ∧ G.next = turn ∧
        Canon.RegionTree.numFaces arc turn = G.numBoundary Set.univ := by
  let G : RibbonGraph (Quotient (Equiv.Perm.SameCycle.setoid turn)) H :=
    { vert := Quotient.mk _
      flip := arc
      flip_flip := h₁
      flip_ne := h₂
      next := turn
      vert_next := fun x => Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (.refl turn x))
      exists_pow_next_eq := fun x y h =>
        (Equiv.Perm.SameCycle.exists_pow_eq' (Quotient.exact h)).imp fun _ => And.right }
  refine ⟨G, rfl, rfl, ?_⟩
  rw [numBoundary_univ_eq G, Set.range_eq_univ.2 Quotient.mk_surjective, Set.compl_univ,
    Set.ncard_empty, add_zero]

end Published3.Links
