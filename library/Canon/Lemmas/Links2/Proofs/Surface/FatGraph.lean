/-
The fat graphs of the proofs on mapping classes.
-/
import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Classical
import Canon.Lemmas.Surface.FatGraph.Defs

/-!
# Fat graphs of the proofs and the official ones

A fat graph of the proofs on mapping classes consists of its darts with the rotation at their tails
and the reversal, and has some marked vertices.  It is an official fat graph without marked
plaquettes in which every vertex meets a link, together with a set of vertices, and all such pairs
arise.

## Main statements

* `Published2.Links.SurfaceFatGraph.toFatGraph`: the official fat graph.
* `Published2.Links.SurfaceFatGraph.exists_toFatGraph_equiv`: all of them arise.
-/

open Equiv.Perm

namespace Published2.Links.SurfaceFatGraph

/-- The official fat graph of a fat graph of the proofs.  Its vertices are the cycles of the
rotation, and the link named after a dart runs along the edge towards the tail of the dart. -/
def toFatGraph (G : Surface.FatGraph) : FatGraph (Quotient (SameCycle.setoid G.σ)) G.Dart where
  reverse := G.τ
  reverse_reverse := G.τ_τ
  reverse_ne := G.τ_ne
  target := Quotient.mk _
  next := G.σ
  target_next _ := Quotient.sound (sameCycle_apply_left.2 (SameCycle.refl _ _))
  sameCycle _ _ := Quotient.exact
  finite_links := G.finite_dart
  finite_vertices := inferInstance
  marked := ∅
  marked_face _ := Iff.rfl
  markedVertices := ∅
  target_ne_markedVertices _ _ h := h.elim

/-- Links in one cycle of the rotation have the same target. -/
theorem target_eq_of_sameCycle {V L : Type*} (Γ : FatGraph V L) {i j : L}
    (h : Γ.next.SameCycle i j) : Γ.target i = Γ.target j := by
  obtain ⟨n, rfl⟩ := h
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [zpow_add_one, mul_apply, ← ih, Γ.target_next]
  | pred n ih =>
    rw [zpow_sub_one, mul_apply, ← ih, ← Γ.target_next (Γ.next⁻¹ i), ← mul_apply, mul_inv_cancel,
      one_apply]

/-- **All fat graphs arise**: every official fat graph without marked plaquettes in which every
vertex meets a link, with any set `P` of its vertices, is that of a fat graph of the proofs whose
marked vertices are those in `P`, up to the names of the links and vertices. -/
theorem exists_toFatGraph_equiv {V : Type*} {L : Type} (Γ : FatGraph V L) (hΓ : Γ.marked = ∅)
    (hV : Function.Surjective Γ.target) (P : Set V) :
    ∃ (G : Surface.FatGraph) (δ : L ≃ G.Dart) (ν : V ≃ Quotient (SameCycle.setoid G.σ)),
      (∀ i, δ (Γ.reverse i) = (toFatGraph G).reverse (δ i)) ∧
      (∀ i, δ (Γ.next i) = (toFatGraph G).next (δ i)) ∧
      (∀ i, ν (Γ.target i) = (toFatGraph G).target (δ i)) ∧
      (∀ i, i ∈ Γ.marked ↔ δ i ∈ (toFatGraph G).marked) ∧
      (∀ v, v ∈ Γ.markedVertices ↔ ν v ∈ (toFatGraph G).markedVertices) ∧
      ∀ i, δ i ∈ G.marked ↔ Γ.target i ∈ P := by
  have := Γ.finite_links
  let G : Surface.FatGraph :=
    { Dart := L
      σ := Γ.next
      τ := Γ.reverse
      τ_τ := Γ.reverse_reverse
      τ_ne := Γ.reverse_ne
      marked := Γ.target ⁻¹' P
      σ_mem_marked := fun d => by rw [Set.mem_preimage, Γ.target_next, Set.mem_preimage] }
  refine ⟨G, Equiv.refl L, (Equiv.ofBijective (Quotient.lift Γ.target fun _ _ =>
    target_eq_of_sameCycle Γ : Quotient (SameCycle.setoid G.σ) → V) ⟨?_, ?_⟩).symm, fun _ => rfl,
    fun _ => rfl, fun i => (Equiv.symm_apply_eq _).2 rfl, fun i => by rw [hΓ]; rfl, fun v => ?_,
    fun _ => Iff.rfl⟩
  · rintro ⟨i⟩ ⟨j⟩ hij
    exact Quotient.sound (Γ.sameCycle i j hij)
  · intro v
    obtain ⟨i, rfl⟩ := hV v
    exact ⟨Quotient.mk _ i, rfl⟩
  · obtain ⟨i, rfl⟩ := hV v
    exact ⟨fun h => Γ.target_ne_markedVertices i _ h rfl, fun h => h.elim⟩

end Published2.Links.SurfaceFatGraph
