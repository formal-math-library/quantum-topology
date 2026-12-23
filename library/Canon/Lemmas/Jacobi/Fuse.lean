import Canon.Lemmas.Jacobi.TangleIso

/-!
# The pairing of a diagram with two legs merged

The graph of `D.fuse p q hpq` is described by two facts: the old half-edges are paired as before
(under the embedding `fun x => Diagram.fuseEquiv p q hpq (Sum.inl x)`), and slot `0` of the new
vertex is paired with the remaining leg `p`.
-/

namespace Jacobi

namespace Diagram

variable {V L W M : Type*}

theorem ofPerm_pair_apply {α : Type*} [Finite W] [Finite M] (e : α ≃ HalfEdge W M)
    (p : Equiv.Perm α) (hp) (hp') (a : α) : (ofPerm e p hp hp').pair (e a) = e (p a) := by
  simp [ofPerm]

variable [DecidableEq L] (p q : L) (hpq : p ≠ q)

@[simp]
theorem fuseEquiv_inl_inl (v : V) (i : Fin 3) :
    fuseEquiv p q hpq (Sum.inl (Sum.inl (v, i))) = Sum.inl (some v, i) := rfl

@[simp]
theorem fuseEquiv_inl_inr_right :
    fuseEquiv (V := V) p q hpq (Sum.inl (Sum.inr q)) = Sum.inl (none, 1) := by
  simp [fuseEquiv]

@[simp]
theorem fuseEquiv_inl_inr_left :
    fuseEquiv (V := V) p q hpq (Sum.inl (Sum.inr p)) = Sum.inl (none, 2) := by
  simp [fuseEquiv, hpq]

theorem fuseEquiv_inl_inr_of_ne {l : L} (hq : l ≠ q) (hp : l ≠ p) :
    fuseEquiv (V := V) p q hpq (Sum.inl (Sum.inr l)) = Sum.inr ⟨l, hq⟩ := by
  simp [fuseEquiv, hq, hp]

@[simp]
theorem fuseEquiv_inr_zero :
    fuseEquiv (V := V) p q hpq (Sum.inr 0) = Sum.inl (none, 0) := by
  simp [fuseEquiv]

@[simp]
theorem fuseEquiv_inr_one :
    fuseEquiv (V := V) p q hpq (Sum.inr 1) = Sum.inr ⟨p, hpq⟩ := by
  simp [fuseEquiv]

end Diagram

namespace TangleDiagram

open Diagram

variable {S : Type} {κ : S → SiteKind} (D : TangleDiagram S) {p q : D.L} (hpq : p ≠ q)

/-- In a diagram with two legs merged the old half-edges are paired as before. -/
theorem fuse_pair_emb (x : HalfEdge D.V D.L) :
    (D.fuse p q hpq).graph.pair (fuseEquiv p q hpq (Sum.inl x))
      = fuseEquiv p q hpq (Sum.inl (D.graph.pair x)) := by
  unfold fuse
  dsimp only
  rw [ofPerm_pair_apply]
  rfl

/-- Slot `0` of the new vertex is joined to the remaining leg. -/
theorem fuse_pair_none_zero :
    (D.fuse p q hpq).graph.pair (Sum.inl (none, 0)) = Sum.inr ⟨p, hpq⟩ := by
  unfold fuse
  dsimp only
  rw [← fuseEquiv_inr_zero p q hpq, ofPerm_pair_apply]
  simp

/-- The remaining leg is joined to slot `0` of the new vertex. -/
theorem fuse_pair_leg :
    (D.fuse p q hpq).graph.pair (Sum.inr ⟨p, hpq⟩) = Sum.inl (none, 0) :=
  (((D.fuse p q hpq).graph.pair_eq_iff).mp (fuse_pair_none_zero D hpq)).symm

/-- Every half-edge of a diagram with two legs merged is an old half-edge, slot `0` of the new
vertex, or the half-edge of the remaining leg. -/
theorem fuse_cases (z : HalfEdge (Option D.V) {l : D.L // l ≠ q}) :
    (∃ x : HalfEdge D.V D.L, z = fuseEquiv p q hpq (Sum.inl x)) ∨ z = Sum.inl (none, 0) ∨
      z = Sum.inr ⟨p, hpq⟩ := by
  obtain ⟨y, rfl⟩ := (fuseEquiv (V := D.V) p q hpq).surjective z
  rcases y with x | i
  · exact Or.inl ⟨x, rfl⟩
  · fin_cases i
    · exact Or.inr (Or.inl (fuseEquiv_inr_zero p q hpq))
    · exact Or.inr (Or.inr (fuseEquiv_inr_one p q hpq))

/-- A diagram with two legs merged is identified with another diagram as soon as bijections of
vertices and legs respect the pairing of the old half-edges and the edge at the new vertex. -/
theorem Iso.of_fuse {E : TangleDiagram S} (f : Option D.V ≃ E.V) (g : {l : D.L // l ≠ q} ≃ E.L)
    (h1 : ∀ x : HalfEdge D.V D.L,
      E.graph.pair (halfEdgeEquiv f g (fuseEquiv p q hpq (Sum.inl x)))
        = halfEdgeEquiv f g (fuseEquiv p q hpq (Sum.inl (D.graph.pair x))))
    (h2 : E.graph.pair (Sum.inl (f none, 0)) = Sum.inr (g ⟨p, hpq⟩))
    (hlegs : ∀ s, (κ s).SameLegs (E.legs s) (((D.fuse p q hpq).legs s).map g)) :
    Iso κ (D.fuse p q hpq) E := by
  refine Iso.of_pair f g (fun z => ?_) hlegs
  rcases fuse_cases D hpq z with ⟨x, rfl⟩ | rfl | rfl
  · exact (h1 x).trans (congrArg (halfEdgeEquiv f g) (fuse_pair_emb D hpq x).symm)
  · exact h2.trans (congrArg (halfEdgeEquiv f g) (fuse_pair_none_zero D hpq).symm)
  · refine Eq.trans ?_ (congrArg (halfEdgeEquiv f g) (fuse_pair_leg D hpq).symm)
    exact (E.graph.pair_eq_iff).mpr h2.symm

end TangleDiagram

end Jacobi
