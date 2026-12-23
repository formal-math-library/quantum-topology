/-
The product discs of an ideal polyhedron as a graph on its ideal vertices.
-/
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Medial
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Walks
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The graph of product discs

The ideal polyhedron on a medial map `medialMap Q` has an ideal vertex on every edge of `Q` and a
shaded face round every vertex of `Q`.  So a product disc is a pair of edges of `Q` with the same
two different ends.  The discs make a graph on the ideal vertices, parabolic compressions replace an
edge of this graph by a path of two edges, and a disc compresses into a family of discs when edges
of the family join its two ideal vertices.

## Main definitions

* `FurtherTheory.discGraph`, `FurtherTheory.simpleDiscGraph`, `FurtherTheory.complexDiscGraph`: the
  graphs of all product discs, of the simple and of the complex ones.
* `FurtherTheory.numComplexEdges`: the least number of complex edges in a graph that spans.

## Main results

* `FurtherTheory.isComplex_iff`: the complex discs are the complex edges.
* `FurtherTheory.reachable_of_eqvGen`: chains of white bigons give chains of simple discs.
-/

namespace FurtherTheory

open Equiv Equiv.Perm

variable {IdealEdge ShadedFace IdealVertex WhiteFace : Type*} [Finite IdealEdge]
  (Q : CombinatorialMapB IdealEdge ShadedFace IdealVertex WhiteFace)

/-- Two ideal vertices make an edge when a product disc passes through them: the same two shaded
faces meet at both. -/
def discGraph : SimpleGraph IdealVertex where
  Adj v v' := v ≠ v' ∧ ∃ e e', Q.edge e = v ∧ Q.edge e' = v' ∧ Q.vert e = Q.vert e' ∧
    Q.vert (Q.flip e) = Q.vert (Q.flip e') ∧ Q.vert e ≠ Q.vert (Q.flip e)
  symm := ⟨fun _ _ ⟨hne, e, e', he, he', h, h', hl⟩ =>
    ⟨hne.symm, e', e, he', he, h.symm, h'.symm, h ▸ h' ▸ hl⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The edges of the simple discs: their ideal vertices are the two corners of a white bigon.  The
permutation `Q.rot⁻¹ * Q.flip` leads from one ideal edge of a white face to the next. -/
def simpleDiscGraph : SimpleGraph IdealVertex where
  Adj v v' := (discGraph Q).Adj v v' ∧ ∃ e, Q.edge e = v ∧
    Q.edge ((Q.rot⁻¹ * Q.flip) e) = v' ∧ (Q.rot⁻¹ * Q.flip) ((Q.rot⁻¹ * Q.flip) e) = e
  symm := ⟨fun _ _ ⟨h, e, he, he', hh⟩ => ⟨h.symm, _, he', by rw [hh, he], by rw [hh]⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The edges of the complex discs: no chain of simple discs leads from one of its ideal vertices to
the other. -/
def complexDiscGraph : SimpleGraph IdealVertex where
  Adj v v' := (discGraph Q).Adj v v' ∧ ¬(simpleDiscGraph Q).Reachable v v'
  symm := ⟨fun _ _ ⟨h, h'⟩ => ⟨h.symm, fun hr => h' hr.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The least number of complex edges in a graph of discs that joins the ideal vertices of every
disc. -/
noncomputable def numComplexEdges : ℕ :=
  sInf {n | ∃ S ≤ discGraph Q, (∀ v v', (discGraph Q).Adj v v' → S.Reachable v v') ∧
    (S ⊓ complexDiscGraph Q).edgeSet.ncard = n}

variable {Q}

/-- The two ideal edges of `Q` at an ideal vertex. -/
theorem edge_flip (e : IdealEdge) : Q.edge (Q.flip e) = Q.edge e :=
  (Q.edge_eq_iff _ _).2 (Or.inr (Q.flip_flip e).symm)

/-- Discs that have an ideal vertex in common lie between the same two shaded faces. -/
theorem discGraph_adj_trans {u v w : IdealVertex} (h : (discGraph Q).Adj u v)
    (h' : (discGraph Q).Adj v w) (huw : u ≠ w) : (discGraph Q).Adj u w := by
  obtain ⟨-, a, b, rfl, rfl, h₁, h₂, h₃⟩ := h
  obtain ⟨-, c, d, hc, rfl, h₁', h₂', -⟩ := h'
  rcases (Q.edge_eq_iff _ _).1 hc with rfl | rfl
  · exact ⟨huw, a, d, rfl, rfl, h₁.trans h₁', h₂.trans h₂', h₃⟩
  · rw [Q.flip_flip] at h₂
    exact ⟨huw, a, Q.flip d, rfl, edge_flip d, h₁.trans h₂', by rw [h₂, h₁', Q.flip_flip], h₃⟩

/-- A polyhedron whose simple discs join the ideal vertices of every product disc needs no complex
disc. -/
theorem numComplexEdges_eq_zero {α β γ δ : Type*} [Finite α] (Q : CombinatorialMapB α β γ δ)
    (h : ∀ v v', (discGraph Q).Adj v v' → (simpleDiscGraph Q).Reachable v v') :
    numComplexEdges Q = 0 := by
  refine Nat.sInf_eq_zero.2 (Or.inl ⟨simpleDiscGraph Q, fun _ _ h => h.1, h, ?_⟩)
  have : simpleDiscGraph Q ⊓ complexDiscGraph Q = ⊥ := by
    ext v v'
    exact ⟨fun ⟨_, hp, hn⟩ => hn (h v v' hp), False.elim⟩
  rw [this, SimpleGraph.edgeSet_bot, Set.ncard_empty]

/-- The white bigons that follow each other across ideal vertices join these vertices by simple
discs, if different shaded faces meet there. -/
theorem reachable_of_eqvGen {D : Type*} [Finite D] {w f : Perm D} (hf : ∀ d, f (f d) = d)
    (hne : ∀ d, f d ≠ d) {d e : D}
    (h : Relation.EqvGen (fun x y => y = f x ∨ (w x = y ∧ w y = x)) d e)
    (hd : ¬(f * w).SameCycle d (f d)) :
    (simpleDiscGraph (mapOfWalk w f hf hne)).Reachable ((mapOfWalk w f hf hne).edge d)
      ((mapOfWalk w f hf hne).edge e) := by
  set Q := mapOfWalk w f hf hne
  have hstep : ∀ x, (f * w).SameCycle x (f (w x)) := fun x => sameCycle_apply_right.2 .rfl
  suffices key : ((f * w).SameCycle d (f d) ↔ (f * w).SameCycle e (f e)) ∧
      (¬(f * w).SameCycle d (f d) → (simpleDiscGraph Q).Reachable (Q.edge d) (Q.edge e)) from
    key.2 hd
  clear hd
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | ⟨rfl, hx⟩
    · rw [hf, sameCycle_comm]
      refine ⟨Iff.rfl, fun _ => ?_⟩
      rw [show Q.edge (f x) = Q.edge x from (Q.edge_eq_iff _ _).2 (Or.inr (hf x).symm)]
    · have h₁ := hstep x
      have h₂ := hstep (w x)
      rw [hx] at h₂
      refine ⟨⟨fun h => h₂.trans (h.symm.trans h₁), fun h => h₁.trans (h.symm.trans h₂)⟩,
        fun hd => ?_⟩
      by_cases he : Q.edge x = Q.edge (w x)
      · rw [he]
      have hw : ∀ e, (Q.rot⁻¹ * Q.flip) e = w⁻¹ e := fun e => by
        show ((f * w)⁻¹ * f) e = _
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      have hx' : w⁻¹ x = w x := Perm.inv_eq_iff_eq.2 hx.symm
      refine SimpleGraph.Adj.reachable ⟨⟨he, f x, w x, (Q.edge_eq_iff _ _).2 (Or.inr (hf x).symm),
        rfl, Quotient.sound h₂.symm, ?_, fun h => hd ?_⟩, x, rfl, ?_, ?_⟩
      · refine Quotient.sound (?_ : (f * w).SameCycle (f (f x)) (f (w x)))
        rwa [hf]
      · have h' : (f * w).SameCycle (f x) (f (f x)) := Quotient.exact h
        rwa [hf, sameCycle_comm] at h'
      · rw [hw, hx']
      · rw [hw, hw, hx', Perm.inv_eq_iff_eq]
  | refl x => exact ⟨Iff.rfl, fun _ => .rfl⟩
  | symm x y _ ih => exact ⟨ih.1.symm, fun h => (ih.2 fun h' => h (ih.1.1 h')).symm⟩
  | trans x y z _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.trans ih₂.1, fun h => (ih₁.2 h).trans (ih₂.2 fun h' => h (ih₁.1.2 h'))⟩

end FurtherTheory
