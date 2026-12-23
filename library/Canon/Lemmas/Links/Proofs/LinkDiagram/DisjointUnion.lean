import Canon.Lemmas.Diagram.FlypeExamples
import Canon.Lemmas.Diagram.Raw.Relabel
import Canon.Lemmas.Khovanov.DisjointUnion
import Canon.Published.LinkDiagram.DisjointUnion

/-!
# Disjoint unions of codes of diagrams

A structure `Diagram.PD.Decomposition` distributes the crossings and the loops of the code of a
diagram over the codes of a family, so that the crossings of each member keep their order and the
ends at a crossing keep their numbers. The predicate `Published.LinkDiagram.IsDisjointUnion` allows
any numbering of the crossings and of the ends at each crossing. So the two agree up to a
relabelling of the code.

## Main results

* `Published.Links.DisjointUnion.isDisjointUnion_iff`: the agreement up to a relabelling.
* `Published.Links.DisjointUnion.isDisjointUnion_curlRotated`: a disjoint union without a
  decomposition.
-/

open Diagram Diagram.PD Published.LinkDiagram

namespace Published.Links.DisjointUnion

variable {n : ℕ} {D D' : PD} {Dc : Fin n → PD}

/-- A code with a decomposition is the disjoint union of the parts. -/
theorem isDisjointUnion_of_decomposition (E : D.Decomposition Dc) : IsDisjointUnion Dc D := by
  refine ⟨?_, Equiv.ofBijective _ E.bijective, 0, fun i c j => ?_, fun i c j => ?_⟩
  · simpa using (Fintype.card_congr E.loop).symm
  · simpa using E.edge_crossing i (c, j)
  · simpa using E.isOver_crossing i (c, j)

/-- A relabelling of a disjoint union is a disjoint union. -/
theorem isDisjointUnion_of_iso (h : IsDisjointUnion Dc D) (h' : D.Iso D') :
    IsDisjointUnion Dc D' := by
  obtain ⟨hl, e, r, he, ho⟩ := h
  obtain ⟨hl', e', r', he', ho'⟩ := h'
  refine ⟨hl'.symm.trans hl, e.trans e', fun z => r z + r' (e z), fun i c j => ?_, fun i c j => ?_⟩
  · rw [Equiv.trans_apply, ← add_assoc, he', he, Equiv.trans_apply, add_assoc]
  · rw [Equiv.trans_apply, ← add_assoc, ho', ho]

/-- A disjoint union is a relabelling of a code with a decomposition, whose crossings are numbered
one part after the other. -/
theorem exists_decomposition (h : IsDisjointUnion Dc D) :
    ∃ D' : PD, Nonempty (D'.Decomposition Dc) ∧ D'.Iso D := by
  obtain ⟨hl, e, r, he, ho⟩ := h
  let g : (Σ i, (Dc i).Crossing) ≃ Fin (∑ i, (Dc i).numCrossings) := finSigmaFinEquiv
  let arc : (Σ i, (Dc i).Crossing) → ZMod 4 → Fin (∑ i, (Dc i).numCrossings) × ZMod 4 := fun z j =>
    (g ⟨z.1, ((Dc z.1).edge (z.2, j)).1⟩, ((Dc z.1).edge (z.2, j)).2)
  let edge : Fin (∑ i, (Dc i).numCrossings) × ZMod 4 → Fin (∑ i, (Dc i).numCrossings) × ZMod 4 :=
    fun d => arc (g.symm d.1) d.2
  let over : (Σ i, (Dc i).Crossing) → ZMod 4 → Bool := fun z j => (Dc z.1).isOver (z.2, j)
  have hedge : ∀ z j, edge (g z, j) = arc z j := fun z j =>
    congrArg (fun z => arc z j) (g.symm_apply_apply z)
  have hover : ∀ z j, over (g.symm (g z)) j = over z j := fun z j =>
    congrArg (fun z => over z j) (g.symm_apply_apply z)
  have hmono : ∀ i, StrictMono fun c => g ⟨i, c⟩ := fun i c c' h => by
    rw [Fin.lt_def, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
    exact Nat.add_lt_add_left h _
  have hee : ∀ d, edge (edge d) = d := fun ⟨c, j⟩ => by
    obtain ⟨z, rfl⟩ := g.surjective c
    exact (congrArg edge (hedge z j)).trans ((hedge _ _).trans
      (congrArg (fun d => (g ⟨z.1, d.1⟩, d.2)) ((Dc z.1).edge_edge (z.2, j))))
  have hne : ∀ d, edge d ≠ d := fun ⟨c, j⟩ => by
    obtain ⟨z, rfl⟩ := g.surjective c
    rw [hedge]
    intro h
    refine (Dc z.1).edge_ne (z.2, j) (Prod.ext ?_ (Prod.mk.inj h).2)
    exact eq_of_heq (Sigma.mk.inj (g.injective (Prod.mk.inj h).1)).2
  have hconj : ∀ c i, D.edge (e (g.symm c), i + r (g.symm c)) =
      (e (g.symm (edge (c, i)).1), (edge (c, i)).2 + r (g.symm (edge (c, i)).1)) := fun c j => by
    obtain ⟨z, rfl⟩ := g.surjective c
    rw [hedge, g.symm_apply_apply, he z.1 z.2 j]
    simp only [arc, g.symm_apply_apply]
  have hplanar : Fact (IsPlanarPairing edge) := by
    refine ⟨(isPlanarPairing_iff hee).2 (planar_of_relabel D.edge_edge hee (e.symm.trans g)
      (fun c => - r (e.symm c)) (fun c i => ?_) ((isPlanarPairing_iff D.edge_edge).1 D.planar.out))⟩
    obtain ⟨⟨a, x⟩, rfl⟩ := e.surjective c
    have h := he a x (i - r ⟨a, x⟩)
    rw [sub_add_cancel] at h
    simp only [h, Equiv.trans_apply, e.symm_apply_apply, ← sub_eq_add_neg, add_sub_cancel_right]
    exact hedge _ _
  exact ⟨⟨_, edge, hee, hne, fun d => over (g.symm d.1) d.2, fun c i => (Dc _).isOver_rot _ i,
    ∑ i, (Dc i).loops⟩, ⟨⟨fun i c => g ⟨i, c⟩, finSigmaFinEquiv, g.bijective, hmono,
      fun i d => hedge ⟨i, d.1⟩ d.2, fun i d => hover ⟨i, d.1⟩ d.2⟩⟩, hl.symm, g.symm.trans e,
    fun c => r (g.symm c), hconj, fun c i => ho _ _ _⟩

/-- **Disjoint unions and decompositions.** For every code `D` and every finite family `Dc` of
codes, `D` is the disjoint union of the family, `Published.LinkDiagram.IsDisjointUnion`, if and only
if it is a relabelling of a code with a decomposition `Diagram.PD.Decomposition` into the family. -/
theorem isDisjointUnion_iff :
    IsDisjointUnion Dc D ↔ ∃ D' : PD, Nonempty (D'.Decomposition Dc) ∧ D'.Iso D :=
  ⟨exists_decomposition, fun ⟨_, ⟨E⟩, h⟩ =>
    isDisjointUnion_of_iso (isDisjointUnion_of_decomposition E) h⟩

open FlypeExample in
/-- **A relabelling can be needed.** The code `curlRotated` of a diagram with one crossing is the
disjoint union, `Published.LinkDiagram.IsDisjointUnion`, of the one-member family of `curl`, another
code of the same diagram; but the ends at the crossing have other numbers, so that it has no
decomposition `Diagram.PD.Decomposition` into this family. -/
theorem isDisjointUnion_curlRotated :
    IsDisjointUnion (fun _ : Fin 1 => curl) curlRotated ∧
      IsEmpty (curlRotated.Decomposition fun _ : Fin 1 => curl) := by
  refine ⟨isDisjointUnion_of_iso (isDisjointUnion_of_decomposition
    ⟨fun _ c => c, Equiv.uniqueSigma _, ?_, fun _ => strictMono_id, fun _ _ => rfl, fun _ _ => rfl⟩)
    (by decide), ⟨fun E => ?_⟩⟩
  · exact ⟨fun a b h => Sigma.ext (Subsingleton.elim _ _) (heq_of_eq h), fun c => ⟨⟨0, c⟩, rfl⟩⟩
  · have h := congrArg Prod.snd (E.edge_crossing 0 (0, 0))
    rw [Subsingleton.elim (E.crossing 0 (0 : Fin 1)) (0 : Fin 1)] at h
    change (curlRotated.edge (0, 0)).2 = (curl.edge (0, 0)).2 at h
    exact absurd h (by decide)

end Published.Links.DisjointUnion
