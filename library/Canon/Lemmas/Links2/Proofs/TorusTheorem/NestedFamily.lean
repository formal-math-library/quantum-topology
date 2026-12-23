/-
The nested families of the proofs and their tree.
-/
import Canon.Lemmas.Links2.NestedSets.Basic
import Canon.Lemmas.Links2.NestedSets.DualTree
import Canon.Lemmas.TorusTheorem.NestedFamily
import Canon.Published2.NestedSets.TreeAction

/-!
# Nested families and their tree

The proofs on the torus theorem and the official library both build Dunwoody's tree of a nested
family of sets, in its barycentric subdivision.  In the proofs a vertex at the end of a member is
the set of all members that hold there, and the midpoint of an edge is the set of a member and its
complement.  Officially a vertex is a class of members with the same head, and an edge an unordered
pair.  The families of the proofs are the official ones in which finitely many members separate any
two points; the trees and the actions of the group on them are the same.

## Main definitions

* `Published2.Links.NestedFamily.endsEquiv`, `Published2.Links.NestedFamily.wallsEquiv`: the
  vertices and edges of the tree.
* `Published2.Links.NestedFamily.treeIso`: the subdivided tree.

## Main results

* `Published2.Links.NestedFamily.isNestedFamily_iff`: the families.
* `Published2.Links.NestedFamily.next_iff`: the ends of the edges.
* `Published2.Links.NestedFamily.treeIso_smul`: the actions.
-/

open Set
open TorusTheorem.NestedFamily (Ends Walls Next head self_mem_head)
open scoped Pointwise

namespace Published2.Links.NestedFamily

variable {X G : Type*} [Group G] [MulAction G X] {F : Set (Set X)}

/-- **Nested families.**  For every group `G`, every `G`-set and every family `F` of subsets of it:
`F` is a nested family in the sense of the proofs exactly when it is one officially and finitely
many members separate any two points. -/
theorem isNestedFamily_iff : TorusTheorem.IsNestedFamily G F ↔
    NestedSets.IsNestedFamily G F ∧ ∀ x y, {A ∈ F | x ∈ A ∧ y ∉ A}.Finite := by
  have key : ∀ A B : Set X, (A ⊆ B ∨ B ⊆ A ∨ Disjoint A B ∨ A ∪ B = univ) ↔
      NestedSets.IsNested A B := fun A B => by
    rw [NestedSets.IsNested, sdiff_eq_empty, sdiff_eq_empty, compl_empty_iff,
      disjoint_iff_inter_eq_empty]
    tauto
  exact ⟨fun h => ⟨NestedSets.isNestedFamily_of_separating h.nonempty h.compl_mem h.smul_mem
    (fun A hA B hB => (key A B).1 (h.nested A hA B hB)) h.finite_separating, h.finite_separating⟩,
    fun ⟨h, hF⟩ => ⟨h.smul_mem, h.compl_mem, h.nonempty,
      fun A hA B hB => (key A B).2 (h.isNested A hA B hB), hF⟩⟩

/-- The heads of two members in the sense of the proofs are equal exactly if the members have the
same head. -/
theorem head_eq_iff (hF : TorusTheorem.IsNestedFamily G F) (A B : F) :
    head F A = head F B ↔ NestedSets.HasSameHead F A B := by
  have hE := (isNestedFamily_iff.1 hF).1
  have key : ∀ A B : F, NestedSets.HasSameHead F A B → head F A ⊆ head F B := fun A B h j hj => by
    refine ⟨hj.1, ?_⟩
    have := hE.side_of_hasSameHead h hj.1 (hj.2.imp_right NestedSets.compl_ssubset_symm)
    exact this.imp_right NestedSets.compl_ssubset_symm
  refine ⟨fun h => ?_, fun h => (key A B h).antisymm (key B A (hE.hasSameHead_symm h))⟩
  have hA := h ▸ self_mem_head A.2
  have hu : ∀ {C D : Set X}, C ∈ F → D ⊆ C → ¬ Dᶜ ⊆ C := fun hC h₁ h₂ =>
    (hF.nonempty_compl hC).elim fun x hx =>
      (em (x ∈ _)).elim (fun y => hx (h₁ y)) fun y => hx (h₂ y)
  rcases hA.2 with hBA | hAB
  · have hB := h.symm ▸ self_mem_head B.2
    rcases hB.2 with hAB | hAB
    · exact Or.inl (Subtype.ext (hAB.antisymm hBA))
    · exact absurd hAB.subset (hu A.2 hBA)
  · refine Or.inr ⟨NestedSets.compl_ssubset_symm hAB, fun C hC h₁ h₂ => ?_⟩
    by_cases hCA : C ∈ head F A
    · rcases hCA.2 with hCA | hCA
      · exact Or.inr (h₂.antisymm hCA)
      · exact absurd hCA.subset (hu A.2 h₂)
    · have hCB : Cᶜ ∈ head F B := by
        by_contra hn
        exact hCA (h ▸ (hF.mem_head_iff B.2 hC).2 hn)
      rcases hCB.2 with hCB | hCB
      · exact Or.inl ((subset_compl_comm.1 hCB).antisymm h₁)
      · rw [compl_compl] at hCB
        exact absurd (h₁.trans hCB.subset) (hu B.2 subset_rfl)

/-- **Vertices.**  For every nested family: the ends of the proofs are the vertices of Dunwoody's
tree. The class of a member corresponds to the set of the members that hold at its head. -/
noncomputable def endsEquiv (hF : TorusTheorem.IsNestedFamily G F) :
    NestedSets.Vertex F ≃ Ends F :=
  .ofBijective (Quot.lift (fun A => ⟨head F A, A, A.2, rfl⟩) fun A B h =>
    Ends.ext ((head_eq_iff hF A B).2 h)) <| by
  constructor
  · rintro ⟨A⟩ ⟨B⟩ h
    exact Quot.sound ((head_eq_iff hF A B).1 (congrArg Ends.sides h))
  · rintro ⟨_, A, hA, rfl⟩
    exact ⟨Quot.mk _ ⟨A, hA⟩, rfl⟩

/-- **Edges.**  For every family of sets: the walls of the proofs are the edges of Dunwoody's tree
without orientation.  An unordered pair corresponds to the set of its two members. -/
noncomputable def wallsEquiv (F : Set (Set X)) : NestedSets.Edge F ≃ Walls F :=
  .ofBijective (fun e => ⟨{A | A ∈ e.1}, e.2.imp fun A hA => ⟨hA.1, by ext; simp [hA.2]⟩⟩) <| by
  constructor
  · intro e f h
    exact Subtype.ext (Sym2.ext fun A => Set.ext_iff.1 (congrArg Walls.sides h) A)
  · rintro ⟨_, A, hA, rfl⟩
    exact ⟨⟨s(A, Aᶜ), A, hA, rfl⟩, Walls.ext (by ext; simp)⟩

/-- **Ends of edges.**  For every nested family: an end is next to a wall in the sense of the proofs
exactly when the vertex is an end of the edge. -/
theorem next_iff (hF : TorusTheorem.IsNestedFamily G F) {v : NestedSets.Vertex F}
    {e : NestedSets.Edge F} :
    Next (.inl (endsEquiv hF v)) (.inr (wallsEquiv F e)) ↔ NestedSets.IsEnd F v e := by
  have hw : ∀ A : Set X, (wallsEquiv F e).sides = {A, Aᶜ} ↔ e.1 = s(A, Aᶜ) := fun A => by
    have : (wallsEquiv F e).sides = {B | B ∈ e.1} := rfl
    rw [this]
    refine ⟨fun h => Sym2.ext fun B => (Set.ext_iff.1 h B).trans (by simp), fun h => ?_⟩
    ext B
    simp [h]
  constructor
  · rintro ⟨A, hA, hv, he⟩
    exact ⟨⟨A, hA⟩, (endsEquiv hF).injective (Ends.ext hv.symm), (hw A).1 he⟩
  · rintro ⟨A, rfl, he⟩
    exact ⟨A, A.2, rfl, (hw A).2 he⟩

/-- **The tree.**  For every nested family: the tree of the proofs is the barycentric subdivision of
Dunwoody's tree, by `endsEquiv` on the vertices and `wallsEquiv` on the midpoints of the edges. -/
noncomputable def treeIso (hF : TorusTheorem.IsNestedFamily G F) :
    NestedSets.subdividedTree F ≃g hF.tree where
  toEquiv := (endsEquiv hF).sumCongr (wallsEquiv F)
  map_rel_iff' := by
    have h : ∀ v e, hF.tree.Adj (.inl (endsEquiv hF v)) (.inr (wallsEquiv F e)) ↔
        NestedSets.IsEnd F v e := fun v e => hF.adj_inl_inr.trans (next_iff hF)
    rintro (v | e) (w | f)
    · exact iff_of_false (hF.not_adj_inl _ _) id
    · exact h v f
    · exact (hF.tree.adj_comm _ _).trans (h w e)
    · exact iff_of_false (hF.not_adj_inr _ _) id

/-- **The action on the tree.**  For every nested family: the isomorphism of the trees carries the
official action of the group to the action of the proofs. -/
theorem treeIso_smul (hF : TorusTheorem.IsNestedFamily G F) (g : G)
    (x : NestedSets.Vertex F ⊕ NestedSets.Edge F) :
    letI := hF.mulAction
    letI := (isNestedFamily_iff.1 hF).1.subdividedMulAction
    treeIso hF (g • x) = g • treeIso hF x := by
  let _ := hF.mulAction
  let _ := (isNestedFamily_iff.1 hF).1.subdividedMulAction
  rcases x with v | e
  · obtain ⟨A, rfl⟩ := Quot.exists_rep v
    exact congrArg Sum.inl (Ends.ext (hF.smul_head g A).symm)
  · exact congrArg Sum.inr (Walls.ext (Set.ext fun B => Sym2.mem_map))

end Published2.Links.NestedFamily
