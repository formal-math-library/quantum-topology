import Canon.Published2.NestedSets.DualTree
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Dunwoody's tree is a tree

For a nested family `E` of subsets of a set, to have the same head is an equivalence relation on
the members of `E`, and the graph `Published2.NestedSets.tree E` and its barycentric subdivision
are trees as soon as `E` has a member.

`Published2.NestedSets.head E A` is the vertex given by a member `A`.

## Main results

* `Published2.NestedSets.IsNestedFamily.equivalence_hasSameHead`: the relation is an equivalence.
* `Published2.NestedSets.IsNestedFamily.isTree_tree`: Dunwoody's theorem.
* `Published2.NestedSets.IsNestedFamily.isTree_subdividedTree`: the same for the subdivision.
-/

open Set

namespace Published2.NestedSets

variable {X G : Type*} [Group G] [MulAction G X] {E : Set (Set X)}

/-- The **head** of a member `A` of a nested family `E`: the vertex of Dunwoody's tree at which the
oriented edge `A` ends. -/
def head (E : Set (Set X)) (A : E) : Vertex E :=
  Quot.mk _ A

/-- Two vertices are adjacent if they are different, and the heads of a member and of its
complement. -/
theorem adj_tree_iff {v w : Vertex E} : (tree E).Adj v w ↔
    v ≠ w ∧ ∃ A B : E, (B : Set X) = (A : Set X)ᶜ ∧ head E A = v ∧ head E B = w :=
  Iff.rfl

/-- A vertex is an end of an edge if it is the head of a member that belongs to the edge. -/
theorem isEnd_iff_exists {v : Vertex E} {e : Edge E} :
    IsEnd E v e ↔ ∃ A : E, head E A = v ∧ e.1 = s((A : Set X), (A : Set X)ᶜ) :=
  Iff.rfl

/-- If the complement of `B` is a proper subset of `A`, that of `A` is a proper subset of `B`. -/
theorem compl_ssubset_symm {A B : Set X} (h : Bᶜ ⊂ A) : Aᶜ ⊂ B :=
  ⟨compl_subset_comm.1 h.1, fun k => h.2 (subset_compl_comm.1 k)⟩

namespace IsNestedFamily

/-- Of two members of a nested family, one of the first and its complement is contained in one of
the second and its complement. -/
theorem subset_cases (hE : IsNestedFamily G E) {A B : Set X} (hA : A ∈ E) (hB : B ∈ E) :
    A ⊆ Bᶜ ∨ A ⊆ B ∨ B ⊆ A ∨ Aᶜ ⊆ B := by
  rcases hE.isNested A hA B hB with h | h | h | h
  · exact Or.inl (disjoint_iff_inter_eq_empty.2 h).subset_compl_right
  · exact Or.inr (Or.inl (sdiff_eq_empty.1 h))
  · exact Or.inr (Or.inr (Or.inl (sdiff_eq_empty.1 h)))
  · refine Or.inr (Or.inr (Or.inr fun x hx => ?_))
    have : x ∈ A ∪ B := by
      by_contra k
      have : x ∈ (A ∪ B)ᶜ := k
      rw [h] at this
      exact this
    exact this.resolve_left hx

/-- No member of a nested family contains its complement. -/
theorem not_compl_subset (hE : IsNestedFamily G E) {A : Set X} (hA : A ∈ E) : ¬Aᶜ ⊆ A := fun h =>
  (hE.nonempty _ (hE.compl_mem A hA)).elim fun _ hx => hx (h hx)

/-- No member of a nested family is contained in its complement. -/
theorem not_subset_compl (hE : IsNestedFamily G E) {A : Set X} (hA : A ∈ E) : ¬A ⊆ Aᶜ := fun h =>
  (hE.nonempty _ hA).elim fun _ hx => h hx hx

/-- To have the same head is a symmetric relation. -/
theorem hasSameHead_symm (hE : IsNestedFamily G E) {A B : E} (h : HasSameHead E A B) :
    HasSameHead E B A := by
  refine h.imp Eq.symm fun ⟨h, h'⟩ => ⟨compl_ssubset_symm h, fun C hC h₁ h₂ => ?_⟩
  refine (h' Cᶜ (hE.compl_mem C hC) (compl_subset_compl.2 h₂) (compl_subset_comm.1 h₁)).symm.imp
    (fun k => ?_) fun k => compl_injective k
  rw [← k, compl_compl]

/-- To have the same head is a transitive relation. -/
theorem hasSameHead_trans (hE : IsNestedFamily G E) {A B C : E} (h : HasSameHead E A B)
    (k : HasSameHead E B C) : HasSameHead E A C := by
  rcases h with rfl | ⟨h, h'⟩
  · exact k
  rcases k with rfl | ⟨k, k'⟩
  · exact Or.inr ⟨h, h'⟩
  obtain ⟨A, hA⟩ := A
  obtain ⟨B, hB⟩ := B
  obtain ⟨C, hC⟩ := C
  dsimp only at h h' k k'
  have hAB : Aᶜ ⊂ B := compl_ssubset_symm h
  have hB' := hE.not_compl_subset hB
  have hu : ∀ D ∈ E, B ⊆ D → ¬Bᶜ ⊆ D := fun D hD h₁ h₂ =>
    (hE.nonempty _ (hE.compl_mem D hD)).elim fun x hx =>
      (em (x ∈ B)).elim (fun y => hx (h₁ y)) fun y => hx (h₂ y)
  have hn : ∀ D ∈ E, D ⊆ B → ¬D ⊆ Bᶜ := fun D hD h₁ h₂ =>
    (hE.nonempty _ hD).elim fun x hx => h₂ hx (h₁ hx)
  -- the case that one of `A` and `C` contains the other
  have key : A ⊆ C ∨ C ⊆ A → A = C := by
    rintro (l | l)
    · exact (k' Aᶜ (hE.compl_mem A hA) (compl_subset_compl.2 l) hAB.1).elim
        (fun e => compl_injective e) fun e => absurd e hAB.ne
    · have := (hE.hasSameHead_symm (A := ⟨A, hA⟩) (B := ⟨B, hB⟩) (Or.inr ⟨h, h'⟩))
      rcases this with e | ⟨-, m⟩
      · have e : B = A := congrArg Subtype.val e
        subst e
        exact absurd h.1 hB'
      · exact (m Cᶜ (hE.compl_mem C hC) (compl_subset_compl.2 l) k.1).elim
          (fun e => (compl_injective e).symm) fun e => absurd e k.ne
  rcases hE.subset_cases hA hC with l | l | l | l
  · exact absurd ((h.1.trans l).trans k.1) hB'
  · exact Or.inl (Subtype.ext (key (Or.inl l)))
  · exact Or.inl (Subtype.ext (key (Or.inr l)))
  · have l' : Cᶜ ⊆ A := compl_subset_comm.1 l
    refine Or.inr ⟨⟨l', fun m => hB' ((h.1.trans m).trans k.1)⟩, fun D hD h₁ h₂ => ?_⟩
    dsimp only at h₁ h₂ ⊢
    rcases hE.subset_cases hD hB with m | m | m | m
    · exact absurd (h₁.trans m) (hn _ (hE.compl_mem C hC) k.1)
    · rcases k' D hD h₁ m with e | e
      · exact Or.inl e
      · exact absurd h.1 (hu A hA (e ▸ h₂))
    · exact absurd h.1 (hu A hA (m.trans h₂))
    · rcases h' D hD (compl_subset_comm.1 m) h₂ with e | e
      · exact absurd (e ▸ h₁) (hn _ (hE.compl_mem C hC) k.1)
      · exact Or.inr e

/-- To have the same head is an equivalence relation on the members of a nested family. -/
theorem equivalence_hasSameHead (hE : IsNestedFamily G E) : Equivalence (HasSameHead E) :=
  ⟨fun _ => Or.inl rfl, hE.hasSameHead_symm, hE.hasSameHead_trans⟩

/-- The heads of two members are equal exactly if the members have the same head. -/
theorem head_eq_iff (hE : IsNestedFamily G E) {A B : E} :
    head E A = head E B ↔ HasSameHead E A B :=
  hE.equivalence_hasSameHead.quot_mk_eq_iff A B

/-- The side of a member `C` on which the head of `A` lies depends on the head only. -/
theorem side_of_hasSameHead (hE : IsNestedFamily G E) {A B : E} (h : HasSameHead E A B) {C : Set X}
    (hC : C ∈ E) (k : (A : Set X) ⊆ C ∨ (A : Set X)ᶜ ⊂ C) :
    (B : Set X) ⊆ C ∨ (B : Set X)ᶜ ⊂ C := by
  have h₂ := hE.hasSameHead_symm h
  rcases h with rfl | ⟨h, -⟩
  · exact k
  rcases k with k | k
  · exact Or.inr (h.trans_subset k)
  have hA := hE.not_compl_subset A.2
  rcases hE.subset_cases B.2 hC with l | l | l | l
  · exact absurd (k.1.trans ((subset_compl_comm.1 l).trans h.1)) hA
  · exact Or.inl l
  · rcases h₂ with rfl | ⟨-, h₂⟩
    · exact absurd h.1 hA
    · exact (h₂ C hC k.1 l).elim (fun e => absurd e.symm k.ne) fun e => Or.inl e.symm.subset
  · exact (l.ssubset_or_eq).elim Or.inr fun e => absurd (k.1.trans (e.symm.subset.trans h.1)) hA

end IsNestedFamily

/-- The ends of the edge made of a member and of its complement are the heads of these two. -/
theorem isEnd_iff {A B : E} (h : (B : Set X) = (A : Set X)ᶜ) {v : Vertex E}
    {e : Edge E} (he : e.1 = s((A : Set X), (A : Set X)ᶜ)) :
    IsEnd E v e ↔ v = head E A ∨ v = head E B := by
  constructor
  · intro k
    obtain ⟨C, rfl, hC⟩ := isEnd_iff_exists.1 k
    rw [he, Sym2.eq_iff] at hC
    rcases hC with hC | hC
    · exact Or.inl (congrArg _ (Subtype.ext hC.1.symm))
    · exact Or.inr (congrArg _ (Subtype.ext (hC.2.symm.trans h.symm)))
  · rintro (rfl | rfl)
    · exact ⟨A, rfl, he⟩
    · exact ⟨B, rfl, by rw [he, h, compl_compl, Sym2.eq_swap]⟩

/-- The vertex `v` lies on the side `C` of the edge `C`. -/
def OnSide (E : Set (Set X)) (C : Set X) (v : Vertex E) : Prop :=
  ∃ A : E, head E A = v ∧ ((A : Set X) ⊆ C ∨ (A : Set X)ᶜ ⊂ C)

namespace IsNestedFamily

/-- The head of `A` lies on the side `C` if `A` is contained in `C`, or the complement of `A` is a
proper subset of `C`. -/
theorem onSide_head_iff (hE : IsNestedFamily G E) {A : E} {C : Set X} (hC : C ∈ E) :
    OnSide E C (head E A) ↔ (A : Set X) ⊆ C ∨ (A : Set X)ᶜ ⊂ C :=
  ⟨fun ⟨_, hB, h⟩ => hE.side_of_hasSameHead (hE.head_eq_iff.1 hB) hC h, fun h => ⟨A, rfl, h⟩⟩

/-- The head of a member lies on its side. -/
theorem onSide_head_self (hE : IsNestedFamily G E) (C : E) : OnSide E C (head E C) :=
  (hE.onSide_head_iff C.2).2 (Or.inl Subset.rfl)

/-- The head of the complement of a member does not lie on the side of the member. -/
theorem not_onSide_head_compl (hE : IsNestedFamily G E) {C D : E} (h : (D : Set X) = (C : Set X)ᶜ) :
    ¬OnSide E C (head E D) := by
  rw [hE.onSide_head_iff C.2, h, compl_compl]
  exact fun k => k.elim (hE.not_compl_subset C.2) fun k => k.ne rfl

/-- The two ends of an edge lie on the same side of every other edge. -/
theorem onSide_head_iff_onSide_head (hE : IsNestedFamily G E) {A B : E}
    (h : (B : Set X) = (A : Set X)ᶜ) {C : Set X} (hC : C ∈ E) (h₁ : (A : Set X) ≠ C)
    (h₂ : (B : Set X) ≠ C) : OnSide E C (head E A) ↔ OnSide E C (head E B) := by
  rw [hE.onSide_head_iff hC, hE.onSide_head_iff hC, h, compl_compl]
  rw [h] at h₂
  exact ⟨fun k => k.symm.imp (fun k => k.subset) fun k => k.ssubset_of_ne h₁,
    fun k => k.symm.imp (fun k => k.subset) fun k => k.ssubset_of_ne h₂⟩

/-- The heads of a member and of its complement are adjacent. -/
theorem adj_head (hE : IsNestedFamily G E) {A B : E} (h : (B : Set X) = (A : Set X)ᶜ) :
    (tree E).Adj (head E A) (head E B) :=
  ⟨fun e => hE.not_onSide_head_compl h (e ▸ hE.onSide_head_self A), A, B, h, rfl, rfl⟩

/-- Two members one of which contains the other are joined by a path. -/
theorem reachable_of_subset (hE : IsNestedFamily G E) {A B : E} (h : (A : Set X) ⊆ B) :
    (tree E).Reachable (head E A) (head E B) := by
  induction n : {C ∈ E | (A : Set X) ⊆ C ∧ C ⊆ B}.ncard using Nat.strong_induction_on generalizing A
    with
  | _ n ih =>
    subst n
    by_cases e : (A : Set X) = B
    · rw [Subtype.ext e]
    have hf : {C ∈ E | (A : Set X) ⊂ C ∧ C ⊆ B}.Finite :=
      (hE.finite_between A A.2 B B.2).subset fun C hC => ⟨hC.1, hC.2.1.subset, hC.2.2⟩
    obtain ⟨C, hC⟩ := hf.exists_minimal ⟨B, B.2, h.ssubset_of_ne e, Subset.rfl⟩
    have h₁ : HasSameHead E ⟨C, hC.prop.1⟩ ⟨(A : Set X)ᶜ, hE.compl_mem A A.2⟩ := by
      refine Or.inr ⟨by simpa using hC.prop.2.1, fun D hD k₁ k₂ => ?_⟩
      rw [compl_compl] at k₁ ⊢
      by_contra k
      rw [not_or] at k
      exact k.2 (k₂.antisymm (hC.le_of_le ⟨hD, k₁.ssubset_of_ne (Ne.symm k.1),
        k₂.trans hC.prop.2.2⟩ k₂))
    have h₂ : (tree E).Reachable (head E A) (head E ⟨C, hC.prop.1⟩) := by
      rw [hE.head_eq_iff.2 h₁]
      exact (hE.adj_head rfl).reachable
    refine h₂.trans (ih _ (ncard_lt_ncard ?_ (hE.finite_between A A.2 B B.2)) hC.prop.2.2 rfl)
    refine ⟨fun D hD => ⟨hD.1, hC.prop.2.1.subset.trans hD.2.1, hD.2.2⟩, fun k => ?_⟩
    exact hC.prop.2.1.not_subset (k ⟨A.2, Subset.rfl, h⟩).2.1

/-- The tree of a nested family is connected. -/
theorem reachable (hE : IsNestedFamily G E) (v w : Vertex E) : (tree E).Reachable v w := by
  obtain ⟨A⟩ := v
  obtain ⟨B⟩ := w
  change (tree E).Reachable (head E A) (head E B)
  rcases hE.subset_cases A.2 B.2 with h | h | h | h
  · exact (hE.reachable_of_subset (B := ⟨(B : Set X)ᶜ, hE.compl_mem B B.2⟩) h).trans
      (hE.adj_head rfl).reachable.symm
  · exact hE.reachable_of_subset h
  · exact (hE.reachable_of_subset h).symm
  · exact (hE.adj_head rfl).reachable.trans
      (hE.reachable_of_subset (A := ⟨(A : Set X)ᶜ, hE.compl_mem A A.2⟩) h)

/-- The tree of a nested family has no cycles. -/
theorem isAcyclic_tree (hE : IsNestedFamily G E) : (tree E).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro v w h
  obtain ⟨-, C, D, hCD, rfl, rfl⟩ := adj_tree_iff.1 h
  clear h
  rw [SimpleGraph.isBridge_iff, SimpleGraph.reachable_iff_reflTransGen]
  intro h
  have key : ∀ v, Relation.ReflTransGen
      ((tree E).deleteEdges {s(head E C, head E D)}).Adj (head E C) v → OnSide E C v := by
    intro v hv
    induction hv with
    | refl => exact hE.onSide_head_self C
    | tail _ k ih =>
      obtain ⟨l, k⟩ := SimpleGraph.deleteEdges_adj.1 k
      obtain ⟨-, A, B, hAB, rfl, rfl⟩ := adj_tree_iff.1 l
      refine (hE.onSide_head_iff_onSide_head hAB C.2 (fun e => k ?_) fun e => k ?_).1 ih
      · obtain rfl : A = C := Subtype.ext e
        obtain rfl : B = D := Subtype.ext (hAB.trans hCD.symm)
        rfl
      · obtain rfl : B = C := Subtype.ext e
        obtain rfl : A = D := Subtype.ext (by rw [hCD, hAB, compl_compl])
        exact Sym2.eq_swap
  exact hE.not_onSide_head_compl hCD (key _ h)

/-- **Dunwoody's theorem**: the graph of a non-empty nested family is a tree. -/
theorem isTree_tree (hE : IsNestedFamily G E) (h : E.Nonempty) : (tree E).IsTree :=
  haveI : Nonempty (Vertex E) := ⟨head E ⟨h.some, h.some_mem⟩⟩
  ⟨⟨hE.reachable⟩, hE.isAcyclic_tree⟩

/-! ### The subdivision -/

/-- Adjacent vertices of the tree are joined in the subdivision. -/
theorem reachable_subdividedTree_inl (hE : IsNestedFamily G E) (v w : Vertex E) :
    (subdividedTree E).Reachable (Sum.inl v) (Sum.inl w) := by
  have h := hE.reachable v w
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ k ih =>
    obtain ⟨-, A, B, hAB, rfl, rfl⟩ := adj_tree_iff.1 k
    let e : Edge E := ⟨s((A : Set X), (A : Set X)ᶜ), A, A.2, rfl⟩
    have h₁ : (subdividedTree E).Adj (Sum.inl (head E A)) (Sum.inr e) :=
      (isEnd_iff hAB rfl).2 (Or.inl rfl)
    have h₂ : (subdividedTree E).Adj (Sum.inr e) (Sum.inl (head E B)) :=
      (isEnd_iff hAB rfl).2 (Or.inr rfl)
    exact ih.trans (h₁.reachable.trans h₂.reachable)

/-- The subdivision is connected. -/
theorem reachable_subdividedTree (hE : IsNestedFamily G E) (x y : Vertex E ⊕ Edge E) :
    (subdividedTree E).Reachable x y := by
  have key : ∀ x : Vertex E ⊕ Edge E, ∃ v, (subdividedTree E).Reachable x (Sum.inl v) := by
    rintro (v | ⟨e, A, hA, he⟩)
    · exact ⟨v, SimpleGraph.Reachable.refl _⟩
    · have h : (subdividedTree E).Adj (Sum.inr ⟨e, A, hA, he⟩) (Sum.inl (head E ⟨A, hA⟩)) :=
        ⟨⟨A, hA⟩, rfl, he⟩
      exact ⟨_, h.reachable⟩
  obtain ⟨v, hv⟩ := key x
  obtain ⟨w, hw⟩ := key y
  exact hv.trans ((hE.reachable_subdividedTree_inl v w).trans hw.symm)

/-- An end of an edge of the subdivision is separated from the midpoint of the edge when the half
of the edge between them is removed. -/
theorem isBridge_subdividedTree (hE : IsNestedFamily G E) {v : Vertex E} {e : Edge E}
    (h : IsEnd E v e) : (subdividedTree E).IsBridge s(Sum.inl v, Sum.inr e) := by
  obtain ⟨C, rfl, he⟩ := isEnd_iff_exists.1 h
  clear h
  rw [SimpleGraph.isBridge_iff, SimpleGraph.reachable_iff_reflTransGen]
  intro h
  have key : ∀ x, Relation.ReflTransGen
      ((subdividedTree E).deleteEdges {s(Sum.inl (head E C), Sum.inr e)}).Adj
      (Sum.inl (head E C)) x →
      Sum.elim (OnSide E C) (fun f => f ≠ e ∧ ∀ v, IsEnd E v f → OnSide E C v) x := by
    intro x hx
    induction hx with
    | refl => exact hE.onSide_head_self C
    | @tail x y _ k ih =>
      obtain ⟨k, k'⟩ := SimpleGraph.deleteEdges_adj.1 k
      rcases x with v | f <;> rcases y with w | f'
      · exact absurd k id
      · obtain ⟨A, rfl, hf⟩ := isEnd_iff_exists.1 k
        have hAB : ((⟨(A : Set X)ᶜ, hE.compl_mem A A.2⟩ : E) : Set X) = (A : Set X)ᶜ := rfl
        have ih : OnSide E C (head E A) := ih
        have hAC : (A : Set X) ≠ C := fun e' => k' (by
          obtain rfl : A = C := Subtype.ext e'
          obtain rfl : f' = e := Subtype.ext (hf.trans he.symm)
          rfl)
        have hBC : (A : Set X)ᶜ ≠ C := fun e' =>
          hE.not_onSide_head_compl (C := C) (D := A) (by rw [← e', compl_compl]) ih
        refine ⟨fun e' => ?_, fun v hv => ?_⟩
        · have := hf.symm.trans ((congrArg Subtype.val e').trans he)
          rw [Sym2.eq_iff] at this
          exact this.elim (fun t => hAC t.1) fun t => hBC t.2
        · rcases (isEnd_iff hAB hf).1 hv with rfl | rfl
          · exact ih
          · exact (hE.onSide_head_iff_onSide_head hAB C.2 hAC hBC).1 ih
      · exact ih.2 w k
      · exact absurd k id
  exact (key _ h).1 rfl

/-- The subdivision has no cycles. -/
theorem isAcyclic_subdividedTree (hE : IsNestedFamily G E) : (subdividedTree E).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  rintro (v | e) (w | f) h
  · exact absurd h id
  · exact hE.isBridge_subdividedTree h
  · rw [Sym2.eq_swap]
    exact hE.isBridge_subdividedTree h
  · exact absurd h id

/-- The barycentric subdivision of the tree of a non-empty nested family is a tree. -/
theorem isTree_subdividedTree (hE : IsNestedFamily G E) (h : E.Nonempty) :
    (subdividedTree E).IsTree :=
  haveI : Nonempty (Vertex E ⊕ Edge E) := ⟨Sum.inl (head E ⟨h.some, h.some_mem⟩)⟩
  ⟨⟨hE.reachable_subdividedTree⟩, hE.isAcyclic_subdividedTree⟩

end IsNestedFamily

end Published2.NestedSets
