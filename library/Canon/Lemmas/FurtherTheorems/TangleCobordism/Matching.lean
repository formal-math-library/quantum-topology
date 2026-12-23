import Canon.KhovanovRozansky.CobordismMap
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.Arcs

/-!
# Matchings of marked link diagrams given by their marks

When some marks of two marked link diagrams are matched, a tensor factor of the first diagram is
matched with one of the second if the marks at its ends are matched with the marks at the ends of
the other, in their order.

## Main definitions

* `FurtherTheorems.TangleCobordism.matchEnds`: the matching of the tensor factors.
* `FurtherTheorems.TangleCobordism.ofMarks`: the matching of the marked diagrams.
-/

open KhovanovRozansky

namespace FurtherTheorems.TangleCobordism

section Relation

variable {α β : Type*}

open Classical in
/-- The element to which a relation relates `a`, if there is one. -/
noncomputable def related (R : α → β → Prop) (a : α) : Option β :=
  if h : ∃ b, R a b then some h.choose else none

theorem mem_related {R : α → β → Prop} (h : ∀ a b b', R a b → R a b' → b = b') {a : α} {b : β} :
    b ∈ related R a ↔ R a b := by
  unfold related
  split_ifs with hb
  · rw [Option.mem_some_iff]
    exact ⟨fun e => e ▸ hb.choose_spec, fun e => h _ _ _ hb.choose_spec e⟩
  · simpa using fun e => hb ⟨b, e⟩

/-- A relation that relates every element to at most one on either side is a partial bijection. -/
noncomputable def pequivOfRel (R : α → β → Prop) (h : ∀ a b b', R a b → R a b' → b = b')
    (h' : ∀ a a' b, R a b → R a' b → a = a') : α ≃. β where
  toFun := related R
  invFun := related fun b a => R a b
  inv _ _ := (mem_related fun b a a' => h' a a' b).trans (mem_related h).symm

theorem mem_pequivOfRel {R : α → β → Prop} {h h'} {a : α} {b : β} :
    b ∈ pequivOfRel R h h' a ↔ R a b :=
  mem_related h

end Relation

variable {X Y : Σ P : Diagram.PD, P.Orientation}

/-- A mark is the first one on the segment of one dart at most. -/
theorem markAt_injOn_out (m : LinkMarking X) : Set.InjOn m.markAt {d | X.2.out d = true} := by
  have key : ∀ d (hd : X.2.out d = true), ∃ r, m.markAt d =
      m.arcMark (linkOrientation X.1 X.2) ⟨Sum.inl d, hd⟩ r := by
    intro d hd
    have h : m.markAt d ∈ m.arcMarks (linkOrientation X.1 X.2) ⟨Sum.inl d, hd⟩ := by
      rw [LinkMarking.markAt, m.nearMark_start (linkOrientation X.1 X.2) ⟨Sum.inl d, hd⟩]
      exact List.head_mem _
    rcases (mem_arcMarks_iff _ _ _ _).1 h with ⟨p, -⟩ | h | ⟨p, -⟩
    · exact isEmptyElim p
    · exact h
    · exact isEmptyElim p
  intro d hd d' hd' h
  obtain ⟨r, hr⟩ := key d hd
  obtain ⟨r', hr'⟩ := key d' hd'
  rw [hr, hr'] at h
  have h1 := (Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1
  exact Sum.inl.inj (congrArg Subtype.val h1)

/-- The strand at the position `outIndex + 1` leaves the crossing. -/
theorem out_outIndex_add_one {a b : ℕ} {D : TangleB.PD a b} (o : D.Orientation) (c : D.Crossing) :
    o.out (Sum.inl (c, outIndex o c + 1)) = true := by
  have h2 : o.out (Sum.inl (c, 2)) = !o.out (Sum.inl (c, 0)) := o.out_opp (c, 0)
  have h3 : o.out (Sum.inl (c, 3)) = !o.out (Sum.inl (c, 1)) := o.out_opp (c, 1)
  unfold outIndex
  cases h0 : o.out (Sum.inl (c, 0)) <;> cases h1 : o.out (Sum.inl (c, 1)) <;>
    rw [h0] at h2 <;> rw [h1] at h3 <;> simp only [Bool.not_true, Bool.not_false] at h2 h3
  · exact h3
  · exact h2
  · exact h0
  · exact h1

/-- The marks at its ends determine a tensor factor, unless it is a circle without marks. -/
theorem ends_injOn (m : LinkMarking X) {r r' : m.Position} (h : m.ends r = m.ends r')
    (h0 : m.ends r ≠ []) : r = r' := by
  rcases r with c | j | k <;> rcases r' with c' | j' | k'
  · have h1 := List.head_eq_of_cons_eq h
    have h2 := markAt_injOn_out m (out_outIndex_add_one (linkOrientation X.1 X.2) c)
      (out_outIndex_add_one (linkOrientation X.1 X.2) c') h1
    exact congrArg Sum.inl (congrArg Prod.fst h2)
  · simpa [LinkMarking.ends] using congrArg List.length h
  · simpa [LinkMarking.ends] using congrArg List.length h
  · simpa [LinkMarking.ends] using congrArg List.length h
  · have h1 : (m.linkArcs.get j).1 = (m.linkArcs.get j').1 := List.head_eq_of_cons_eq h
    have h2 := nodup_map_fst_arcs m (linkOrientation X.1 X.2)
    have h3 := List.nodup_iff_injective_get.1 h2
    have h4 : Fin.cast (List.length_map (as := m.linkArcs) Prod.fst).symm j =
        Fin.cast (List.length_map (as := m.linkArcs) Prod.fst).symm j' := by
      apply h3
      simpa using h1
    have h5 : j = j' := by simpa using h4
    rw [h5]
  · simpa [LinkMarking.ends] using congrArg List.length h
  · simpa [LinkMarking.ends] using congrArg List.length h
  · simpa [LinkMarking.ends] using congrArg List.length h
  · exact absurd rfl h0

variable {m : LinkMarking X} {m' : LinkMarking Y}

/-- Lists that are related to one list by a partial bijection, member by member, are equal. -/
theorem eq_of_forall₂ {α β : Type*} (τ : α ≃. β) :
    ∀ {l : List α} {k k' : List β}, List.Forall₂ (fun x y => y ∈ τ x) l k →
      List.Forall₂ (fun x y => y ∈ τ x) l k' → k = k'
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h hs, .cons h' hs' =>
    congrArg₂ _ (Option.mem_unique h h') (eq_of_forall₂ τ hs hs')

/-- The tensor factors of two marked link diagrams are matched when the marks at their ends are. -/
noncomputable def matchEnds (τ : m.MarkVar ≃. m'.MarkVar) : m.Position ≃. m'.Position :=
  pequivOfRel (fun r r' => List.Forall₂ (fun x x' => x' ∈ τ x) (m.ends r) (m'.ends r') ∧
      m.ends r ≠ [])
    (fun r s s' h h' => ends_injOn m' (eq_of_forall₂ τ h.1 h'.1) fun e => h.2 <| by
      have := h.1
      rw [e] at this
      cases h2 : m.ends r with
      | nil => rfl
      | cons x l => rw [h2] at this; cases this)
    fun r r' s h h' => ends_injOn m (eq_of_forall₂ τ.symm
      (h.1.flip.imp fun _ _ => τ.mem_iff_mem.2) (h'.1.flip.imp fun _ _ => τ.mem_iff_mem.2)) h.2

/-- Two tensor factors are matched exactly when the marks at their ends are, in their order. -/
theorem mem_matchEnds {τ : m.MarkVar ≃. m'.MarkVar} {r : m.Position} {s : m'.Position} :
    s ∈ matchEnds τ r ↔
      List.Forall₂ (fun x x' => x' ∈ τ x) (m.ends r) (m'.ends s) ∧ m.ends r ≠ [] :=
  mem_pequivOfRel

/-- The matching of two marked link diagrams given by a matching of some of their marks. -/
noncomputable def ofMarks (τ : m.MarkVar ≃. m'.MarkVar) : DiscMatching X Y :=
  ⟨m, m', matchEnds τ, τ⟩

end FurtherTheorems.TangleCobordism
