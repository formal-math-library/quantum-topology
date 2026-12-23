import Canon.Lemmas.Jacobi.Fuse
import Mathlib.Logic.Equiv.Option

/-!
# Taking a trivalent vertex off the skeleton

The inverse of merging two legs. When the edge at a leg `p` ends in slot `0` of a trivalent
vertex `v`, the vertex can be removed: the half-edges in its slots `1` and `2` become the
half-edges of two legs that take the place of `p`. Merging these two legs gives the diagram back
(`Jacobi.TangleDiagram.unfuse_fuse_iso`), so that by the STU relation the class of a diagram whose
legs all lie on the skeleton is a combination of classes of diagrams with one trivalent vertex
less. By induction the diagrams without trivalent vertices span the space
(`Jacobi.TangleSpace.of_mem_span_isEmpty`).
-/

namespace Jacobi

namespace Diagram

variable {V L : Type*} [DecidableEq L]

/-- The half-edges of the graph without the vertex `v`, in which the leg `p` has been replaced by
the two legs `some p` and `none`, as half-edges of the old graph: the new leg `none` is slot `1`
of `v` and the new leg `some p` is slot `2` of `v`. -/
def unfuseEmb (v : V) (p : L) : HalfEdge {u : V // u ≠ v} (Option L) → HalfEdge V L
  | Sum.inl (u, i) => Sum.inl (u.1, i)
  | Sum.inr (some l) => if l = p then Sum.inl (v, 2) else Sum.inr l
  | Sum.inr none => Sum.inl (v, 1)

/-- The half-edges of the old graph as half-edges of the graph without the vertex `v`. Slot `0`
of `v` and the leg `p`, which are not among them, are sent to the new leg `some p`. -/
def unfuseInv [DecidableEq V] (v : V) (p : L) :
    HalfEdge V L → HalfEdge {u : V // u ≠ v} (Option L)
  | Sum.inl (u, i) =>
    if h : u = v then (if i = 1 then Sum.inr none else Sum.inr (some p))
    else Sum.inl (⟨u, h⟩, i)
  | Sum.inr l => Sum.inr (some l)

theorem unfuseInv_unfuseEmb [DecidableEq V] (v : V) (p : L)
    (x : HalfEdge {u : V // u ≠ v} (Option L)) :
    unfuseInv v p (unfuseEmb v p x) = x := by
  rcases x with ⟨u, i⟩ | _ | l
  · simp [unfuseEmb, unfuseInv, u.2]
  · simp [unfuseEmb, unfuseInv]
  · by_cases h : l = p
    · subst h
      simp [unfuseEmb, unfuseInv]
    · simp [unfuseEmb, unfuseInv, h]

theorem unfuseEmb_ne_slot_zero (v : V) (p : L) (x : HalfEdge {u : V // u ≠ v} (Option L)) :
    unfuseEmb v p x ≠ Sum.inl (v, 0) := by
  rcases x with ⟨u, i⟩ | _ | l
  · simp [unfuseEmb, u.2]
  · simp [unfuseEmb]
  · by_cases h : l = p <;> simp [unfuseEmb, h]

theorem unfuseEmb_ne_leg (v : V) (p : L) (x : HalfEdge {u : V // u ≠ v} (Option L)) :
    unfuseEmb v p x ≠ Sum.inr p := by
  rcases x with ⟨u, i⟩ | _ | l
  · simp [unfuseEmb]
  · simp [unfuseEmb]
  · by_cases h : l = p <;> simp [unfuseEmb, h]

theorem unfuseEmb_unfuseInv [DecidableEq V] (v : V) (p : L) {y : HalfEdge V L}
    (h0 : y ≠ Sum.inl (v, 0)) (hp : y ≠ Sum.inr p) : unfuseEmb v p (unfuseInv v p y) = y := by
  rcases y with ⟨u, i⟩ | l
  · by_cases h : u = v
    · subst h
      have hi : i ≠ 0 := fun hi => h0 (by rw [hi])
      by_cases h1 : i = 1
      · subst h1
        simp [unfuseEmb, unfuseInv]
      · have h2 : i = 2 := by omega
        subst h2
        simp [unfuseEmb, unfuseInv]
    · simp [unfuseEmb, unfuseInv, h]
  · have h : l ≠ p := fun h => hp (by rw [h])
    simp [unfuseEmb, unfuseInv, h]

variable (G : Diagram V L) {p : L} {v : V}

omit [DecidableEq L] in
/-- The partner of a half-edge other than the leg `p` and slot `0` of `v`, which are joined, is
again neither of the two. -/
theorem pair_ne_of_ne (hpv : G.pair (Sum.inr p) = Sum.inl (v, 0)) {y : HalfEdge V L}
    (h0 : y ≠ Sum.inl (v, 0)) (hp : y ≠ Sum.inr p) :
    G.pair y ≠ Sum.inl (v, 0) ∧ G.pair y ≠ Sum.inr p := by
  refine ⟨fun h => hp ?_, fun h => h0 ?_⟩
  · rw [← hpv] at h
    exact G.pair_injective h
  · rw [← G.pair_pair y, h, hpv]

variable [DecidableEq V]

/-- The graph without the trivalent vertex `v`, for a leg `p` whose edge ends in slot `0` of `v`:
the leg `p` is replaced by two legs, `none` at the end of the edge of slot `1` of `v` and `some p`
at the end of the edge of slot `2`. -/
def unfuse (hpv : G.pair (Sum.inr p) = Sum.inl (v, 0)) : Diagram {u : V // u ≠ v} (Option L) where
  pair := Function.Involutive.toPerm (fun x => unfuseInv v p (G.pair (unfuseEmb v p x))) (by
    intro x
    obtain ⟨h1, h2⟩ :=
      G.pair_ne_of_ne hpv (unfuseEmb_ne_slot_zero v p x) (unfuseEmb_ne_leg v p x)
    change unfuseInv v p (G.pair (unfuseEmb v p (unfuseInv v p (G.pair (unfuseEmb v p x))))) = x
    rw [unfuseEmb_unfuseInv v p h1 h2, G.pair_pair, unfuseInv_unfuseEmb])
  pair_pair := fun x => by
    obtain ⟨h1, h2⟩ :=
      G.pair_ne_of_ne hpv (unfuseEmb_ne_slot_zero v p x) (unfuseEmb_ne_leg v p x)
    change unfuseInv v p (G.pair (unfuseEmb v p (unfuseInv v p (G.pair (unfuseEmb v p x))))) = x
    rw [unfuseEmb_unfuseInv v p h1 h2, G.pair_pair, unfuseInv_unfuseEmb]
  pair_ne := fun x hx => by
    obtain ⟨h1, h2⟩ :=
      G.pair_ne_of_ne hpv (unfuseEmb_ne_slot_zero v p x) (unfuseEmb_ne_leg v p x)
    have h := congrArg (unfuseEmb v p) hx
    change unfuseEmb v p (unfuseInv v p (G.pair (unfuseEmb v p x))) = _ at h
    rw [unfuseEmb_unfuseInv v p h1 h2] at h
    exact G.pair_ne _ h
  finite_vertices :=
    haveI := G.finite_vertices
    inferInstance
  finite_legs :=
    haveI := G.finite_legs
    inferInstance

theorem unfuse_pair (hpv : G.pair (Sum.inr p) = Sum.inl (v, 0))
    (x : HalfEdge {u : V // u ≠ v} (Option L)) :
    (G.unfuse hpv).pair x = unfuseInv v p (G.pair (unfuseEmb v p x)) := rfl

/-- The half-edges of the graph without the vertex `v` are paired as in the old graph. -/
theorem unfuseEmb_unfuse_pair (hpv : G.pair (Sum.inr p) = Sum.inl (v, 0))
    (x : HalfEdge {u : V // u ≠ v} (Option L)) :
    unfuseEmb v p ((G.unfuse hpv).pair x) = G.pair (unfuseEmb v p x) := by
  obtain ⟨h1, h2⟩ := G.pair_ne_of_ne hpv (unfuseEmb_ne_slot_zero v p x) (unfuseEmb_ne_leg v p x)
  rw [unfuse_pair, unfuseEmb_unfuseInv v p h1 h2]

/-- In the graph without the vertex `v` every trivalent vertex is still joined to a leg. -/
theorem unfuse_linked_leg (hpv : G.pair (Sum.inr p) = Sum.inl (v, 0))
    (hleg : ∀ u : V, ∃ l : L, G.Linked (Sum.inl u) (Sum.inr l)) (u : {u : V // u ≠ v}) :
    ∃ l : Option L, (G.unfuse hpv).Linked (Sum.inl u) (Sum.inr l) := by
  obtain ⟨l, hl⟩ := hleg u.1
  have key : ∀ b : V ⊕ L, G.Linked (Sum.inl u.1) b →
      (∃ l' : Option L, (G.unfuse hpv).Linked (Sum.inl u) (Sum.inr l')) ∨
      ∃ (w : V) (hw : w ≠ v), b = Sum.inl w ∧
        (G.unfuse hpv).Linked (Sum.inl u) (Sum.inl ⟨w, hw⟩) := by
    intro b hb
    induction hb with
    | refl => exact Or.inr ⟨u.1, u.2, rfl, Linked.refl _ _⟩
    | tail _ hbc ih =>
      rcases ih with h | ⟨w, hw, rfl, hlink⟩
      · exact Or.inl h
      · obtain ⟨x, hx, hx'⟩ := hbc
        rcases x with ⟨w', i⟩ | m
        · simp only [vertexOf, Sum.inl.injEq] at hx
          subst hx
          have hstep := (G.unfuse hpv).linked_pair (Sum.inl (⟨w', hw⟩, i))
          rw [unfuse_pair] at hstep
          change (G.unfuse hpv).Linked (Sum.inl ⟨w', hw⟩)
            (vertexOf (unfuseInv v p (G.pair (Sum.inl (w', i))))) at hstep
          rcases hy : G.pair (Sum.inl (w', i)) with ⟨w'', j⟩ | m
          · rw [hy] at hstep hx'
            by_cases h : w'' = v
            · refine Or.inl ?_
              by_cases hj : j = 1
              · refine ⟨none, hlink.trans ?_⟩
                simpa [unfuseInv, h, hj, vertexOf] using hstep
              · refine ⟨some p, hlink.trans ?_⟩
                simpa [unfuseInv, h, hj, vertexOf] using hstep
            · refine Or.inr ⟨w'', h, ?_, hlink.trans ?_⟩
              · simpa [vertexOf] using hx'.symm
              · simpa [unfuseInv, h, vertexOf] using hstep
          · rw [hy] at hstep
            refine Or.inl ⟨some m, hlink.trans ?_⟩
            simpa [unfuseInv, vertexOf] using hstep
        · simp [vertexOf] at hx
  rcases key _ hl with h | ⟨w, hw, h, _⟩
  · exact h
  · simp at h

end Diagram

namespace TangleDiagram

open Diagram

variable {S : Type} {κ : S → SiteKind} (D : TangleDiagram S)

/-- The legs that take the place of the leg `l` when the vertex at the end of the edge of `p` is
removed: the two new legs for `p` itself, `l` for every other leg. -/
def unfuseLegs (p l : D.L) : List (Option D.L) :=
  if l = p then [some p, none] else [some l]

theorem mem_unfuseLegs {p l : D.L} {z : Option D.L} :
    z ∈ D.unfuseLegs p l ↔ z = some l ∨ (l = p ∧ z = none) := by
  unfold unfuseLegs
  by_cases h : l = p
  · subst h
    simp
  · simp [h]

theorem unfuseLegs_disjoint {p a b : D.L} (hab : a ≠ b) :
    (D.unfuseLegs p a).Disjoint (D.unfuseLegs p b) := by
  intro z ha hb
  rw [mem_unfuseLegs D] at ha hb
  rcases ha with rfl | ⟨rfl, rfl⟩ <;> rcases hb with h | ⟨rfl, h⟩
  · exact hab (Option.some_injective _ h)
  · simp at h
  · simp at h
  · exact hab rfl

/-- The diagram without the trivalent vertex `v`, for a leg `p` whose edge ends in slot `0` of
`v`: in the list of its site the leg `p` is replaced by two legs that follow each other, first
`some p`, at the end of the edge of slot `2` of `v`, and then `none`, at the end of the edge of
slot `1`. -/
def unfuse (p : D.L) (v : D.V) (hpv : D.graph.pair (Sum.inr p) = Sum.inl (v, 0)) :
    TangleDiagram S where
  V := {u : D.V // u ≠ v}
  L := Option D.L
  graph := D.graph.unfuse hpv
  legs := fun s => (D.legs s).flatMap (D.unfuseLegs p)
  legs_nodup := fun s => by
    rw [List.nodup_flatMap]
    refine ⟨fun l _ => ?_, (D.legs_nodup s).imp fun hab => D.unfuseLegs_disjoint hab⟩
    unfold unfuseLegs
    split_ifs <;> simp
  legs_disjoint := fun s t hst z hs ht => by
    obtain ⟨a, ha, hza⟩ := List.mem_flatMap.mp hs
    obtain ⟨b, hb, hzb⟩ := List.mem_flatMap.mp ht
    have hab : a ≠ b := fun h => D.legs_disjoint s t hst ha (h ▸ hb)
    exact D.unfuseLegs_disjoint hab hza hzb
  legs_cover := fun z => by
    rcases z with _ | l
    · obtain ⟨s, hs⟩ := D.legs_cover p
      exact ⟨s, List.mem_flatMap.mpr
        ⟨p, hs, (mem_unfuseLegs D).mpr (Or.inr ⟨rfl, rfl⟩)⟩⟩
    · obtain ⟨s, hs⟩ := D.legs_cover l
      exact ⟨s, List.mem_flatMap.mpr ⟨l, hs, (mem_unfuseLegs D).mpr (Or.inl rfl)⟩⟩
  linked_leg := D.graph.unfuse_linked_leg hpv D.linked_leg

variable {D} {p : D.L} {v : D.V} (hpv : D.graph.pair (Sum.inr p) = Sum.inl (v, 0))

/-- The legs other than `none` of the diagram without the vertex `v` are the old legs. -/
def unfuseLegEquiv (D : TangleDiagram S) : {l : Option D.L // l ≠ none} ≃ D.L where
  toFun z := Option.get z.1 (Option.isSome_iff_ne_none.mpr z.2)
  invFun l := ⟨some l, Option.some_ne_none l⟩
  left_inv z := by
    obtain ⟨_ | l, hz⟩ := z
    · exact absurd rfl hz
    · rfl
  right_inv l := rfl

theorem halfEdgeEquiv_fuseEquiv_eq_unfuseEmb (x : HalfEdge {u : D.V // u ≠ v} (Option D.L)) :
    halfEdgeEquiv (Equiv.optionSubtypeNe v) (unfuseLegEquiv D)
        (fuseEquiv (some p) none (Option.some_ne_none p) (Sum.inl x)) = unfuseEmb v p x := by
  rcases x with ⟨u, i⟩ | _ | l
  · rw [fuseEquiv_inl_inl]
    rfl
  · rw [fuseEquiv_inl_inr_right]
    change Sum.inl (Equiv.optionSubtypeNe v none, (1 : Fin 3)) = Sum.inl (v, 1)
    rw [Equiv.optionSubtypeNe_none]
  · by_cases h : l = p
    · subst h
      rw [fuseEquiv_inl_inr_left]
      change Sum.inl (Equiv.optionSubtypeNe v none, (2 : Fin 3)) = unfuseEmb v l (Sum.inr (some l))
      rw [Equiv.optionSubtypeNe_none]
      simp [unfuseEmb]
    · rw [fuseEquiv_inl_inr_of_ne (some p) none (Option.some_ne_none p) (Option.some_ne_none l)
        (fun e => h (Option.some_injective _ e))]
      simp [unfuseEmb, h, halfEdgeEquiv, unfuseLegEquiv]

theorem map_filterMap_flatMap_unfuseLegs (p : D.L) (m : List D.L) :
    ((m.flatMap (D.unfuseLegs p)).filterMap fun l =>
      if h : l ≠ none then some (⟨l, h⟩ : {l : Option D.L // l ≠ none}) else none).map
        (unfuseLegEquiv D) = m := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    rw [List.flatMap_cons, List.filterMap_append, List.map_append, ih]
    unfold unfuseLegs
    by_cases h : a = p
    · subst h
      simp [unfuseLegEquiv]
    · simp [h, unfuseLegEquiv]

/-- Merging the two legs that have replaced `p` gives the diagram back. -/
theorem unfuse_fuse_iso :
    Iso κ ((D.unfuse p v hpv).fuse (some p) none (Option.some_ne_none p)) D := by
  refine Iso.of_fuse (D := D.unfuse p v hpv) (E := D) (Option.some_ne_none p)
    (Equiv.optionSubtypeNe v) (unfuseLegEquiv D) (fun x => ?_) ?_ (fun s => ?_)
  · have e1 := halfEdgeEquiv_fuseEquiv_eq_unfuseEmb (D := D) (p := p) (v := v) x
    have e2 := halfEdgeEquiv_fuseEquiv_eq_unfuseEmb (D := D) (p := p) (v := v)
      ((D.graph.unfuse hpv).pair x)
    exact (congrArg D.graph.pair e1).trans
      ((D.graph.unfuseEmb_unfuse_pair hpv x).symm.trans e2.symm)
  · exact (congrArg (fun a => D.graph.pair (Sum.inl (a, 0))) (Equiv.optionSubtypeNe_none v)).trans
      (D.graph.pair_eq_iff.mp hpv).symm
  · exact SiteKind.SameLegs.of_eq _ (map_filterMap_flatMap_unfuseLegs p (D.legs s)).symm

/-- If a diagram has a trivalent vertex, then the edge at some leg ends in a trivalent vertex. -/
theorem exists_leg_pair_inl (D : TangleDiagram S) (v : D.V) :
    ∃ (p : D.L) (w : D.V) (i : Fin 3), D.graph.pair (Sum.inr p) = Sum.inl (w, i) := by
  obtain ⟨l, hl⟩ := D.linked_leg v
  have key : ∀ b : D.V ⊕ D.L, D.graph.Linked (Sum.inl v) b → ∀ l : D.L, b = Sum.inr l →
      ∃ (p : D.L) (w : D.V) (i : Fin 3), D.graph.pair (Sum.inr p) = Sum.inl (w, i) := by
    intro b hb
    induction hb with
    | refl => intro l h; simp at h
    | tail _ hbc ih =>
      intro l h
      subst h
      obtain ⟨x, hx, hx'⟩ := hbc
      rcases x with ⟨w, i⟩ | m
      · refine ⟨l, w, i, ?_⟩
        rcases hy : D.graph.pair (Sum.inl (w, i)) with ⟨w', j⟩ | m
        · rw [hy] at hx'
          simp [vertexOf] at hx'
        · rw [hy] at hx'
          simp only [vertexOf, Sum.inr.injEq] at hx'
          subst hx'
          exact (D.graph.pair_eq_iff.mp hy).symm
      · exact ih m hx.symm
  exact key _ hl l rfl

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] {S : Type} {κ : S → SiteKind}

/-- The STU relation read backwards: the class of a diagram in which the edge at the leg `p` ends
in slot `0` of the trivalent vertex `v` is the difference of the classes of two diagrams without
`v`. -/
theorem of_eq_of_unfuse_sub (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (D : TangleDiagram S) {p : D.L} {v : D.V}
    (hpv : D.graph.pair (Sum.inr p) = Sum.inl (v, 0)) :
    of k κ D = of k κ (D.unfuse p v hpv)
      - of k κ ((D.unfuse p v hpv).permLegs (Equiv.swap (some p) none)) := by
  obtain ⟨s, hs⟩ := D.legs_cover p
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hs
  have hlegs : (D.unfuse p v hpv).legs s
      = l₁.flatMap (D.unfuseLegs p) ++ some p :: none :: l₂.flatMap (D.unfuseLegs p) := by
    change (D.legs s).flatMap (D.unfuseLegs p) = _
    rw [hl, List.flatMap_append, List.flatMap_cons]
    simp [unfuseLegs]
  rw [← of_stu (D.unfuse p v hpv) (Option.some_ne_none p) (hκ s) hlegs]
  exact of_iso (unfuse_fuse_iso hpv)

/-- On a skeleton, the diagrams without trivalent vertices span the space of diagrams: by the STU
relations every diagram is a combination of such diagrams. -/
theorem of_mem_span_isEmpty (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (D : TangleDiagram S) :
    of k κ D
      ∈ Submodule.span k {x | ∃ E : TangleDiagram S, IsEmpty E.V ∧ x = of k κ E} := by
  have key : ∀ (n : ℕ) (D : TangleDiagram S), Fintype.card D.V = n →
      of k κ D
        ∈ Submodule.span k {x | ∃ E : TangleDiagram S, IsEmpty E.V ∧ x = of k κ E} := by
    intro n
    induction n with
    | zero =>
      intro D hD
      exact Submodule.subset_span ⟨D, Fintype.card_eq_zero_iff.mp hD, rfl⟩
    | succ n ih =>
      intro D hD
      have hne : Nonempty D.V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨p, w, i, hp⟩ := D.exists_leg_pair_inl hne.some
      have step : ∀ (D : TangleDiagram S), Fintype.card D.V = n + 1 → ∀ (p : D.L) (w : D.V),
          D.graph.pair (Sum.inr p) = Sum.inl (w, 0) →
          of k κ D ∈ Submodule.span k
            {x | ∃ E : TangleDiagram S, IsEmpty E.V ∧ x = of k κ E} := by
        intro D hD p w hp
        have hcard : Fintype.card {u : D.V // u ≠ w} = n := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hD]
          rfl
        rw [of_eq_of_unfuse_sub hκ D hp]
        exact Submodule.sub_mem _ (ih (D.unfuse p w hp) hcard)
          (ih ((D.unfuse p w hp).permLegs (Equiv.swap (some p) none)) hcard)
      by_cases hi : i = 0
      · subst hi
        exact step D hD p w hp
      · have hsw : (D.swapSlots w 0 i).graph.pair (Sum.inr p) = Sum.inl (w, 0) := by
          change (D.graph.conj (Equiv.swap (Sum.inl (w, 0)) (Sum.inl (w, i)))).pair (Sum.inr p) = _
          rw [Diagram.map_pair, Equiv.symm_swap,
            Equiv.swap_apply_of_ne_of_ne (x := Sum.inr p) (by simp) (by simp), hp,
            Equiv.swap_apply_right]
          rfl
        have h := step (D.swapSlots w 0 i) hD p w hsw
        rw [of_swapSlots D w (Ne.symm hi)] at h
        simpa using Submodule.neg_mem _ h
  exact key _ D rfl

end TangleSpace

end Jacobi
