/-
The diagram with a new leg on the extra strand attached to the edge at a leg: cycles and words.
-/
import Canon.Lemmas.Jacobi.Forest.StarDefs
import Canon.Lemmas.Jacobi.Forest.StackForest
import Canon.Lemmas.Jacobi.Forest.Components
import Canon.Lemmas.Jacobi.TreeIso

/-!
# A new leg attached to the edge at a leg: cycles and Lie words

Let `q` and `r` be two legs of a Jacobi diagram `X` joined by an edge (a chord), and let `p` be
a third leg. Merging `q` into `p` attaches the leg `r` to the edge at `p`, through a new
trivalent vertex. If `X` has no cycle, the new diagram has none, and the Lie word read from `r`
is the bracket of the letter of `p` with the word read from `p` in `X`.

This applies to the diagram `D.attachStar j l` of a diagram `D` on `m` strands, in which a new
leg on the extra strand `*` is attached to the edge at the leg `l`.

## Main results

* `Jacobi.Diagram.hasCycle_sum_iff`: a disjoint union has a cycle exactly when a summand has.
* `Jacobi.TangleDiagram.not_hasCycle_fuse_of_chord`, `word_fuse_chord`: the general statements.
* `Jacobi.TangleDiagram.hasCycle_attachStar_iff`, `word_attachStar`: the case of `attachStar`;
  `attachStarLeg`, `attachStarNew` are the old legs and the new leg of `D.attachStar j l`.
-/

noncomputable section

namespace Jacobi

namespace Diagram

variable {V L W M : Type*}

/-- A step of a walk on a graph is a step of the walk on its disjoint union with another graph
placed after it. -/
theorem Step.sum_inl {D : Diagram V L} (E : Diagram W M) {x y : HalfEdge V L}
    (h : D.Step x y) :
    (D.sum E).Step (sumEquiv V W L M (Sum.inl x)) (sumEquiv V W L M (Sum.inl y)) := by
  refine ⟨?_, fun e => h.2 ?_⟩
  · rw [sum_pair_inl, vertexOf_sumEquiv_inl, vertexOf_sumEquiv_inl, h.1]
  · rw [sum_pair_inl] at e
    exact Sum.inl_injective ((sumEquiv V W L M).injective e)

/-- A step of a walk on a graph is a step of the walk on its disjoint union with another graph
placed before it. -/
theorem Step.sum_inr (D : Diagram V L) {E : Diagram W M} {x y : HalfEdge W M}
    (h : E.Step x y) :
    (D.sum E).Step (sumEquiv V W L M (Sum.inr x)) (sumEquiv V W L M (Sum.inr y)) := by
  refine ⟨?_, fun e => h.2 ?_⟩
  · rw [sum_pair_inr, vertexOf_sumEquiv_inr, vertexOf_sumEquiv_inr, h.1]
  · rw [sum_pair_inr] at e
    exact Sum.inr_injective ((sumEquiv V W L M).injective e)

/-- A cycle of the first of two graphs is a cycle of their disjoint union. -/
theorem HasCycle.sum_inl {D : Diagram V L} (E : Diagram W M) (h : D.HasCycle) :
    (D.sum E).HasCycle := by
  obtain ⟨x, hx⟩ := h
  exact ⟨_, Relation.TransGen.lift (fun y => sumEquiv V W L M (Sum.inl y))
    (fun _ _ hab => Step.sum_inl E hab) _ _ hx⟩

/-- A cycle of the second of two graphs is a cycle of their disjoint union. -/
theorem HasCycle.sum_inr (D : Diagram V L) {E : Diagram W M} (h : E.HasCycle) :
    (D.sum E).HasCycle := by
  obtain ⟨x, hx⟩ := h
  exact ⟨_, Relation.TransGen.lift (fun y => sumEquiv V W L M (Sum.inr y))
    (fun _ _ hab => Step.sum_inr D hab) _ _ hx⟩

/-- A step of a walk on a disjoint union that starts in the first summand is a step of a walk
on that summand. -/
theorem Step.of_sum_inl {D : Diagram V L} {E : Diagram W M} {x : HalfEdge V L}
    {z : HalfEdge (V ⊕ W) (L ⊕ M)} (h : (D.sum E).Step (sumEquiv V W L M (Sum.inl x)) z) :
    ∃ y, z = sumEquiv V W L M (Sum.inl y) ∧ D.Step x y := by
  obtain ⟨h1, h2⟩ := h
  rw [sum_pair_inl] at h1 h2
  obtain ⟨y | y, rfl⟩ := (sumEquiv V W L M).surjective z
  · rw [vertexOf_sumEquiv_inl, vertexOf_sumEquiv_inl] at h1
    refine ⟨y, rfl, ?_, fun e => h2 (by rw [e])⟩
    rcases hy : vertexOf y with a | a <;> rcases hp : vertexOf (D.pair x) with b | b <;>
      rw [hy, hp] at h1 <;> simp_all
  · rw [vertexOf_sumEquiv_inr, vertexOf_sumEquiv_inl] at h1
    rcases hy : vertexOf y with a | a <;> rcases hp : vertexOf (D.pair x) with b | b <;>
      rw [hy, hp] at h1 <;> simp_all

/-- A step of a walk on a disjoint union that starts in the second summand is a step of a walk
on that summand. -/
theorem Step.of_sum_inr {D : Diagram V L} {E : Diagram W M} {x : HalfEdge W M}
    {z : HalfEdge (V ⊕ W) (L ⊕ M)} (h : (D.sum E).Step (sumEquiv V W L M (Sum.inr x)) z) :
    ∃ y, z = sumEquiv V W L M (Sum.inr y) ∧ E.Step x y := by
  obtain ⟨h1, h2⟩ := h
  rw [sum_pair_inr] at h1 h2
  obtain ⟨y | y, rfl⟩ := (sumEquiv V W L M).surjective z
  · rw [vertexOf_sumEquiv_inl, vertexOf_sumEquiv_inr] at h1
    rcases hy : vertexOf y with a | a <;> rcases hp : vertexOf (E.pair x) with b | b <;>
      rw [hy, hp] at h1 <;> simp_all
  · rw [vertexOf_sumEquiv_inr, vertexOf_sumEquiv_inr] at h1
    refine ⟨y, rfl, ?_, fun e => h2 (by rw [e])⟩
    rcases hy : vertexOf y with a | a <;> rcases hp : vertexOf (E.pair x) with b | b <;>
      rw [hy, hp] at h1 <;> simp_all

/-- A walk on a disjoint union that starts in the first summand is a walk on that summand. -/
theorem transGen_step_of_sum_inl {D : Diagram V L} {E : Diagram W M} {x : HalfEdge V L}
    {z : HalfEdge (V ⊕ W) (L ⊕ M)}
    (h : Relation.TransGen (D.sum E).Step (sumEquiv V W L M (Sum.inl x)) z) :
    ∃ y, z = sumEquiv V W L M (Sum.inl y) ∧ Relation.TransGen D.Step x y := by
  induction h with
  | single h =>
    obtain ⟨y, rfl, hy⟩ := h.of_sum_inl
    exact ⟨y, rfl, Relation.TransGen.single hy⟩
  | tail _ h2 ih =>
    obtain ⟨y, rfl, hy⟩ := ih
    obtain ⟨y', rfl, hy'⟩ := h2.of_sum_inl
    exact ⟨y', rfl, Relation.TransGen.tail hy hy'⟩

/-- A walk on a disjoint union that starts in the second summand is a walk on that summand. -/
theorem transGen_step_of_sum_inr {D : Diagram V L} {E : Diagram W M} {x : HalfEdge W M}
    {z : HalfEdge (V ⊕ W) (L ⊕ M)}
    (h : Relation.TransGen (D.sum E).Step (sumEquiv V W L M (Sum.inr x)) z) :
    ∃ y, z = sumEquiv V W L M (Sum.inr y) ∧ Relation.TransGen E.Step x y := by
  induction h with
  | single h =>
    obtain ⟨y, rfl, hy⟩ := h.of_sum_inr
    exact ⟨y, rfl, Relation.TransGen.single hy⟩
  | tail _ h2 ih =>
    obtain ⟨y, rfl, hy⟩ := ih
    obtain ⟨y', rfl, hy'⟩ := h2.of_sum_inr
    exact ⟨y', rfl, Relation.TransGen.tail hy hy'⟩

/-- A cycle of a disjoint union of two graphs is a cycle of one of them. -/
theorem HasCycle.of_sum {D : Diagram V L} {E : Diagram W M} (h : (D.sum E).HasCycle) :
    D.HasCycle ∨ E.HasCycle := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨x | x, rfl⟩ := (sumEquiv V W L M).surjective z
  · obtain ⟨y, hy, hxy⟩ := transGen_step_of_sum_inl hz
    obtain rfl : x = y := Sum.inl_injective ((sumEquiv V W L M).injective hy)
    exact Or.inl ⟨x, hxy⟩
  · obtain ⟨y, hy, hxy⟩ := transGen_step_of_sum_inr hz
    obtain rfl : x = y := Sum.inr_injective ((sumEquiv V W L M).injective hy)
    exact Or.inr ⟨x, hxy⟩

/-- A disjoint union of two graphs has a cycle exactly when one of them has. -/
theorem hasCycle_sum_iff (D : Diagram V L) (E : Diagram W M) :
    (D.sum E).HasCycle ↔ D.HasCycle ∨ E.HasCycle :=
  ⟨HasCycle.of_sum, fun h => h.elim (HasCycle.sum_inl E) (HasCycle.sum_inr D)⟩

/-- The two legs of an edge without trivalent vertex form a connected component: a vertex in the
component of one of them is one of them. -/
theorem eq_or_eq_of_linked_of_pair_eq_inr {D : Diagram V L} {q r : L}
    (h : D.pair (Sum.inr q) = Sum.inr r) {a : V ⊕ L} (ha : D.Linked (Sum.inr q) a) :
    a = Sum.inr q ∨ a = Sum.inr r := by
  induction ha with
  | refl => exact Or.inl rfl
  | tail _ hbc ih =>
    obtain ⟨x, hx, rfl⟩ := hbc
    rcases ih with rfl | rfl
    · obtain rfl := eq_inr_of_vertexOf_eq hx
      rw [h]
      exact Or.inr rfl
    · obtain rfl := eq_inr_of_vertexOf_eq hx
      rw [D.pair_eq_iff.mpr h.symm]
      exact Or.inl rfl

end Diagram

namespace TangleDiagram

open Diagram

section chord

variable {S : Type} (X : TangleDiagram S) {p q r : X.L} (hpq : p ≠ q)
  (hqr : X.graph.pair (Sum.inr q) = Sum.inr r) (hpr : p ≠ r)

include hqr in
/-- The two legs of an edge are different. -/
theorem ne_of_pair_eq_inr : r ≠ q := fun e =>
  X.graph.pair_ne (Sum.inr q) (by rw [hqr, e])

include hqr hpr in
/-- When the merged leg `q` is joined by an edge to a leg `r`, the leg `r` is joined to slot `1`
of the new vertex. -/
theorem fuse_pair_inr_of_pair_eq_inr (hrq : r ≠ q) :
    (X.fuse p q hpq).graph.pair (Sum.inr ⟨r, hrq⟩) = Sum.inl (none, 1) := by
  have h := fuse_pair_emb X hpq (Sum.inr r)
  rwa [fuseEquiv_inl_inr_of_ne p q hpq hrq (Ne.symm hpr), X.graph.pair_eq_iff.mpr hqr.symm,
    fuseEquiv_inl_inr_right] at h

include hqr hpr in
/-- When the merged leg `q` is joined by an edge to a leg `r`, slot `1` of the new vertex is
joined to `r`. -/
theorem fuse_pair_none_one (hrq : r ≠ q) :
    (X.fuse p q hpq).graph.pair (Sum.inl (none, 1)) = Sum.inr ⟨r, hrq⟩ :=
  (X.fuse p q hpq).graph.pair_eq_iff.mpr (fuse_pair_inr_of_pair_eq_inr X hpq hqr hpr hrq).symm

variable {R : Type*} [CommRing R] {Y Y' : Type*}

/-- A complete reading of a diagram that meets neither of two legs `p`, `q` is a complete
reading of the diagram with `q` merged into `p`, and gives the same word, the letters of the
legs that the reading meets, which have a property `G`, being carried along by a map of Lie
algebras. -/
theorem reads_and_lieWord_fuse (c : X.L → Y) (c' : {l : X.L // l ≠ q} → Y')
    (ψ : FreeLieAlgebra R Y →ₗ⁅R⁆ FreeLieAlgebra R Y') (G : X.L → Prop)
    (hc : ∀ (l : X.L) (h : l ≠ q), l ≠ p → G l →
      FreeLieAlgebra.of R (c' ⟨l, h⟩) = ψ (FreeLieAlgebra.of R (c l)))
    {n : ℕ} {x : HalfEdge X.V X.L} (hr : X.graph.Reads n x)
    (hG : ∀ l ∈ X.graph.leaves n x, l ≠ q ∧ l ≠ p ∧ G l) :
    (X.fuse p q hpq).graph.Reads n (fuseEquiv p q hpq (Sum.inl x)) ∧
      (X.fuse p q hpq).graph.lieWord R c' n (fuseEquiv p q hpq (Sum.inl x))
        = ψ (X.graph.lieWord R c n x) := by
  refine reads_and_lieWord_of_hom (fun x => fuseEquiv p q hpq (Sum.inl x)) c c' ψ
    (fun l => l ≠ q ∧ l ≠ p ∧ G l) (fun x v i hx => ⟨some v, ?_, rfl, rfl⟩)
    (fun x l hx hl => ⟨⟨l, hl.1⟩, ?_, hc l hl.1 hl.2.1 hl.2.2⟩) hr hG
  · have h := fuse_pair_emb X hpq x
    rw [hx] at h
    exact h
  · have h := fuse_pair_emb X hpq x
    rw [hx, fuseEquiv_inl_inr_of_ne p q hpq hl.1 hl.2.1] at h
    exact h

include hpq hqr hpr in
/-- In a diagram without cycles, the reading from a leg `p` meets neither `p` nor the two legs
`q`, `r` of an edge that joins two other legs. -/
theorem ne_of_mem_leaves_inr (hX : ¬ X.graph.HasCycle) {n : ℕ} {l : X.L}
    (hl : l ∈ X.graph.leaves n (Sum.inr p)) : l ≠ q ∧ l ≠ p ∧ l ≠ r := by
  have h1 : X.graph.Linked (Sum.inr p) (Sum.inr l) := linked_of_mem_leaves hl
  refine ⟨fun e => ?_, fun e => notMem_leaves_inr hX n p (e ▸ hl), fun e => ?_⟩
  · subst e
    rcases eq_or_eq_of_linked_of_pair_eq_inr hqr h1.symm with h2 | h2
    · exact hpq (Sum.inr_injective h2)
    · exact hpr (Sum.inr_injective h2)
  · subst e
    rcases eq_or_eq_of_linked_of_pair_eq_inr (X.graph.pair_eq_iff.mpr hqr.symm) h1.symm
      with h2 | h2
    · exact hpr (Sum.inr_injective h2)
    · exact hpq (Sum.inr_injective h2)

include hqr hpr in
/-- Merging into a leg `p` one of the two legs of an edge that joins two other legs creates no
cycle. -/
theorem not_hasCycle_fuse_of_chord (hX : ¬ X.graph.HasCycle) :
    ¬ (X.fuse p q hpq).graph.HasCycle := by
  have hrq : r ≠ q := ne_of_pair_eq_inr X hqr
  have hN : 1 ≤ Fintype.card (HalfEdge X.V X.L) :=
    Fintype.card_pos_iff.mpr ⟨Sum.inr p⟩
  have h0 : (X.fuse p q hpq).graph.Reads 1 (Sum.inl (none, 0)) :=
    reads_succ_of_inr 0 (fuse_pair_none_zero X hpq)
  have h1 : (X.fuse p q hpq).graph.Reads 1 (Sum.inl (none, 1)) :=
    reads_succ_of_inr 0 (fuse_pair_none_one X hpq hqr hpr hrq)
  have h2 : (X.fuse p q hpq).graph.Reads (Fintype.card (HalfEdge X.V X.L))
      (Sum.inl (none, 2)) := by
    have h := (reads_and_lieWord_fuse (R := ℤ) X hpq (fun _ => ()) (fun _ => ()) LieHom.id
      (fun l => l ≠ r) (fun _ _ _ _ => rfl) (reads_card hX (Sum.inr p))
      (fun l hl => ne_of_mem_leaves_inr X hpq hqr hpr hX hl)).1
    rwa [fuseEquiv_inl_inr_left] at h
  refine not_hasCycle_of_reads fun z => ?_
  rcases fuse_cases X hpq z with ⟨x, rfl⟩ | rfl | rfl
  · refine ⟨_, reads_add_of_hom (fun x => fuseEquiv p q hpq (Sum.inl x))
      (Fintype.card (HalfEdge X.V X.L) + 1) (fun x v i hx => ⟨some v, ?_, rfl, rfl⟩)
      (fun x l hx => ?_) (reads_card hX x)⟩
    · have h := fuse_pair_emb X hpq x
      rw [hx] at h
      exact h
    · have hp := fuse_pair_emb X hpq x
      rw [hx] at hp
      by_cases hlq : l = q
      · subst hlq
        rw [fuseEquiv_inl_inr_right] at hp
        exact (reads_succ_iff_of_inl _ hp).mpr ⟨h2, h0.mono hN⟩
      · by_cases hlp : l = p
        · subst hlp
          rw [fuseEquiv_inl_inr_left] at hp
          exact (reads_succ_iff_of_inl _ hp).mpr ⟨h0.mono hN, h1.mono hN⟩
        · rw [fuseEquiv_inl_inr_of_ne p q hpq hlq hlp] at hp
          exact reads_succ_of_inr _ hp
  · exact ⟨1, h0⟩
  · exact ⟨_, (reads_succ_iff_of_inl _ (fuse_pair_leg X hpq)).mpr ⟨h1.mono hN, h2⟩⟩

include hqr hpr in
/-- Let `q` and `r` be two legs of a diagram without cycles joined by an edge, and `p` a third
leg. In the diagram with `q` merged into `p`, the Lie word read from `r` is the bracket of the
letter of `p` with the word read from `p` in the diagram, the letters of the legs other than
`p`, `q`, `r` being carried along by a map of Lie algebras. -/
theorem word_fuse_chord (hX : ¬ X.graph.HasCycle) (hrq : r ≠ q) (c : X.L → Y)
    (c' : {l : X.L // l ≠ q} → Y') (ψ : FreeLieAlgebra R Y →ₗ⁅R⁆ FreeLieAlgebra R Y')
    (hc : ∀ (l : X.L) (h : l ≠ q), l ≠ p → l ≠ r →
      FreeLieAlgebra.of R (c' ⟨l, h⟩) = ψ (FreeLieAlgebra.of R (c l))) :
    (X.fuse p q hpq).graph.word R c' (Sum.inr ⟨r, hrq⟩)
      = ⁅FreeLieAlgebra.of R (c' ⟨p, hpq⟩), ψ (X.graph.word R c (Sum.inr p))⁆ := by
  have hE := not_hasCycle_fuse_of_chord X hpq hqr hpr hX
  have e0 : (X.fuse p q hpq).graph.word R c' (Sum.inl (none, (1 : Fin 3) + 2))
      = FreeLieAlgebra.of R (c' ⟨p, hpq⟩) :=
    word_of_pair_eq_inr _ c' (fuse_pair_none_zero X hpq)
  have e2 : (X.fuse p q hpq).graph.word R c' (Sum.inl (none, (1 : Fin 3) + 1))
      = ψ (X.graph.word R c (Sum.inr p)) := by
    obtain ⟨hr, hw⟩ := reads_and_lieWord_fuse X hpq c c' ψ (fun l => l ≠ r) hc
      (reads_card hX (Sum.inr p)) (fun l hl => ne_of_mem_leaves_inr X hpq hqr hpr hX hl)
    rw [fuseEquiv_inl_inr_left] at hr hw
    exact (lieWord_eq_word hE c' hr).symm.trans hw
  rw [word_of_pair_eq_inl hE c' (fuse_pair_inr_of_pair_eq_inr X hpq hqr hpr hrq), e0, e2]

end chord

section attachStar

/-- Removing the element `b` of the second type from a list of elements of a first type
followed by copies of `b` leaves the elements of the first type. -/
theorem filterMap_ne_inr_map_inl {A B : Type*} [DecidableEq (A ⊕ B)] (b : B) (P : List A)
    (Q : List B) (hQ : ∀ x ∈ Q, x = b) :
    (P.map Sum.inl ++ Q.map Sum.inr).filterMap
        (fun x : A ⊕ B => if h : x ≠ Sum.inr b then some (⟨x, h⟩ : {x // x ≠ Sum.inr b}) else none)
      = P.map fun a => ⟨Sum.inl a, Sum.inl_ne_inr⟩ := by
  have h1 : (Q.map Sum.inr).filterMap
      (fun x : A ⊕ B => if h : x ≠ Sum.inr b then some (⟨x, h⟩ : {x // x ≠ Sum.inr b}) else none)
      = [] := by
    refine List.filterMap_eq_nil_iff.mpr fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rw [hQ y hy]
    exact dif_neg (not_not.mpr rfl)
  have h2 : (P.map Sum.inl).filterMap
      (fun x : A ⊕ B => if h : x ≠ Sum.inr b then some (⟨x, h⟩ : {x // x ≠ Sum.inr b}) else none)
      = P.map fun a => ⟨Sum.inl a, Sum.inl_ne_inr⟩ := by
    induction P with
    | nil => rfl
    | cons a P ih =>
      rw [List.map_cons, List.filterMap_cons, ih, dif_pos Sum.inl_ne_inr, List.map_cons]
  rw [List.filterMap_append, h1, h2, List.append_nil]

variable {m : ℕ} (D : TangleDiagram (Fin m)) (j : Fin m) (l : D.L)

/-- A leg of a diagram `D` on the strands as a leg of the diagram with a new leg on `*`
attached. -/
def attachStarLeg (x : D.L) : (D.attachStar j l).L :=
  ⟨Sum.inl x, Sum.inl_ne_inr⟩

/-- The new leg on `*` of the diagram with a new leg on `*` attached. -/
def attachStarNew : (D.attachStar j l).L :=
  ⟨Sum.inr (1 : Fin 2), fun h => (by decide : (1 : Fin 2) ≠ 0) (Sum.inr_injective h)⟩

/-- The legs on the strands of a diagram with a new leg on `*` attached are those of the
diagram. -/
theorem attachStar_legs_inl (s : Fin m) :
    (D.attachStar j l).legs (Sum.inl s) = (D.legs s).map (D.attachStarLeg j l) := by
  have h : ∀ x ∈ (Forest.strut j).legs (Sum.inl s), x = (0 : Fin 2) := by
    intro x hx
    rw [Forest.strut_legs_inl] at hx
    split_ifs at hx
    · exact List.mem_singleton.mp hx
    · exact absurd hx List.not_mem_nil
  have h2 := filterMap_ne_inr_map_inl (0 : Fin 2) (D.addStar.legs (Sum.inl s))
    ((Forest.strut j).legs (Sum.inl s)) h
  refine h2.trans ?_
  rw [addStar_legs_inl]
  rfl

/-- The new leg is the only leg on `*` of a diagram with a new leg on `*` attached. -/
theorem attachStar_legs_inr (u : Unit) :
    (D.attachStar j l).legs (Sum.inr u) = [D.attachStarNew j l] :=
  rfl

/-- The site of a leg of the diagram, seen in the diagram with a new leg on `*` attached. -/
theorem site_attachStarLeg (x : D.L) :
    (D.attachStar j l).site (D.attachStarLeg j l x) = Sum.inl (D.site x) :=
  site_eq_of_mem _ (by
    rw [attachStar_legs_inl]
    exact List.mem_map.mpr ⟨x, D.mem_legs_site x, rfl⟩)

/-- The chord from a strand to `*` joins its foot on the strand to its foot on `*`. -/
theorem stack_addStar_strut_pair :
    (D.addStar.stack (Forest.strut j)).graph.pair (Sum.inr (Sum.inr (0 : Fin 2)))
      = Sum.inr (Sum.inr (1 : Fin 2)) :=
  stack_pair_inr D.addStar (Forest.strut j) (Sum.inr (0 : Fin 2))

/-- A diagram on the strands followed by a chord to `*` has a cycle exactly when the diagram
has one. -/
theorem hasCycle_stack_addStar_strut_iff :
    (D.addStar.stack (Forest.strut j)).graph.HasCycle ↔ D.graph.HasCycle := by
  refine (hasCycle_sum_iff D.graph (Forest.strut j).graph).trans
    ⟨fun h => h.resolve_right ?_, Or.inl⟩
  exact @not_hasCycle_of_isEmpty Empty (Fin 2) _ (Forest.strut j).graph

/-- Attaching a new leg on `*` to the edge at a leg creates no cycle and destroys none. -/
theorem hasCycle_attachStar_iff : (D.attachStar j l).graph.HasCycle ↔ D.graph.HasCycle := by
  constructor
  · intro h
    by_contra hD
    exact not_hasCycle_fuse_of_chord (D.addStar.stack (Forest.strut j)) Sum.inl_ne_inr
      (stack_addStar_strut_pair D j) Sum.inl_ne_inr
      (fun hc => hD ((hasCycle_stack_addStar_strut_iff D j).mp hc)) h
  · intro h
    exact hasCycle_fuse _ _ ((hasCycle_stack_addStar_strut_iff D j).mpr h)

variable {R : Type*} [CommRing R] {Y Y' : Type*}

/-- The Lie word read from the new leg on `*` of the diagram in which this leg is attached to
the edge at the leg `l` of a diagram `D` without cycles: the bracket of the letter of `l` with
the word read from `l` in `D`, when the letters of the legs of `D` are carried along by a map
of Lie algebras. -/
theorem word_attachStar_of_letters (hD : ¬ D.graph.HasCycle) (c : D.L → Y)
    (c' : (D.attachStar j l).L → Y') (ψ : FreeLieAlgebra R Y →ₗ⁅R⁆ FreeLieAlgebra R Y')
    (hc : ∀ x, x ≠ l → FreeLieAlgebra.of R (c' (D.attachStarLeg j l x))
      = ψ (FreeLieAlgebra.of R (c x))) :
    (D.attachStar j l).graph.word R c' (Sum.inr (D.attachStarNew j l))
      = ⁅FreeLieAlgebra.of R (c' (D.attachStarLeg j l l)),
          ψ (D.graph.word R c (Sum.inr l))⁆ := by
  have hX : ¬ (D.addStar.stack (Forest.strut j)).graph.HasCycle :=
    fun hc => hD ((hasCycle_stack_addStar_strut_iff D j).mp hc)
  have h1 := word_fuse_chord (R := R) (D.addStar.stack (Forest.strut j)) Sum.inl_ne_inr
    (stack_addStar_strut_pair D j) Sum.inl_ne_inr hX
    (fun h => (by decide : (1 : Fin 2) ≠ 0) (Sum.inr_injective h)) (Sum.elim c fun _ => c l) c' ψ
    (fun x hx0 hxl hx1 => by
      rcases x with x | i
      · exact hc x fun e => hxl (congrArg Sum.inl e)
      · exfalso
        have hi : i = (0 : Fin 2) ∨ i = (1 : Fin 2) := by
          change Fin 2 at i
          fin_cases i
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hi with rfl | rfl
        · exact hx0 rfl
        · exact hx1 rfl)
  refine h1.trans (congrArg (fun t => ⁅FreeLieAlgebra.of R (c' (D.attachStarLeg j l l)), ψ t⁆) ?_)
  exact (isReadingMap_sum_inl D.graph (Forest.strut j).graph).word hX R
    (Sum.elim c fun _ => c l) (Sum.inr l)

variable (R) in
/-- The map of free Lie algebras that reads a letter of the `m` strands as a letter of the
strands and `*`. -/
def inlHom (m : ℕ) : FreeLieAlgebra R (Fin m) →ₗ⁅R⁆ FreeLieAlgebra R (Fin m ⊕ Unit) :=
  FreeLieAlgebra.lift R fun i => FreeLieAlgebra.of R (Sum.inl i)

/-- The map `inlHom` sends the letter of a strand to the letter of the same strand. -/
@[simp]
theorem inlHom_of (i : Fin m) :
    inlHom R m (FreeLieAlgebra.of R i) = FreeLieAlgebra.of R (Sum.inl i) :=
  FreeLieAlgebra.lift_of_apply _ i

/-- The Lie word read from the new leg on `*` of the diagram in which this leg is attached to
the edge at a leg `l` on the strand `j` of a diagram `D` without cycles, the legs carrying the
letters of their sites: the bracket of the letter of `j` with the word read from `l` in `D`. -/
theorem word_attachStar (hD : ¬ D.graph.HasCycle) (hl : l ∈ D.legs j) :
    (D.attachStar j l).graph.word R (D.attachStar j l).site (Sum.inr (D.attachStarNew j l))
      = ⁅FreeLieAlgebra.of R (Sum.inl j : Fin m ⊕ Unit),
          inlHom R m (D.graph.word R D.site (Sum.inr l))⁆ := by
  have h := word_attachStar_of_letters (R := R) D j l hD D.site (D.attachStar j l).site
    (inlHom R m) (fun x _ => by rw [site_attachStarLeg, inlHom_of])
  rwa [site_attachStarLeg, D.site_eq_of_mem hl] at h

end attachStar

end TangleDiagram

end Jacobi

end
