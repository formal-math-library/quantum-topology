import Canon.Lemmas.Jacobi.Forest.Reading
import Canon.Lemmas.Jacobi.Forest.Components

/-!
# Merging two legs of a forest

Let two legs `p`, `q` of a Jacobi diagram without cycles lie in two different connected
components. The diagram in which `q` is merged into `p` has no cycle either, and its Lie words
are read off from those of the diagram: a reading that meets neither `p` nor `q` is unchanged,
and the word read from the merged leg is the bracket of the words read from `p` and from `q`.

## Main results

* `Jacobi.TangleDiagram.not_hasCycle_fuse`: merging two legs of different components of a
  forest gives a forest.
* `Jacobi.TangleDiagram.word_fuse`, `word_fuse_inr`: the words of the readings that avoid the
  two legs.
* `Jacobi.TangleDiagram.word_fuse_leg`: the word read from the merged leg.
* `Jacobi.TangleDiagram.fuse_site`, `permLegs_swap_site`: the sites of the legs after a merging,
  and after the exchange of two legs of one site.
-/

noncomputable section

namespace Jacobi

namespace Diagram

variable {V L W M : Type*}

/-- Let a map `φ` of the half-edges of a graph `D` to those of a graph `E` respect the edges that
end at a trivalent vertex, together with the two other slots of that vertex, and send the edges
that end at a leg with the property `G` to edges that end at a leg. Then a complete reading of
`D` that meets only legs with the property `G` is carried to a complete reading of `E`. -/
theorem reads_of_hom {D : Diagram V L} {E : Diagram W M} (φ : HalfEdge V L → HalfEdge W M)
    (G : L → Prop)
    (hv : ∀ x v i, D.pair x = Sum.inl (v, i) → ∃ w, E.pair (φ x) = Sum.inl (w, i) ∧
      φ (Sum.inl (v, i + 1)) = Sum.inl (w, i + 1) ∧ φ (Sum.inl (v, i + 2)) = Sum.inl (w, i + 2))
    (hl : ∀ x l, D.pair x = Sum.inr l → G l → ∃ l', E.pair (φ x) = Sum.inr l')
    {n : ℕ} {x : HalfEdge V L} (hr : D.Reads n x) (hG : ∀ l ∈ D.leaves n x, G l) :
    E.Reads n (φ x) := by
  induction n generalizing x with
  | zero => exact absurd hr (D.not_reads_zero x)
  | succ n ih =>
    rcases hx : D.pair x with ⟨v, i⟩ | l
    · obtain ⟨w, hw, h1, h2⟩ := hv x v i hx
      rw [reads_succ_iff_of_inl _ hx] at hr
      rw [leaves_succ_of_inl D n hx] at hG
      have i1 := ih hr.1 fun l hl => hG l (Multiset.mem_add.mpr (Or.inl hl))
      have i2 := ih hr.2 fun l hl => hG l (Multiset.mem_add.mpr (Or.inr hl))
      rw [h1] at i1
      rw [h2] at i2
      exact (reads_succ_iff_of_inl _ hw).mpr ⟨i1, i2⟩
    · rw [leaves_succ_of_inr D n hx] at hG
      obtain ⟨l', hl'⟩ := hl x l hx (hG l (Multiset.mem_singleton_self l))
      exact reads_succ_of_inr _ hl'

end Diagram

namespace TangleDiagram

open Diagram

variable {S : Type} (D : TangleDiagram S) {p q : D.L} (hpq : p ≠ q)

/-- An edge that ends at a trivalent vertex ends at the same vertex after two legs are
merged. -/
theorem fuse_pair_emb_inl {x : HalfEdge D.V D.L} {v : D.V} {i : Fin 3}
    (hx : D.graph.pair x = Sum.inl (v, i)) :
    (D.fuse p q hpq).graph.pair (fuseEquiv p q hpq (Sum.inl x)) = Sum.inl (some v, i) :=
  (fuse_pair_emb D hpq x).trans (congrArg (fun z => fuseEquiv p q hpq (Sum.inl z)) hx)

/-- An edge that ends at a leg other than the two merged ones ends at the same leg after the
merging. -/
theorem fuse_pair_emb_inr {x : HalfEdge D.V D.L} {l : D.L} (hx : D.graph.pair x = Sum.inr l)
    (hq : l ≠ q) (hp : l ≠ p) :
    (D.fuse p q hpq).graph.pair (fuseEquiv p q hpq (Sum.inl x)) = Sum.inr ⟨l, hq⟩ :=
  (fuse_pair_emb D hpq x).trans
    ((congrArg (fun z => fuseEquiv p q hpq (Sum.inl z)) hx).trans
      (fuseEquiv_inl_inr_of_ne p q hpq hq hp))

/-- A complete reading that meets neither of two legs is still a complete reading after the two
legs are merged. -/
theorem reads_fuse {n : ℕ} {x : HalfEdge D.V D.L} (hr : D.graph.Reads n x)
    (hG : ∀ l ∈ D.graph.leaves n x, l ≠ p ∧ l ≠ q) :
    (D.fuse p q hpq).graph.Reads n (fuseEquiv p q hpq (Sum.inl x)) :=
  reads_of_hom (fun x => fuseEquiv p q hpq (Sum.inl x)) (fun l => l ≠ p ∧ l ≠ q)
    (fun _ v _ hx => ⟨some v, fuse_pair_emb_inl D hpq hx, rfl, rfl⟩)
    (fun _ l hx hl => ⟨⟨l, hl.2⟩, fuse_pair_emb_inr D hpq hx hl.2 hl.1⟩) hr hG

/-- A complete reading that meets neither of two legs gives the same Lie word after the two legs
are merged. -/
theorem lieWord_fuse (R : Type*) [CommRing R] {X : Type*} (c : D.L → X)
    (c' : {l : D.L // l ≠ q} → X) (hc : ∀ l, c' l = c l.1) {n : ℕ} {x : HalfEdge D.V D.L}
    (hr : D.graph.Reads n x) (hG : ∀ l ∈ D.graph.leaves n x, l ≠ p ∧ l ≠ q) :
    (D.fuse p q hpq).graph.lieWord R c' n (fuseEquiv p q hpq (Sum.inl x)) =
      D.graph.lieWord R c n x :=
  (reads_and_lieWord_of_hom (fun x => fuseEquiv p q hpq (Sum.inl x)) c c' LieHom.id
    (fun l => l ≠ p ∧ l ≠ q)
    (fun _ v _ hx => ⟨some v, fuse_pair_emb_inl D hpq hx, rfl, rfl⟩)
    (fun _ l hx hl => ⟨⟨l, hl.2⟩, fuse_pair_emb_inr D hpq hx hl.2 hl.1,
      congrArg (FreeLieAlgebra.of R) (hc ⟨l, hl.2⟩)⟩) hr hG).2

/-- Merging two legs that lie in two different connected components of a diagram without cycles
gives a diagram without cycles. -/
theorem not_hasCycle_fuse (hD : ¬ D.graph.HasCycle)
    (h : ¬ D.graph.Linked (Sum.inr p) (Sum.inr q)) : ¬ (D.fuse p q hpq).graph.HasCycle := by
  set N := Fintype.card (HalfEdge D.V D.L) with hN
  have hN1 : 1 ≤ N := Fintype.card_pos_iff.mpr ⟨Sum.inr p⟩
  have h2 : (D.fuse p q hpq).graph.Reads N (Sum.inl (none, 2)) := by
    have := reads_fuse D hpq (reads_card hD (Sum.inr p)) (fun l hl => ⟨?_, ?_⟩)
    · rwa [fuseEquiv_inl_inr_left] at this
    · rintro rfl
      exact notMem_leaves_inr hD _ _ hl
    · rintro rfl
      exact h (linked_of_mem_leaves hl)
  have h1 : (D.fuse p q hpq).graph.Reads N (Sum.inl (none, 1)) := by
    have := reads_fuse D hpq (reads_card hD (Sum.inr q)) (fun l hl => ⟨?_, ?_⟩)
    · rwa [fuseEquiv_inl_inr_right] at this
    · rintro rfl
      exact h (linked_of_mem_leaves hl).symm
    · rintro rfl
      exact notMem_leaves_inr hD _ _ hl
  have h0 : (D.fuse p q hpq).graph.Reads 1 (Sum.inl (none, 0)) :=
    reads_succ_of_inr 0 (fuse_pair_none_zero D hpq)
  have hnone : ∀ i : Fin 3, (D.fuse p q hpq).graph.Reads N (Sum.inl (none, i)) := by
    intro i
    rcases slot_cases i with rfl | rfl | rfl
    · exact h0.mono hN1
    · exact h1
    · exact h2
  refine not_hasCycle_of_reads fun z => ?_
  rcases fuse_cases D hpq z with ⟨x, rfl⟩ | rfl | rfl
  · refine ⟨N + (N + 1), reads_add_of_hom (fun x => fuseEquiv p q hpq (Sum.inl x)) (N + 1)
      (fun _ v _ hx => ⟨some v, fuse_pair_emb_inl D hpq hx, rfl, rfl⟩) (fun y l hy => ?_)
      (reads_card hD x)⟩
    by_cases hlq : l = q
    · subst hlq
      have e : (D.fuse p l hpq).graph.pair (fuseEquiv p l hpq (Sum.inl y)) =
          Sum.inl (none, 1) :=
        (fuse_pair_emb D hpq y).trans
          ((congrArg (fun z => fuseEquiv p l hpq (Sum.inl z)) hy).trans
            (fuseEquiv_inl_inr_right p l hpq))
      exact (reads_succ_iff_of_inl N e).mpr ⟨hnone _, hnone _⟩
    · by_cases hlp : l = p
      · subst hlp
        have e : (D.fuse l q hpq).graph.pair (fuseEquiv l q hpq (Sum.inl y)) =
            Sum.inl (none, 2) :=
          (fuse_pair_emb D hpq y).trans
            ((congrArg (fun z => fuseEquiv l q hpq (Sum.inl z)) hy).trans
              (fuseEquiv_inl_inr_left l q hpq))
        exact (reads_succ_iff_of_inl N e).mpr ⟨hnone _, hnone _⟩
      · exact (reads_succ_of_inr 0 (fuse_pair_emb_inr D hpq hy hlq hlp)).mono (by omega)
  · exact ⟨1, h0⟩
  · exact ⟨N + 1, (reads_succ_iff_of_inl N (fuse_pair_leg D hpq)).mpr ⟨hnone _, hnone _⟩⟩

variable (R : Type*) [CommRing R] {X : Type*}

/-- In a diagram without cycles, a reading that meets neither of two legs gives the same word
after the two legs are merged, if the merged diagram has no cycle. -/
theorem word_fuse (hD : ¬ D.graph.HasCycle) (hF : ¬ (D.fuse p q hpq).graph.HasCycle)
    (c : D.L → X) (c' : {l : D.L // l ≠ q} → X) (hc : ∀ l, c' l = c l.1)
    {x : HalfEdge D.V D.L}
    (hG : ∀ l ∈ D.graph.leaves (Fintype.card (HalfEdge D.V D.L)) x, l ≠ p ∧ l ≠ q) :
    (D.fuse p q hpq).graph.word R c' (fuseEquiv p q hpq (Sum.inl x)) = D.graph.word R c x := by
  rw [← lieWord_eq_word hF c' (reads_fuse D hpq (reads_card hD x) hG),
    lieWord_fuse D hpq R c c' hc (reads_card hD x) hG]
  rfl

/-- After two legs of different components of a diagram without cycles are merged, the word
read from a leg of a third component is unchanged. -/
theorem word_fuse_inr (hD : ¬ D.graph.HasCycle) (h : ¬ D.graph.Linked (Sum.inr p) (Sum.inr q))
    (c : D.L → X) (c' : {l : D.L // l ≠ q} → X) (hc : ∀ l, c' l = c l.1)
    (l : {l : D.L // l ≠ q}) (hp : ¬ D.graph.Linked (Sum.inr l.1) (Sum.inr p))
    (hq : ¬ D.graph.Linked (Sum.inr l.1) (Sum.inr q)) :
    (D.fuse p q hpq).graph.word R c' (Sum.inr l) = D.graph.word R c (Sum.inr l.1) := by
  have hlp : l.1 ≠ p := fun e => hp (e ▸ Linked.refl _ _)
  have key := word_fuse D hpq R hD (not_hasCycle_fuse D hpq hD h) c c' hc (x := Sum.inr l.1)
    fun l' hl' => ⟨fun e => hp (e ▸ linked_of_mem_leaves hl'),
      fun e => hq (e ▸ linked_of_mem_leaves hl')⟩
  rwa [fuseEquiv_inl_inr_of_ne p q hpq l.2 hlp] at key

/-- After two legs `p`, `q` of different components of a diagram without cycles are merged, the
word read from the merged leg is the bracket of the words read from `p` and from `q`. -/
theorem word_fuse_leg (hD : ¬ D.graph.HasCycle) (h : ¬ D.graph.Linked (Sum.inr p) (Sum.inr q))
    (c : D.L → X) (c' : {l : D.L // l ≠ q} → X) (hc : ∀ l, c' l = c l.1) :
    (D.fuse p q hpq).graph.word R c' (Sum.inr ⟨p, hpq⟩) =
      ⁅D.graph.word R c (Sum.inr p), D.graph.word R c (Sum.inr q)⁆ := by
  have hF := not_hasCycle_fuse D hpq hD h
  have e2 : (D.fuse p q hpq).graph.word R c' (Sum.inl (none, 0 + 2)) =
      D.graph.word R c (Sum.inr p) := by
    have key := word_fuse D hpq R hD hF c c' hc (x := Sum.inr p) fun l hl =>
      ⟨fun e => notMem_leaves_inr hD _ _ (e ▸ hl), fun e => h (e ▸ linked_of_mem_leaves hl)⟩
    rwa [fuseEquiv_inl_inr_left] at key
  have e1 : (D.fuse p q hpq).graph.word R c' (Sum.inl (none, 0 + 1)) =
      D.graph.word R c (Sum.inr q) := by
    have key := word_fuse D hpq R hD hF c c' hc (x := Sum.inr q) fun l hl =>
      ⟨fun e => h (e ▸ (linked_of_mem_leaves hl).symm),
        fun e => notMem_leaves_inr hD _ _ (e ▸ hl)⟩
    rwa [fuseEquiv_inl_inr_right] at key
  exact (word_of_pair_eq_inl hF c' (fuse_pair_leg D hpq)).trans (congrArg₂ (⁅·, ·⁆) e2 e1)

/-- A leg that is kept when two legs are merged stays at its site. -/
theorem fuse_site (l : {l : D.L // l ≠ q}) : (D.fuse p q hpq).site l = D.site l.1 :=
  site_eq_of_mem _ (List.mem_filterMap.mpr ⟨l.1, D.mem_legs_site l.1, dif_pos l.2⟩)

/-- Exchanging two legs of one site does not change the sites of the legs. -/
theorem permLegs_swap_site {p q : D.L} (h : D.site p = D.site q) (l : D.L) :
    (D.permLegs (Equiv.swap p q)).site l = D.site l := by
  refine site_eq_of_mem _ (List.mem_map.mpr ⟨Equiv.swap p q l, ?_, Equiv.swap_apply_self p q l⟩)
  by_cases hp : l = p
  · subst hp
    rw [Equiv.swap_apply_left, h]
    exact D.mem_legs_site q
  · by_cases hq : l = q
    · subst hq
      rw [Equiv.swap_apply_right, ← h]
      exact D.mem_legs_site p
    · rw [Equiv.swap_apply_of_ne_of_ne hp hq]
      exact D.mem_legs_site l

end TangleDiagram

end Jacobi

end
