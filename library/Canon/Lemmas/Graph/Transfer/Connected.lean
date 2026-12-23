import Canon.Lemmas.Graph.Transfer.Formula
import Canon.Lemmas.Graph.Classed.EndsTutteSum

/-!
# The multigraph of a word without cuts is connected

In the multigraph of a word of letters over a row of sites (`Graph.Transfer.wordEdges`) a new
vertex comes with an edge to the vertex it replaces, unless the letter is a cut
(`Graph.Transfer.Letter.cut`). So the multigraph of a word without cuts is connected, and the
transfer formula `Graph.Transfer.wordValue_top_eq_tutteSum` holds without the power of `c` that
counts the components.

* `Graph.Transfer.edgeListComponents_univ_eq_one`: the multigraph of a word without cuts has one
  component.
* `Graph.Transfer.wordValue_top_eq_tutteSum_of_no_cut`: the value of a word without cuts is the
  Tutte sum of its multigraph.
-/

namespace Graph

namespace Transfer

open Relation

variable {σ ι : Type*}

/-- In a word without cuts that starts with `N` vertices, the sites on vertices below `N`, every
vertex is joined to a vertex below `N` by the edges of the word: for every equivalence relation
that contains the edges, each vertex is related to one below `N`. -/
theorem exists_lt_rel_of_no_cut [DecidableEq σ] {S : ℕ → ℕ → Prop} (hS : Equivalence S) :
    ∀ w : List (Letter σ ι), (∀ i, Letter.cut i ∉ w) → ∀ (N : ℕ) (f : σ → ℕ),
      (∀ s, f s < N) → (∀ e ∈ edgesFrom w N f, S e.1 e.2.1) →
        ∀ v, v < N + newVertices w → ∃ u, u < N ∧ S v u
  | [], _, N, f, _, _, v, hv => ⟨v, by simpa [newVertices] using hv, hS.refl v⟩
  | .edge i j x :: w, hw, N, f, hf, h, v, hv =>
    exists_lt_rel_of_no_cut hS w (fun k hk => hw k (List.mem_cons_of_mem _ hk)) N f hf
      (fun e he => h e (List.mem_cons_of_mem _ he)) v hv
  | .lift i x :: w, hw, N, f, hf, h, v, hv => by
    have hf' : ∀ s, Function.update f i N s < N + 1 := fun s => by
      by_cases hs : s = i
      · rw [hs, Function.update_self]
        exact Nat.lt_succ_self N
      · rw [Function.update_of_ne hs]
        exact Nat.lt_succ_of_lt (hf s)
    obtain ⟨u, hu, hvu⟩ := exists_lt_rel_of_no_cut hS w
      (fun k hk => hw k (List.mem_cons_of_mem _ hk)) (N + 1) (Function.update f i N) hf'
      (fun e he => h e (List.mem_cons_of_mem _ he)) v
      (by rw [newVertices] at hv; omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hlt | rfl
    · exact ⟨u, hlt, hvu⟩
    · exact ⟨f i, hf i, hS.trans hvu (hS.symm (h (f i, u, x) List.mem_cons_self))⟩
  | .cut i :: w, hw, _, _, _, _, _, _ => absurd List.mem_cons_self (hw i)

/-- **The multigraph of a word without cuts is connected**: if `G` is the multigraph with
classes of a word in which no letter is a cut, the edges of `G` leave one component. -/
theorem edgeListComponents_univ_eq_one [DecidableEq σ] {r : ℕ} (w : List (Letter σ (Fin r)))
    (hw : ∀ i, Letter.cut i ∉ w) (G : Classed r) (hn : G.1 = wordVertices w)
    (hG : wordEdges w = G.2.map fun e => ((e.1.1 : ℕ), (e.1.2 : ℕ), e.2)) :
    edgeListComponents G.edges Finset.univ = 1 := by
  have h0 : 0 < G.1 := by
    rw [hn, wordVertices]
    exact Nat.succ_pos _
  rw [edgeListComponents_eq_endsClasses, endsClasses]
  set R : Fin G.1 → Fin G.1 → Prop := fun x y =>
    ∃ e ∈ (Finset.univ : Finset (Fin G.edges.length)), x = G.edges[e].1 ∧ y = G.edges[e].2
  let S : ℕ → ℕ → Prop := fun a b =>
    a = b ∨ ∃ (ha : a < G.1) (hb : b < G.1), EqvGen R ⟨a, ha⟩ ⟨b, hb⟩
  have hS : Equivalence S := by
    refine ⟨fun a => Or.inl rfl, ?_, ?_⟩
    · rintro a b (rfl | ⟨ha, hb, h⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hb, ha, EqvGen.symm _ _ h⟩
    · rintro a b c (rfl | ⟨ha, hb, h⟩) (rfl | ⟨hb', hc, h'⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hb', hc, h'⟩
      · exact Or.inr ⟨ha, hb, h⟩
      · exact Or.inr ⟨ha, hc, EqvGen.trans _ _ _ h h'⟩
  have hedges : ∀ e ∈ edgesFrom w 1 (fun _ => 0), S e.1 e.2.1 := by
    intro e he
    have hmap : e ∈ G.2.map fun e => ((e.1.1 : ℕ), (e.1.2 : ℕ), e.2) := hG ▸ he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 hmap
    have hmem : e'.1 ∈ G.edges := List.mem_map.2 ⟨e', he', rfl⟩
    obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hmem
    refine Or.inr ⟨e'.1.1.isLt, e'.1.2.isLt,
      EqvGen.rel _ _ ⟨⟨k, hk⟩, Finset.mem_univ _, ?_, ?_⟩⟩
    · exact Fin.ext (by rw [Fin.getElem_fin, hke])
    · exact Fin.ext (by rw [Fin.getElem_fin, hke])
  have key : ∀ x : Fin G.1, EqvGen R x ⟨0, h0⟩ := by
    intro x
    obtain ⟨u, hu, hxu⟩ := exists_lt_rel_of_no_cut hS w hw 1 (fun _ => 0)
      (fun _ => Nat.one_pos) hedges x
      (by rw [add_comm, ← wordVertices, ← hn]; exact x.isLt)
    obtain rfl : u = 0 := Nat.lt_one_iff.1 hu
    rcases hxu with h | ⟨_, _, h⟩
    · exact (Fin.ext h : x = ⟨0, h0⟩) ▸ EqvGen.refl _
    · exact h
  have : Unique (Quotient (EqvGen.setoid R)) :=
    { default := Quotient.mk _ ⟨0, h0⟩
      uniq := fun q => by
        induction q using Quotient.inductionOn with
        | _ x => exact Quotient.sound (key x) }
  exact Nat.card_unique

/-- **The transfer formula for a word without cuts.** The value of a word in which no letter is
a cut, on the partition with one block, is the Tutte sum at `(c + 1, d + 1)` of the multigraph
with classes that the word builds, with the pairs of weights of the classes. -/
theorem wordValue_top_eq_tutteSum_of_no_cut {R : Type*} [CommRing R] [Finite σ] [DecidableEq σ]
    [Nonempty σ] {r : ℕ} (c d : R) (wt : Fin r → R × R) (w : List (Letter σ (Fin r)))
    (hw : ∀ i, Letter.cut i ∉ w) (G : Classed r) (hn : G.1 = wordVertices w)
    (hG : wordEdges w = G.2.map fun e => ((e.1.1 : ℕ), (e.1.2 : ℕ), e.2)) :
    wordValue c d wt w ⊤ = tutteSum (c + 1) (d + 1) G.edges (G.weight wt) := by
  rw [wordValue_top_eq_tutteSum c d wt w G hn hG, edgeListComponents_univ_eq_one w hw G hn hG,
    Nat.sub_self, pow_zero, one_mul]

end Transfer

end Graph
