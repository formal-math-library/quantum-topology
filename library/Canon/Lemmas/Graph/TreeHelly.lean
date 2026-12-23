import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# The Helly property of subtrees of a finite tree

Sets of vertices of a finite tree that induce connected subgraphs and meet two by two have a
common vertex.  This is the fact behind the lower bounds for the width of a tree decomposition:
every clique of a graph lies in one bag.  The file also records which sets of vertices of a star
and of a complete graph induce connected subgraphs.
-/

namespace SimpleGraph

universe u

variable {κ : Type*}

/-- Sets of vertices of a finite tree that induce connected subgraphs and meet two by two have a
common vertex, by induction on the number of vertices of the tree (a leaf is removed). -/
theorem IsTree.exists_forall_mem_of_pairwise_inter {ι : Type u} [Finite ι] {T : SimpleGraph ι}
    (hT : T.IsTree) (S : κ → Set ι) (hpair : ∀ k l, (S k ∩ S l).Nonempty)
    (hconn : ∀ k, (T.induce (S k)).Preconnected) : ∃ i, ∀ k, i ∈ S k := by
  classical
  induction hn : Nat.card ι using Nat.strong_induction_on generalizing ι with
  | _ n ih =>
    have := Fintype.ofFinite ι
    by_cases hnt : Nontrivial ι
    · obtain ⟨ℓ, hℓ⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨p, hp, hpu⟩ := degree_eq_one_iff_existsUnique_adj.mp hℓ
      by_cases hA : ∃ k, S k ⊆ {ℓ}
      · obtain ⟨k, hk⟩ := hA
        refine ⟨ℓ, fun l => ?_⟩
        obtain ⟨x, hxk, hxl⟩ := hpair k l
        have hx : x = ℓ := hk hxk
        exact hx ▸ hxl
      · have hA' : ∀ k, ∃ x ∈ S k, x ≠ ℓ := by
          intro k
          by_contra hk
          exact hA ⟨k, fun x hx => by_contra fun hxl => hk ⟨x, hx, hxl⟩⟩
        have key : ∀ k, ℓ ∈ S k → p ∈ S k := by
          intro k hℓk
          obtain ⟨x, hxk, hxl⟩ := hA' k
          obtain ⟨w⟩ := hconn k ⟨ℓ, hℓk⟩ ⟨x, hxk⟩
          have hnil : ¬ w.Nil := Walk.not_nil_of_ne fun h => hxl (congrArg Subtype.val h).symm
          have hadj : T.Adj ℓ w.snd := w.adj_snd hnil
          have hsnd : (w.snd : ι) = p := hpu _ hadj
          exact hsnd ▸ w.snd.2
        have hpℓ : p ≠ ℓ := fun h => (T.loopless.irrefl ℓ) (h ▸ hp)
        have hT' : (T.induce {ℓ}ᶜ).IsTree :=
          ⟨hT.1.induce_compl_singleton_of_degree_eq_one hℓ, hT.2.induce _⟩
        have hcard : Nat.card ↥({ℓ}ᶜ : Set ι) < n := by
          subst hn
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_subtype_lt (x := ℓ) (by simp)
        have hpair' : ∀ k l, (((↑) : ↥({ℓ}ᶜ : Set ι) → ι) ⁻¹' S k ∩ (↑) ⁻¹' S l).Nonempty := by
          intro k l
          obtain ⟨x, hxk, hxl⟩ := hpair k l
          by_cases hx : x = ℓ
          · subst hx
            exact ⟨⟨p, hpℓ⟩, key k hxk, key l hxl⟩
          · exact ⟨⟨x, hx⟩, hxk, hxl⟩
        have hconn' : ∀ k, ((T.induce {ℓ}ᶜ).induce
            (((↑) : ↥({ℓ}ᶜ : Set ι) → ι) ⁻¹' S k)).Preconnected := by
          intro k
          have h1 : ((T.induce (S k)).induce {i : ↥(S k) | (i : ι) ≠ ℓ}).Preconnected := by
            refine (hconn k).induce_of_degree_eq_one fun v hv => ?_
            have hv' : (v : ι) = ℓ := by simpa using hv
            intro a ha b hb
            have ha' : T.Adj ℓ a := hv' ▸ ha
            have hb' : T.Adj ℓ b := hv' ▸ hb
            exact Subtype.ext ((hpu _ ha').trans (hpu _ hb').symm)
          let f : ((T.induce (S k)).induce {i : ↥(S k) | (i : ι) ≠ ℓ}) →g
              ((T.induce {ℓ}ᶜ).induce (((↑) : ↥({ℓ}ᶜ : Set ι) → ι) ⁻¹' S k)) :=
            ⟨fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩, fun h => h⟩
          refine h1.map f ?_
          rintro ⟨⟨x, hx⟩, hxk⟩
          exact ⟨⟨⟨x, hxk⟩, hx⟩, rfl⟩
        obtain ⟨i, hi⟩ := ih _ hcard hT' _ hpair' hconn' rfl
        exact ⟨i, hi⟩
    · rw [not_nontrivial_iff_subsingleton] at hnt
      obtain ⟨i⟩ := hT.1.nonempty
      refine ⟨i, fun k => ?_⟩
      obtain ⟨x, hxk, -⟩ := hpair k k
      exact Subsingleton.elim x i ▸ hxk

/-- A set of vertices of a star that contains the centre, or has at most one member, induces a
connected subgraph. -/
theorem preconnected_induce_starGraph {V : Type*} {r : V} {s : Set V}
    (h : r ∈ s ∨ s.Subsingleton) : ((starGraph r).induce s).Preconnected := by
  rcases h with hr | hs
  · have h : ∀ x : s, ((starGraph r).induce s).Reachable ⟨r, hr⟩ x := by
      intro x
      by_cases hx : (x : V) = r
      · have hx' : x = ⟨r, hr⟩ := Subtype.ext hx
        rw [hx']
      · have hadj : ((starGraph r).induce s).Adj ⟨r, hr⟩ x :=
          starGraph_center_adj fun h => hx h.symm
        exact hadj.reachable
    exact fun x y => (h x).symm.trans (h y)
  · intro x y
    rw [Subtype.ext (hs x.2 y.2)]

/-- Every set of vertices of a complete graph induces a connected subgraph. -/
theorem preconnected_induce_top {V : Type*} (s : Set V) :
    ((⊤ : SimpleGraph V).induce s).Preconnected := by
  intro x y
  by_cases h : x = y
  · rw [h]
  · have hadj : ((⊤ : SimpleGraph V).induce s).Adj x y := fun h' => h (Subtype.ext h')
    exact hadj.reachable

end SimpleGraph
