import Canon.Lemmas.Links2.SimplicialPath.Moves
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.Descent

/-!
# Triangle moves of lists of vertices

The proofs move lists of vertices of a graph, given by a relation `R`, across triangles of pairwise
related vertices (`Canon.IsTriangleMove R`, and `Canon.IsTriangleHomotopic R` for the equivalence
relation that they generate). The relation is reflexive and symmetric. Then its cliques are the
simplices of a simplicial complex, and the moves are the official elementary moves of edge paths in
this complex, so that the lists of vertices of two edge paths are triangle homotopic exactly when
the paths are homotopic in its two-skeleton.

## Main results

* `Published2.Links.SimplicialPath.isTriangleMove_iff`
* `Published2.Links.SimplicialPath.isTriangleHomotopic_support_iff`
* `Published2.Links.SimplicialPath.exists_walk_isTriangleHomotopic`: every list of vertices in which
  neighbours are related is triangle homotopic to that of an edge path.
-/

open Relation

namespace Published2.Links.SimplicialPath

open Canon Published2.SimplicialPath

variable {V : Type*} {R : V → V → Prop} (hrefl : ∀ a, R a a)

/-- The clique complex of a reflexive relation: its simplices are the nonempty finite sets of
vertices any two of which are related. -/
def cliqueComplex : AbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, R a b}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht => ⟨ht, fun a ha b hb =>
    hs.2 a (hts ha) b (hts hb)⟩⟩
  singleton_mem v := ⟨⟨v, by simp⟩, by simpa using hrefl v⟩

variable (hsymm : ∀ a b, R a b → R b a)

include hsymm in
/-- For a reflexive and symmetric relation the triangle moves of lists of vertices are the official
elementary moves of edge paths in the clique complex. -/
theorem isTriangleMove_iff (p q : List V) :
    IsTriangleMove R p q ↔ ElementaryMove (cliqueComplex hrefl) p q := by
  classical
  constructor
  · rintro ⟨u, v, ⟨a, rfl, rfl⟩ | ⟨a, b, c, hab, hbc, hac, rfl, rfl⟩⟩
    · exact .repetition u v a
    · have hs : ({a, b, c} : Finset V) ∈ cliqueComplex hrefl := by
        refine ⟨⟨a, by simp⟩, ?_⟩
        simp [hrefl, hab, hbc, hac, hsymm _ _ hab, hsymm _ _ hbc, hsymm _ _ hac]
      exact .triangle u v hs (by simp) (by simp) (by simp)
  · rintro (⟨l, r, v⟩ | ⟨l, r, hs, hu, hv, hw⟩)
    · exact ⟨l, r, .inl ⟨v, rfl, rfl⟩⟩
    · exact ⟨l, r, .inr ⟨_, _, _, hs.2 _ hu _ hv, hs.2 _ hv _ hw, hs.2 _ hu _ hw, rfl, rfl⟩⟩

include hsymm in
/-- For a reflexive and symmetric relation the lists of vertices of two edge paths in the clique
complex with the same ends are triangle homotopic exactly if the paths are homotopic, in the
official sense, in the two-skeleton of the complex. -/
theorem isTriangleHomotopic_support_iff {u v : V}
    (p q : (twoSkeleton (cliqueComplex hrefl)).Walk u v) :
    IsTriangleHomotopic R p.support q.support ↔
      SimpleGraph.WalkHomotopic (twoSkeleton (cliqueComplex hrefl)).cells p q := by
  rw [← eqvGen_support_iff, IsTriangleHomotopic,
    show IsTriangleMove R = ElementaryMove (cliqueComplex hrefl) from
      funext₂ fun p q => propext (isTriangleMove_iff hrefl hsymm p q)]

include hsymm in
/-- Every list of vertices in which neighbours are related is triangle homotopic to the list of
vertices of an edge path in the clique complex, the path without the repetitions. -/
theorem exists_walk_isTriangleHomotopic (u : V) (l : List V) (hl : (u :: l).IsChain R) :
    ∃ (v : V) (p : (twoSkeleton (cliqueComplex hrefl)).Walk u v),
      IsTriangleHomotopic R (u :: l) p.support := by
  classical
  induction l generalizing u with
  | nil => exact ⟨u, .nil, .refl _⟩
  | cons w l ih =>
    rw [List.isChain_cons_cons] at hl
    obtain ⟨v, p, hp⟩ := ih w hl.2
    have hp' := hp.context [u] []
    simp only [List.cons_append, List.nil_append, List.append_nil] at hp'
    by_cases huw : u = w
    · subst huw
      refine ⟨v, p, hp'.trans ?_⟩
      rw [← SimpleGraph.Walk.cons_tail_support p]
      exact .dup [] _ u
    · have hs : ({u, w} : Finset V) ∈ cliqueComplex hrefl :=
        ⟨⟨u, by simp⟩, by simp [hrefl, hl.1, hsymm _ _ hl.1]⟩
      have huw' : (twoSkeleton (cliqueComplex hrefl)).Adj u w := ⟨huw, _, hs, by simp, by simp⟩
      exact ⟨v, .cons huw' p, by rwa [SimpleGraph.Walk.support_cons]⟩

end Published2.Links.SimplicialPath
