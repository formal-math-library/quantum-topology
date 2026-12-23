/-
The fat graph with one edge collapsed, in the proofs and in the official sense.
-/
import Canon.Lemmas.Links2.FatGraphMoves.Contract
import Canon.Lemmas.Links2.Proofs.Surface.FatGraph
import Canon.Lemmas.Surface.FatGraph.Contract.Collapse

/-!
# The fat graph with one edge collapsed

In the proofs on mapping classes an edge of a fat graph with two different ends is collapsed when
its first end is not marked.  The result is the official contraction of the edge.

## Main results

* `Published2.Links.FatGraph.exists_collapseEdge_equiv`
-/

open Equiv.Perm

namespace Published2.Links.FatGraph

open FatGraphMove (contract)
open FatGraphMoves (contractMap)
open Surface.FatGraph (SameVertex skipEdge)
open SurfaceFatGraph (toFatGraph)

variable {G : Surface.FatGraph} {e : G.Dart}

/-- An edge that can be collapsed joins two different official vertices. -/
theorem source_ne_target (he : G.IsCollapsibleEdge e) :
    (toFatGraph G).source e ≠ (toFatGraph G).target e :=
  fun h => he.not_loop (Quotient.exact h).symm

/-- The cyclic orders at the vertices after the collapse. -/
theorem skipEdge_eq_joinNext (he : G.IsCollapsibleEdge e) {d : G.Dart} (hd : ¬ G.OnEdge e d) :
    skipEdge G e G.σ d = (toFatGraph G).joinNext e d := by
  have h1 : G.σ (G.τ e) ≠ e := fun h => he.apply_ne _ (.inr rfl) (h.trans (G.τ_τ e).symm)
  have h2 : G.σ e ≠ G.τ e := he.apply_ne _ (.inl rfl)
  rw [skipEdge]
  by_cases h : G.σ d = e
  · rw [if_pos (show G.OnEdge e (G.σ d) from .inl h), h,
      (toFatGraph G).joinNext_apply_of_next_eq hd h]
    by_cases h3 : G.σ (G.τ e) = G.τ e
    · rw [if_pos (show G.OnEdge e _ from .inr h3), h3, G.τ_τ]
      exact (if_pos h3).symm
    · rw [if_neg (show ¬ G.OnEdge e _ from not_or.2 ⟨h1, h3⟩)]
      exact (if_neg h3).symm
  · by_cases h' : G.σ d = G.τ e
    · rw [if_pos (show G.OnEdge e (G.σ d) from .inr h'), h', G.τ_τ,
        (toFatGraph G).joinNext_apply_of_next_eq_reverse hd h']
      by_cases h3 : G.σ e = e
      · rw [if_pos (show G.OnEdge e _ from .inl h3), h3]
        exact (if_pos h3).symm
      · rw [if_neg (show ¬ G.OnEdge e _ from not_or.2 ⟨h3, h2⟩)]
        exact (if_neg h3).symm
    · rw [if_neg (show ¬ G.OnEdge e (G.σ d) from not_or.2 ⟨h, h'⟩),
        (toFatGraph G).joinNext_apply_of_ne hd h h']
      rfl

/-- **The collapses of an edge agree**: up to the names of the vertices the collapsed fat graph is
the official contraction, and its marked vertices are the images of the marked ones under the
official map that contracts the edge. -/
theorem exists_collapseEdge_equiv (he : G.IsCollapsibleEdge e) :
    ∃ ν : Quotient (SameCycle.setoid (G.collapseEdge he).σ) ≃ {x // x ≠ (toFatGraph G).source e},
      let Γ := toFatGraph (G.collapseEdge he)
      let Δ := contract (toFatGraph G) e (source_ne_target he)
      Γ.reverse = Δ.reverse ∧ Γ.next = Δ.next ∧ (∀ i, ν (Γ.target i) = Δ.target i) ∧
        Γ.marked = Δ.marked ∧ ν '' Γ.markedVertices = Δ.markedVertices ∧
        ∀ i, i ∈ (G.collapseEdge he).marked ↔ ∃ d ∈ G.marked,
          (contractMap (toFatGraph G) e (source_ne_target he)).onVertex (Quotient.mk _ d) =
            Δ.target i := by
  have hst := source_ne_target he
  have hn : (toFatGraph (G.collapseEdge he)).next = (contract (toFatGraph G) e hst).next :=
    Equiv.ext fun i => Subtype.ext (skipEdge_eq_joinNext he i.2)
  refine ⟨Equiv.ofBijective (Quotient.lift (contract (toFatGraph G) e hst).target fun i j h => ?_)
    ⟨?_, ?_⟩, rfl, hn, fun _ => rfl, rfl, ?_, fun i => ⟨?_, ?_⟩⟩
  · exact SurfaceFatGraph.target_eq_of_sameCycle _ (hn ▸ h)
  · rintro ⟨i⟩ ⟨j⟩ hij
    refine Quotient.sound (show (toFatGraph (G.collapseEdge he)).next.SameCycle i j from ?_)
    rw [hn]
    exact (contract (toFatGraph G) e _).sameCycle i j hij
  · rintro ⟨x, hx⟩
    by_cases hxe : x = (toFatGraph G).target e
    · by_contra! h
      refine (not_and_or.2 he.exists_other) (((toFatGraph G).forall_ite_target_ne_iff hst).1
        fun i hi hie => h (Quotient.mk _ ⟨i, hi⟩) (Subtype.ext (hie.trans hxe.symm)))
    · obtain ⟨d, rfl⟩ := Quotient.exists_rep x
      refine ⟨Quotient.mk _ ⟨d, ?_⟩, Subtype.ext (if_neg hx)⟩
      rintro (rfl | rfl)
      exacts [hxe rfl, hx rfl]
  · refine (Set.image_empty _).trans (Set.eq_empty_of_forall_notMem ?_).symm
    rintro x (h | ⟨-, h, -⟩) <;> exact h
  · rintro (h | ⟨h, hm⟩)
    · exact ⟨i, h, rfl⟩
    · refine ⟨G.τ e, hm, Subtype.ext ((if_pos rfl).trans ?_)⟩
      have hi : (toFatGraph G).target i.1 = (toFatGraph G).target e := (Quotient.sound h).symm
      exact hi.symm.trans (if_neg (hi ▸ hst.symm)).symm
  · rintro ⟨d, hd, h⟩
    have hm {a b : G.Dart} (h : (toFatGraph G).target a = (toFatGraph G).target b) :
        a ∈ G.marked ↔ b ∈ G.marked := SameVertex.mem_marked (Quotient.exact h)
    simp only [contractMap, contract, Subtype.mk.injEq] at h
    split_ifs at h with h1 h2 h2
    · exact .inl ((hm h2).2 ((hm h1).1 hd))
    · exact .inr ⟨Quotient.exact h, (hm h1).1 hd⟩
    · exact absurd ((hm h).1 hd) he.notMem
    · exact .inl ((hm h).1 hd)

end Published2.Links.FatGraph
