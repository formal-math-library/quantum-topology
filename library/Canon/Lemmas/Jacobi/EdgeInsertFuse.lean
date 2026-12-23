import Canon.Lemmas.Jacobi.EdgeInsert
import Canon.Lemmas.Jacobi.GlueFuse
import Canon.Lemmas.Jacobi.PartSumSTU

/-!
# Inserting a graph into an edge and merging two legs

Merging two legs of a graph at a new trivalent vertex commutes with the insertion of a graph
without legs into an edge. The sum of the insertions over all trivalent vertices and legs
commutes with the merging: the insertions next to the two legs that are merged match the
insertions next to the new vertex and next to the leg that remains.
-/

noncomputable section

namespace Jacobi

open Equiv

namespace Diagram

section general

variable {V₀ V₁ L : Type*} [DecidableEq L] {p q : L} (hpq : p ≠ q)

/-- A graph is the graph `Γ₀` with two legs merged, up to a renaming of the vertices, as soon as
the renaming respects the pairing of the old half-edges and the edge at the new vertex. -/
theorem eq_relabel_fuseGraph (Γ₀ : Diagram V₀ L) (Γ₁ : Diagram V₁ {l : L // l ≠ q})
    (f : Option V₀ ≃ V₁)
    (h1 : ∀ x : HalfEdge V₀ L,
      Γ₁.pair (vertexEquiv _ f (fuseEquiv p q hpq (Sum.inl x)))
        = vertexEquiv _ f (fuseEquiv p q hpq (Sum.inl (Γ₀.pair x))))
    (h2 : Γ₁.pair (Sum.inl (f none, 0)) = Sum.inr ⟨p, hpq⟩) :
    Γ₁ = (Γ₀.fuseGraph p q hpq).relabel f := by
  refine Diagram.ext fun z' => ?_
  obtain ⟨z, rfl⟩ := (vertexEquiv {l : L // l ≠ q} f).surjective z'
  rw [relabel, map_pair_apply]
  rcases fuseEquiv_cases p q hpq z with ⟨x, rfl⟩ | rfl | rfl
  · rw [h1, fuseGraph_pair_emb]
  · rw [fuseGraph_pair_none_zero]
    exact h2
  · rw [fuseGraph_pair_leg]
    exact (Γ₁.pair_eq_iff).mpr h2.symm

end general

section insert

variable {V W L : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq L] {p q : L} (hpq : p ≠ q)

/-- Merging two legs commutes with the insertion of a graph without legs into an edge: the
graph obtained from the insertion by merging the legs `p` and `q` is, up to the names of the
vertices, the insertion into the corresponding edge of the graph with `p` and `q` merged. -/
theorem relabelLegs_connSum_fuseGraph (G : Diagram W Empty) (a : HalfEdge W Empty)
    (Γ : Diagram V L) (h : HalfEdge V L) :
    (connSum G (Γ.fuseGraph p q hpq) a (fuseEquiv p q hpq (Sum.inl h))).relabelLegs
        (Equiv.emptySum Empty {l : L // l ≠ q})
      = (((connSum G Γ a h).relabelLegs (Equiv.emptySum Empty L)).fuseGraph p q hpq).relabel
          (optionSumEquiv W V) := by
  -- the two embeddings of the half-edges of the disjoint union agree
  have hψ : ∀ y : HalfEdge (W ⊕ V) (Empty ⊕ L),
      vertexEquiv _ (optionSumEquiv W V)
          (fuseEquiv p q hpq (Sum.inl (legEquiv (W ⊕ V) (Equiv.emptySum Empty L) y)))
        = legEquiv (W ⊕ Option V) (Equiv.emptySum Empty {l : L // l ≠ q})
          (sumFuseEmb W Empty p q hpq y) := by
    rintro (⟨w | v, i⟩ | (e | l))
    · rfl
    · rfl
    · exact e.elim
    · have h1 := sumFuseEmb_sumEquiv_inr (V₁ := W) (L₁ := Empty) p q hpq
        (Sum.inr l : HalfEdge V L)
      rw [sumEquiv_inr_inr] at h1
      rw [h1]
      by_cases hq : l = q
      · subst hq
        change vertexEquiv _ (optionSumEquiv W V) (fuseEquiv p l hpq (Sum.inl (Sum.inr l))) = _
        rw [fuseEquiv_inl_inr_right, fuseEquiv_inl_inr_right]
        rfl
      · by_cases hp : l = p
        · subst hp
          change vertexEquiv _ (optionSumEquiv W V) (fuseEquiv l q hpq (Sum.inl (Sum.inr l))) = _
          rw [fuseEquiv_inl_inr_left, fuseEquiv_inl_inr_left]
          rfl
        · change vertexEquiv _ (optionSumEquiv W V) (fuseEquiv p q hpq (Sum.inl (Sum.inr l))) = _
          rw [fuseEquiv_inl_inr_of_ne p q hpq hq hp, fuseEquiv_inl_inr_of_ne p q hpq hq hp]
          rfl
  have hinj := sumFuseEmb_injective (V₁ := W) (L₁ := Empty) (V₂ := V) p q hpq
  -- the embedding commutes with the pairings of the two connected sums
  have hpair : ∀ y : HalfEdge (W ⊕ V) (Empty ⊕ L),
      (connSum G (Γ.fuseGraph p q hpq) a (fuseEquiv p q hpq (Sum.inl h))).pair
          (sumFuseEmb W Empty p q hpq y)
        = sumFuseEmb W Empty p q hpq ((connSum G Γ a h).pair y) := by
    intro y
    rw [connSum, connSum, map_pair, map_pair, symm_swap, symm_swap,
      ← sumFuseEmb_sumEquiv_inl (V₂ := V) p q hpq a, ← sumFuseEmb_sumEquiv_inr p q hpq h,
      hinj.swap_apply, sumFuseEmb_pair, hinj.swap_apply]
  refine eq_relabel_fuseGraph hpq _ _ _ (fun x => ?_) ?_
  · obtain ⟨y, rfl⟩ := (legEquiv (W ⊕ V) (Equiv.emptySum Empty L)).surjective x
    rw [hψ, relabelLegs, relabelLegs, map_pair_apply, map_pair_apply, hpair, hψ]
  · have h3 := connSum_pair_inr_of_ne G (Γ.fuseGraph p q hpq) a
      (fuseEquiv p q hpq (Sum.inl h)) (z := Sum.inl (none, 0))
      (by
        rw [← fuseEquiv_inr_zero p q hpq]
        exact fun h' => by simpa using (fuseEquiv p q hpq).injective h')
      (by
        rw [fuseGraph_pair_emb, ← fuseEquiv_inr_zero p q hpq]
        exact fun h' => by simpa using (fuseEquiv p q hpq).injective h')
    rw [fuseGraph_pair_none_zero] at h3
    have h4 := map_pair_apply (legEquiv (W ⊕ Option V) (Equiv.emptySum Empty {l : L // l ≠ q}))
      (connSum G (Γ.fuseGraph p q hpq) a (fuseEquiv p q hpq (Sum.inl h)))
      (sumEquiv W (Option V) Empty {l : L // l ≠ q} (Sum.inr (Sum.inl (none, 0))))
    rw [h3] at h4
    exact h4

end insert

end Diagram

end Jacobi

end
