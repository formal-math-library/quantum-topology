/-
Equivalent families of circles have nested spans of windings.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.FloerAnalysis.MINUS.Spanned

/-!
# Moves of one family and the span of its circles

The windings of the maps to the circle along the circles of a family span a group, and an isotopy
or a handleslide keeps every circle of the old family in the span of the new one.  So a chain of
moves between two families keeps the span: replacing one circle by an arbitrary disjoint one is
no move.

## Main results

* `FloerTheory.CircleMoves.windingSpan_le_of_isCircleMove`: one move.
* `FloerTheory.CircleMoves.windingSpan_le_of_areEquivalentFamilies`: a chain of moves.
-/

open Set Topology FloerAnalysis

namespace FloerTheory.CircleMoves

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] {d : ℕ} {z : S}
  {γ γ' : Fin d → Circle → S}

/-- A move keeps the circles before it in the span of the circles after it. -/
theorem windingSpan_le_of_isCircleMove (h : IsCircleMove z γ γ') :
    windingSpan (range (range ∘ γ)) ≤ windingSpan (range (range ∘ γ')) := by
  have key : ∀ {δ δ' : Fin d → Circle → S},
      (∀ c : C(Circle, S), IsEmbedding c → range c ∈ range (range ∘ δ) →
        Bruschlinsky.degree c ∈ windingSpan (range (range ∘ δ'))) →
      windingSpan (range (range ∘ δ)) ≤ windingSpan (range (range ∘ δ')) := fun hc =>
    Submodule.span_le.2 fun _ ⟨c, he, hr, hL⟩ => hL ▸ hc c he hr
  rcases h with h | ⟨δ, hs, h⟩
  · exact key fun c he hr => h.degree_mem_windingSpan he hr
  · exact (key fun c he hr => hs.degree_mem_windingSpan he hr).trans
      (key fun c he hr => h.degree_mem_windingSpan he hr)

/-- Equivalent families: the first lies in the span of the second. -/
theorem windingSpan_le_of_areEquivalentFamilies (h : AreEquivalentFamilies z γ γ') :
    windingSpan (range (range ∘ γ)) ≤ windingSpan (range (range ∘ γ')) := by
  induction h with
  | refl => exact le_rfl
  | tail _ hm ih => exact ih.trans (windingSpan_le_of_isCircleMove hm)

end FloerTheory.CircleMoves
