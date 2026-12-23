/-
The legs of a boundary value occur in every graph that has it.
-/
import Canon.Published5.StringNet.Legs

/-!
# The legs of a boundary value occur in its graphs

A graph with a boundary value and the legs of the boundary value coincide near the boundary and
beyond it, in both directions.  So the graph ends where the legs end, and the graph without vertices
has only the boundary value without legs.

## Main results

* `FurtherNotions.StringNet.exists_vertex_eq`: the outer end of a leg is a vertex of the graph.
* `FurtherNotions.StringNet.numVertices_ne_zero`.
-/

open CategoryTheory MonoidalCategory Set BordismPresentation.StringNet Published5.StringNet
open scoped Manifold

namespace FurtherNotions.StringNet

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {V : LegFamily C U}

/-- The end of a leg beyond the boundary is a vertex of every graph with this leg. -/
theorem exists_vertex_eq (G : GraphWithLegs σ U V) {p : (ℝ → S) × C} (hp : p ∈ V.1) :
    ∃ v, G.vertex v ∉ U ∧ (G.vertex v = p.1 0 ∨ G.vertex v = p.1 1) := by
  obtain ⟨K, hK, -, -, -, h⟩ := G.agree
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have hend : V.1[i].1 1 ∉ U ∨ V.1[i].1 0 ∉ U := by
    rcases (V.2.2.2 _ hp).2.2 with ⟨t, ht, -, -, h⟩ | ⟨t, ht, -, -, h⟩
    · exact .inl fun hU => h ⟨ht.2, le_rfl⟩ (subset_closure hU)
    · exact .inr fun hU => h ⟨ht.2, le_rfl⟩ (subset_closure (by simpa using hU))
  have e0 : (strands V.1).vertex (Fin.castAdd _ ⟨i, hi⟩) = V.1[i].1 0 := by
    simp only [strands, Fin.addCases_left]
    rfl
  have e1 : (strands V.1).vertex (Fin.natAdd _ ⟨i, hi⟩) = V.1[i].1 1 := by
    simp only [strands, Fin.addCases_right]
    rfl
  rcases hend with h1 | h1
  · obtain ⟨v, hv, -⟩ := h _ fun hm => h1 (hK (e1 ▸ hm))
    exact ⟨v, by rwa [hv, e1], .inr (hv.trans e1)⟩
  · obtain ⟨v, hv, -⟩ := h _ fun hm => h1 (hK (e0 ▸ hm))
    exact ⟨v, by rwa [hv, e0], .inl (hv.trans e0)⟩

/-- A graph whose boundary value has legs is not the empty graph. -/
theorem numVertices_ne_zero (G : GraphWithLegs σ U V) (hV : V.1 ≠ []) : G.numVertices ≠ 0 :=
  fun h => by
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hV
    obtain ⟨v, -⟩ := exists_vertex_eq G hp
    exact (h ▸ v).elim0

end FurtherNotions.StringNet
