/-
The colourings of the graphs in graph-like vectors are admissible at the vertices.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.GraphLikeTree
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.LoopElements

/-!
# Small colourings with halved sticks on the loops

The coloured graph in the graph-like vector of a small colouring has half the colour of its stick on
each loop.  Its colours satisfy the triangle inequalities and have an even sum at every vertex that
is no coloured point, so that its cables can be joined there.

## Main results

* `FurtherTheorems.GraphLikeBasis.halfStickColouring_admissible`: the colours at a vertex.
* `FurtherTheorems.GraphLikeBasis.halfStickColouring_eq_point`: the colours at the points.
-/

open scoped Manifold ContDiff
open Set Function Skein WRT

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE g : ℕ} {G : StripGraph F nV nE} {loop : Fin g → Fin nE}

/-- The loops of a lollipop tree are different edges with equal ends. -/
theorem IsGraphLikeTree.loops (hG : IsGraphLikeTree G loop) :
    Injective loop ∧ ∀ i b, G.ends (loop i) b = G.ends (loop i) false := by
  rcases hG with h | ⟨rfl, -⟩
  · exact ⟨h.2.2.1, fun i => Bool.forall_bool.2 ⟨rfl, ((h.2.2.2.1 _).2 ⟨i, rfl⟩).symm⟩⟩
  · exact ⟨fun i => i.elim0, fun i => i.elim0⟩

variable {σ : Fin nE → ℕ}

/-- Halving changes only the loops. -/
theorem halfStickColouring_of_ne {e : Fin nE} (he : ∀ i, loop i ≠ e) :
    halfStickColouring G loop σ e = σ e :=
  dif_neg fun ⟨i, hi⟩ => he i hi

/-- A halved loop has half the colour of its stick. -/
theorem halfStickColouring_loop (hl : Injective loop) (i : Fin g) :
    halfStickColouring G loop σ (loop i) = stickColour G loop σ i / 2 := by
  have h : ∃ j, loop j = loop i := ⟨i, rfl⟩
  rw [halfStickColouring, dif_pos h, hl h.choose_spec]

variable (hG : IsGraphLikeTree G loop)
include hG

/-- The other edges at the vertex of a loop are not loops. -/
theorem ne_loop_of_mem_halfEdges {i : Fin g} {h : Fin nE × Bool}
    (hh : h ∈ G.halfEdges (G.ends (loop i) false)) (hne : h.1 ≠ loop i) (j : Fin g) :
    loop j ≠ h.1 := by
  intro hj
  refine ne_of_loops (G := G) (e := loop j) (e' := loop i) (fun he => hne (hj.symm.trans he))
    (hG.loops.2 j) (hG.loops.2 i) ?_
  rw [← hG.loops.2 j h.2, hj]
  exact (Finset.mem_filter.1 hh).2

/-- The halved colours at the vertex of a loop: twice half of the stick, and the stick. -/
theorem sum_halfStickColouring_loop (i : Fin g) :
    ∑ h ∈ G.halfEdges (G.ends (loop i) false), halfStickColouring G loop σ h.1 =
      2 * (stickColour G loop σ i / 2) + stickColour G loop σ i := by
  classical
  have h2 : (G.halfEdges (G.ends (loop i) false)).filter (fun h => h.1 = loop i) =
      {(loop i, false), (loop i, true)} := by
    ext ⟨e, b⟩
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨-, rfl⟩
      cases b <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hG.loops.2 i _⟩, rfl⟩
  rw [← Finset.sum_filter_add_sum_filter_not (G.halfEdges (G.ends (loop i) false))
    (fun h => h.1 = loop i), h2, Finset.sum_pair (by simp), ← two_mul,
    halfStickColouring_loop hG.loops.1]
  exact congrArg _ (Finset.sum_congr rfl fun h hh => halfStickColouring_of_ne
    (ne_loop_of_mem_halfEdges hG (Finset.mem_filter.1 hh).1 (Finset.mem_filter.1 hh).2))

variable {p : ℕ} {point : Fin nV → ℕ} (hσ : σ ∈ lollipopColourings G loop p point)
include hσ

/-- **The halved colours are admissible at the vertices**: each is at most the sum of the others,
and their sum is even. -/
theorem halfStickColouring_admissible {v : Fin nV} (hv : (G.halfEdges v).card ≠ 1) :
    Even (∑ h ∈ G.halfEdges v, halfStickColouring G loop σ h.1) ∧
      ∀ h ∈ G.halfEdges v, 2 * halfStickColouring G loop σ h.1 ≤
        ∑ k ∈ G.halfEdges v, halfStickColouring G loop σ k.1 := by
  classical
  by_cases hj : ∃ j, v = G.ends (loop j) false
  · obtain ⟨j, rfl⟩ := hj
    obtain ⟨c, hc, -, -⟩ := hσ.1 j
    rw [sum_halfStickColouring_loop hG, hc]
    refine ⟨⟨2 * c, by omega⟩, fun h hh => ?_⟩
    by_cases he : h.1 = loop j
    · rw [he, halfStickColouring_loop hG.loops.1, hc]
      omega
    · have h1 : σ h.1 ≤ stickColour G loop σ j :=
        Finset.single_le_sum (f := fun k : Fin nE × Bool => σ k.1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.2 ⟨hh, he⟩)
      rw [halfStickColouring_of_ne (ne_loop_of_mem_halfEdges hG hh he)]
      omega
  · push Not at hj
    have heq : ∀ h ∈ G.halfEdges v, halfStickColouring G loop σ h.1 = σ h.1 := fun h hh =>
      halfStickColouring_of_ne fun i hi => hj i (by
        rw [← (Finset.mem_filter.1 hh).2, ← hi, hG.loops.2])
    have h3 : (G.halfEdges v).card = 3 ∨ G.halfEdges v = ∅ := by
      rcases hG with h | ⟨-, -, -, ⟨-, rfl⟩ | h⟩
      · rcases h.2.2.2.2.1 with ⟨rfl, rfl, -⟩ | ⟨-, h⟩
        · exact absurd (Subsingleton.elim _ _) (hj 0)
        · exact Or.inl ((h v).resolve_right hv)
      · exact Or.inr (Finset.eq_empty_of_isEmpty _)
      · exact Or.inl ((h v).resolve_right hv)
    rcases h3 with h3 | h0
    · obtain ⟨a, b, c, hab, hac, hbc, hS⟩ := Finset.card_eq_three.1 h3
      obtain ⟨-, -, -, t1, t2, t3, he, -⟩ :=
        hσ.2.2 v h3 a (by simp [hS]) b (by simp [hS]) c (by simp [hS]) hab hbc hac.symm
      have hsum : ∑ k ∈ G.halfEdges v, halfStickColouring G loop σ k.1 =
          σ a.1 + σ b.1 + σ c.1 := by
        rw [Finset.sum_congr rfl heq, hS, Finset.sum_insert (by simp [hab, hac]),
          Finset.sum_pair hbc, add_assoc]
      rw [hsum]
      refine ⟨he, fun h hh => ?_⟩
      rw [heq h hh]
      rw [hS, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl <;> omega
    · simp [h0]

/-- At the coloured points the halved colours are those of the points. -/
theorem halfStickColouring_eq_point {h : Fin nE × Bool} (hh : h ∈ G.pointEnds) :
    halfStickColouring G loop σ h.1 = point (G.ends h.1 h.2) := by
  have h1 := (Finset.mem_filter.1 hh).2
  have hm : ∀ {b}, G.ends h.1 b = G.ends h.1 h.2 → (h.1, b) ∈ G.halfEdges (G.ends h.1 h.2) :=
    fun hb => Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩
  rw [halfStickColouring_of_ne fun i hi => ?_, hσ.2.1 _ h1 h (hm rfl)]
  have h2 : ∀ b, (h.1, b) ∈ G.halfEdges (G.ends h.1 h.2) := fun b =>
    hm (by rw [← hi, hG.loops.2, hG.loops.2 i h.2])
  simpa using Finset.card_le_one.1 h1.le _ (h2 false) _ (h2 true)

end FurtherTheorems.GraphLikeBasis
