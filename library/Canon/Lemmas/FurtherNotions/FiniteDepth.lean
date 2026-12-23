/-
Finite depth of a subfactor planar algebra as finiteness of its principal graph.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.GraphVertices
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Finite depth is finiteness of the principal graph

The ideal of the last Jones projection is the whole of `P (+, n + 1)` exactly when the principal
graph has no vertex of depth `n + 1`. So a subfactor planar algebra has finite depth exactly when
its principal graph has finitely many vertices and edges. The depth of a vertex is its distance
from the distinguished vertex, so this is also the case exactly when these distances are bounded.

## Main results

* `FurtherNotions.FiniteDepth.hasFiniteDepth_iff_finite_principalGraph`: finite depth is finiteness of
  the principal graph.
* `FurtherNotions.FiniteDepth.hasFiniteDepth_iff_bounded_dist`: finite depth is boundedness of the
  distances from the distinguished vertex.
-/

namespace FurtherNotions.FiniteDepth

open ShadedPlanar ShadedPlanar.Operations PlanarEmbedding

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
variable {O : Operations P} {δ : ℝ}

/-- The ideal of the last Jones projection is the whole space exactly when the principal graph has
no vertex of that depth. -/
theorem basicIdeal_eq_top_iff (h : IsSubfactor O δ) (n : ℕ) :
    O.basicIdeal n = ⊤ ↔ IsEmpty (O.Vertex n) := by
  refine ⟨fun htop => ⟨fun a => (Quot.out a).2.2 (htop.ge Submodule.mem_top)⟩, fun hemp => ?_⟩
  obtain ⟨m, e, he, -, hsum⟩ := (SubfactorCalculus.EndBox.isPosTrace
    (K := subfactorCalculus h) n).exists_decomposition (IsStarProjection.one _)
  have hmem : ∀ i, (boxEquiv h n).symm (e i) ∈ O.basicIdeal n := fun i => by
    by_contra hi
    exact hemp.false (Quot.mk _ ⟨(boxEquiv h n).symm (e i),
      (PlanarEmbedding.isMinimalProjection_iff h _).2 (by simpa using (he i).1), hi⟩)
  have hunit : O.unit false n ∈ O.basicIdeal n := by
    rw [show O.unit false n = ∑ i, (boxEquiv h n).symm (e i) from
      (boxEquiv h n).injective (by simp [boxEquiv_unit, hsum])]
    exact Submodule.sum_mem _ fun i _ => hmem i
  refine Submodule.eq_top_iff'.2 fun z => ?_
  have hz : O.mul z (O.unit false n) = z :=
    (boxEquiv h n).injective (by rw [boxEquiv_mul, boxEquiv_unit, mul_one])
  exact hz ▸ (mul_mem_basicIdeal h (y := z) hunit).1

/-- The depth of a vertex of the principal graph is its distance from the distinguished vertex. -/
theorem dist_eq_depth (h : IsSubfactor O δ) (v : O.GraphVertex) :
    (O.principalGraph h).1.simpleGraph.dist (O.principalGraph h).2 v = v.1 := by
  have hconn : (O.principalGraph h).1.simpleGraph.Connected :=
    connected_principalGraph (graphVertexSystem h) (graphVertexSystem_rep h)
  apply le_antisymm
  · obtain ⟨n, b⟩ := v
    induction n with
    | zero =>
      rw [show (⟨0, b⟩ : O.GraphVertex) = (O.principalGraph h).2 from
        congrArg (Sigma.mk 0) ((graphVertexSystem h).root_eq _ _), SimpleGraph.dist_self]
      exact Nat.zero_le _
    | succ n ih =>
      obtain ⟨a, ha⟩ := (graphVertexSystem h).exists_count_ne_zero b
      have hadj : (O.principalGraph h).1.simpleGraph.Adj ⟨n, a⟩ ⟨n + 1, b⟩ := by
        rwa [← adj_succ h a b] at ha
      exact (hconn.dist_triangle (v := ⟨n, a⟩)).trans
        (add_le_add (ih a) (SimpleGraph.dist_eq_one_iff_adj.2 hadj).le)
  · obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist (O.principalGraph h).2 v
    have key : ∀ {x y : O.GraphVertex} (p : (O.principalGraph h).1.simpleGraph.Walk x y),
        y.1 ≤ x.1 + p.length := by
      intro x y p
      induction p with
      | nil => exact le_rfl
      | @cons x z y hxz p ih =>
        have hz : z.1 ≤ x.1 + 1 := by
          by_contra hlt
          have h1 : O.upEdges x z = 0 := by
            by_contra hne
            have := O.upEdges_ne_zero hne
            omega
          have h2 : O.upEdges z x = 0 := by
            by_contra hne
            have := O.upEdges_ne_zero hne
            omega
          exact hxz (show O.upEdges x z + O.upEdges z x = 0 by rw [h1, h2])
        rw [SimpleGraph.Walk.length_cons]
        omega
    rw [← hw]
    exact (key w).trans_eq (Nat.zero_add _)

/-- A subfactor planar algebra has finite depth exactly when its principal graph has finitely many
vertices. -/
theorem hasFiniteDepth_iff_finite_vertices (h : IsSubfactor O δ) :
    O.HasFiniteDepth ↔ Finite O.GraphVertex := by
  refine ⟨fun hd => ?_, fun _ => ?_⟩
  · obtain ⟨k, hk⟩ := exists_through_eq_gr h hd
    exact (graphVertexSystem h).finite_vertices hk
  · obtain ⟨N, hN⟩ := (Set.finite_range fun v : O.GraphVertex => v.1).bddAbove
    exact ⟨N, (basicIdeal_eq_top_iff h _).2
      ⟨fun a => absurd (hN ⟨⟨N + 1, a⟩, rfl⟩) (Nat.not_succ_le_self N)⟩⟩

/-- A subfactor planar algebra has finite depth exactly when its principal graph is finite: it has
finitely many vertices and finitely many edges. -/
theorem hasFiniteDepth_iff_finite_principalGraph (h : IsSubfactor O δ) :
    O.HasFiniteDepth ↔ Finite O.GraphVertex ∧ Finite (O.principalGraph h).1.Dart := by
  rw [hasFiniteDepth_iff_finite_vertices h]
  refine ⟨fun hfin => ⟨hfin, ?_⟩, And.left⟩
  exact Finite.of_injective
    (fun d : (O.principalGraph h).1.Dart =>
      (⟨d.src, d.dst, d.index⟩ : Σ v w, Fin ((O.principalGraph h).1.adj v w)))
    fun ⟨v, w, i⟩ ⟨v', w', i'⟩ e => by cases e; rfl

/-- A subfactor planar algebra has finite depth exactly when the distances of the vertices of its
principal graph from the distinguished vertex are bounded. -/
theorem hasFiniteDepth_iff_bounded_dist (h : IsSubfactor O δ) :
    O.HasFiniteDepth ↔ ∃ N, ∀ v : O.GraphVertex,
      (O.principalGraph h).1.simpleGraph.dist (O.principalGraph h).2 v ≤ N := by
  simp only [dist_eq_depth]
  refine ⟨fun hd => ?_, fun ⟨N, hN⟩ => ⟨N, (basicIdeal_eq_top_iff h _).2
    ⟨fun a => absurd (hN ⟨N + 1, a⟩) (Nat.not_succ_le_self N)⟩⟩⟩
  have := (hasFiniteDepth_iff_finite_vertices h).1 hd
  obtain ⟨N, hN⟩ := (Set.finite_range fun v : O.GraphVertex => v.1).bddAbove
  exact ⟨N, fun v => hN ⟨v, rfl⟩⟩

end FurtherNotions.FiniteDepth
