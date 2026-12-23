/-
The positive eigenvector of a finite connected pointed graph.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.PerronFrobenius
import Canon.PrincipalGraph.Dynkin

/-!
# The positive eigenvector of a finite connected pointed graph

The theorem of Perron and Frobenius for the adjacency matrix of a finite connected graph: exactly
one vector with positive entries, and with the entry `1` at the base vertex, is an eigenvector
(`PointedGraph.existsUnique_pos_eigenvector`).
-/

open Matrix

namespace PointedGraph

variable {V : Type*} [Fintype V] {G : PointedGraph V}

/-- **The theorem of Perron and Frobenius for a finite connected pointed graph**: exactly one
eigenvector of the adjacency matrix has positive entries and the entry `1` at the base vertex. -/
theorem existsUnique_pos_eigenvector (hG : G.IsConnected) :
    ∃! d : V → ℝ, (∀ v, 0 < d v) ∧ d G.base = 1 ∧
      ∃ δ : ℝ, ∀ v, ∑ w, (G.adj v w : ℝ) * d w = δ * d v := by
  have : Nonempty V := ⟨G.base⟩
  have hA : ∀ i j, 0 ≤ Matrix.of (fun v w => (G.adj v w : ℝ)) i j := fun i j => Nat.cast_nonneg _
  have hconn : ∀ i j, Relation.ReflTransGen
      (fun a b => 0 < Matrix.of (fun v w => (G.adj v w : ℝ)) a b) i j := fun i j => by
    refine Relation.ReflTransGen.mono (fun a b h => ?_) i j
      (((SimpleGraph.fromRel fun v w => G.adj v w ≠ 0).reachable_iff_reflTransGen i j).mp
        (hG.preconnected i j))
    have h' : G.adj a b ≠ 0 := h.2.elim id fun h => by rwa [G.adj_comm a b]
    simpa using Nat.pos_of_ne_zero h'
  obtain ⟨δ, d, hd, h⟩ := PlanarEmbedding.exists_pos_eigenvector_of_connected hA hconn
  have h0 := hd G.base
  refine ⟨(d G.base)⁻¹ • d, ⟨fun v => mul_pos (inv_pos.2 h0) (hd v), inv_mul_cancel₀ h0.ne', δ,
    fun v => ?_⟩, ?_⟩
  · have hv : ∑ w, (G.adj v w : ℝ) * d w = δ * d v := congrFun h v
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ (d G.base)⁻¹, ← Finset.mul_sum, hv]
  · rintro d' ⟨hd', h1, δ', h'⟩
    obtain ⟨-, c, -, rfl⟩ := PlanarEmbedding.pos_eigenvector_unique_of_connected hA hconn hd h hd'
      (funext h')
    rw [eq_inv_of_mul_eq_one_left (show c * d G.base = 1 from h1)]

end PointedGraph
