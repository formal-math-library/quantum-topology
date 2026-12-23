import Canon.Lemmas.Cluster.QuantumIntertwiner.Groupoid
import Canon.Published2.QuantumCluster.Polygon

/-!
# The pairs of labels that close a polygon of mutations

For a pair of labels of a feed with a polygon relation, the proofs record a sign, that of the first
two mutations. Officially only the type of the pair is named. Both count the mutations in the same
way.

## Main results

* `Published2.Links.QuantumCluster.isPolygonPair_iff_exists_isGonPair`: the pairs of labels.
* `Published2.Links.QuantumCluster.polygonLength_eq_gonLength`: the number of mutations.
-/

open Cluster QuantumTeichmuller

namespace Published2.Links.QuantumCluster

open Published2.QuantumCluster

/-- **The pairs with a polygon relation** are the ones that have it for some sign. -/
theorem isPolygonPair_iff_exists_isGonPair {I : Type*} [Finite I] (f : RationalFeed I) (p : Fin 4)
    (i j : I) : IsPolygonPair f p i j ↔ ∃ s, IsGonPair f.ε i j p s := by
  classical
  have := Fintype.ofFinite I
  refine ⟨fun ⟨hij, h1, h2⟩ => ?_, fun ⟨s, h⟩ => ⟨h.ne, ?_, ?_⟩⟩
  · rcases eq_or_eq_neg_of_abs_eq h2 with h | h
    · exact ⟨1, isGonPair_of_saturated f hij p h1 (Or.inl rfl) (by rw [h, one_mul])⟩
    · exact ⟨-1, isGonPair_of_saturated f hij p h1 (Or.inr rfl) (by rw [h, neg_one_mul])⟩
  · have h1 := h.fst
    have h2 := h.snd
    have h3 : s * f.ε i j = s * -((p : ℕ) * f.ε j i) := by
      rw [mul_neg, mul_left_comm, h2, h1]
      rcases Nat.eq_zero_or_pos (p : ℕ) with hp | hp
      · simp [hp]
      · rw [min_eq_right (by exact_mod_cast hp)]
        ring
    exact mul_left_cancel₀ (by rcases h.sign with rfl | rfl <;> decide) h3
  · rw [← h.fst, ← abs_of_nonneg (h.fst ▸ Nat.cast_nonneg _ : 0 ≤ s * f.ε i j), abs_mul]
    rcases h.sign with rfl | rfl <;> simp

/-- **The number of mutations** of a polygon relation. -/
theorem polygonLength_eq_gonLength (p : Fin 4) : polygonLength p = gonLength p :=
  (gonLength_eq p).symm

end Published2.Links.QuantumCluster
