/-
The pairing graph of a standard basis, given by supports.
-/
import Canon.Lemmas.Greene.Gappy.Graph
import Canon.Published3.Changemaker.PairingGraph
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Pairings of standard vectors given by their supports

The proofs record a standard basis without tight vectors by the supports `supp j ⊆ {0, …, j - 1}` of
its vectors `-e_j + ∑_{i ∈ supp j} e_i`.  Their scalar products and their pairing graph are those of
these integer vectors.

## Main results

* `Published3.Links.GappyPairing.pairing_eq_dotProduct`: the scalar products.
* `Published3.Links.GappyPairing.adj_iff`, `Published3.Links.GappyPairing.adjLt_iff`: the graph.
-/

open Finset Greene.Gappy

namespace Published3.Links.GappyPairing

variable {supp : ℕ → Finset ℕ} {n : ℕ}

/-- The vector `-e_j + ∑_{i ∈ supp j} e_i` of the integer lattice of rank `n + 1`. -/
def supportVector (supp : ℕ → Finset ℕ) (n : ℕ) (j : Fin (n + 1)) : Fin (n + 1) → ℤ :=
  fun i => (if (i : ℕ) ∈ supp j then 1 else 0) - if i = j then 1 else 0

/-- **The scalar product** of two standard vectors. -/
theorem pairing_eq_dotProduct (h : ∀ j ≤ n, ∀ i ∈ supp j, i < j) {i j : Fin (n + 1)} (hij : i < j) :
    pairing supp i j = supportVector supp n i ⬝ᵥ supportVector supp n j := by
  have hlt : ∀ k : Fin (n + 1), ∀ l ∈ supp k, l < k := fun k => h k (Nat.lt_succ_iff.1 k.2)
  have hcard : ((supp i ∩ supp j).card : ℤ) =
      ∑ l : Fin (n + 1), if (l : ℕ) ∈ supp i ∩ supp j then 1 else 0 := by
    rw [sum_boole, Nat.cast_inj, ← card_map Fin.valEmbedding]
    refine congrArg card (ext fun l => ⟨fun hl => mem_map.2 ?_, fun hl => ?_⟩)
    · exact ⟨⟨l, (hlt i l (mem_of_mem_inter_left hl)).trans i.2⟩, by simpa using hl, rfl⟩
    · obtain ⟨m, hm, rfl⟩ := mem_map.1 hl
      exact (mem_filter.1 hm).2
  have hji : (j : ℕ) ∉ supp i := fun hj => absurd (hlt i j hj) (by simpa using hij.le)
  have hsum : supportVector supp n i ⬝ᵥ supportVector supp n j =
      ∑ l : Fin (n + 1), ((if (l : ℕ) ∈ supp i ∩ supp j then 1 else 0) -
        (if l = i then if (l : ℕ) ∈ supp j then 1 else 0 else 0) -
          if l = j then if (l : ℕ) ∈ supp i then 1 else 0 else 0 : ℤ) := by
    refine sum_congr rfl fun l _ => ?_
    simp only [supportVector, mem_inter]
    by_cases h1 : l = i
    · subst h1
      have hl : (l : ℕ) ∉ supp l := fun hl => lt_irrefl _ (hlt l l hl)
      by_cases h4 : (l : ℕ) ∈ supp j <;> simp [hij.ne, hl, h4]
    · by_cases h2 : l = j
      · subst h2
        simp [h1, hji]
      · by_cases h3 : (l : ℕ) ∈ supp i <;> by_cases h4 : (l : ℕ) ∈ supp j <;> simp [*]
  rw [hsum, sum_sub_distrib, sum_sub_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_univ i),
    if_pos (mem_univ j), if_neg hji, sub_zero, pairing, hcard]

/-- **The pairing graph.** Two indices are adjacent in the graph of the supports exactly when they
are joined in the pairing graph of the standard vectors. -/
theorem adj_iff (h : ∀ j ≤ n, ∀ i ∈ supp j, i < j) (i j : Fin (n + 1)) :
    Adj supp i j ↔ (pairingGraph (dotProductBilin ℤ ℤ) (supportVector supp n)).Adj i j := by
  have key : ∀ i j : Fin (n + 1), i < j → (Adj supp i j ↔
      (pairingGraph (dotProductBilin ℤ ℤ) (supportVector supp n)).Adj i j) := fun i j hij => by
    rw [adj_iff_of_lt (Fin.lt_def.1 hij), pairing_eq_dotProduct h hij, pairingGraph,
      SimpleGraph.fromRel_adj]
    simp [hij.ne, dotProduct_comm (supportVector supp n j)]
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact key i j hij
  · exact ⟨fun h => absurd rfl h.ne, fun h => absurd rfl h.ne⟩
  · exact ⟨fun h => ((key j i hij).1 h.symm).symm, fun h => ((key j i hij).2 h.symm).symm⟩

/-- **The ordered adjacency**: the first index is the smaller one. -/
theorem adjLt_iff (h : ∀ j ≤ n, ∀ i ∈ supp j, i < j) (i j : Fin (n + 1)) :
    AdjLt supp i j ↔
      i < j ∧ (pairingGraph (dotProductBilin ℤ ℤ) (supportVector supp n)).Adj i j := by
  rw [← adj_iff h]
  exact and_congr_right fun hij => (adj_iff_of_lt hij).symm

end Published3.Links.GappyPairing
