import Canon.Lemmas.Greene.PairingConnected
import Canon.Published3.Changemaker.PairingGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Connection of standard vectors by their pairings

The proofs join the standard vectors of index at most `m` of a changemaker by chains of pairings
other than zero. The steps of these chains are the edges of the official pairing graph of these
vectors, and any two of the vectors are joined exactly if this graph is connected.
-/

namespace Published3.Links.PairingConnected

open Greene Greene.IsChangemaker

variable {n : ℕ} (σ : Fin (n + 1) → ℤ) (m : ℕ)

/-- **The steps** are the edges of the pairing graph. -/
theorem adj_iff (i j : {i : Idx n // ((i : Fin (n + 1)) : ℕ) ≤ m}) :
    (pairingGraph (dotProductBilin ℤ ℤ) fun i : {i : Idx n // ((i : Fin (n + 1)) : ℕ) ≤ m} =>
      standardVector σ i.1).Adj i j ↔ PairStep σ m i.1 j.1 := by
  rw [pairingGraph, SimpleGraph.fromRel_adj]
  simp only [dotProductBilin_apply_apply, dotProduct_comm (standardVector σ j.1), or_self]
  exact ⟨fun h => ⟨h.2, fun e => h.1 (Subtype.ext e), i.2, j.2⟩,
    fun h => ⟨fun e => h.2.1 (congrArg _ e), h.1⟩⟩

/-- **Connectedness**: any two of the indices are joined exactly if the pairing graph of the
standard vectors is connected. -/
theorem preconnected_iff :
    (pairingGraph (dotProductBilin ℤ ℤ) fun i : {i : Idx n // ((i : Fin (n + 1)) : ℕ) ≤ m} =>
      standardVector σ i.1).Preconnected ↔ IsChangemaker.PairingConnected σ m := by
  constructor
  · intro h i j hi hj
    refine ((SimpleGraph.reachable_iff_reflTransGen _ _).1 (h ⟨i, hi⟩ ⟨j, hj⟩)).lift Subtype.val
      fun a b hab => (adj_iff σ m a b).1 hab
  · rintro h ⟨i, hi⟩ ⟨j, hj⟩
    have key : ∀ l, PairReach σ m i l → ∀ hl : ((l : Fin (n + 1)) : ℕ) ≤ m,
        (pairingGraph (dotProductBilin ℤ ℤ) fun i : {i : Idx n // ((i : Fin (n + 1)) : ℕ) ≤ m} =>
          standardVector σ i.1).Reachable ⟨i, hi⟩ ⟨l, hl⟩ := by
      intro l hl
      induction hl with
      | refl => exact fun _ => .refl _
      | @tail a b _ hab ih =>
        exact fun hb => (ih hab.2.2.1).trans ((adj_iff σ m ⟨a, hab.2.2.1⟩ ⟨b, hb⟩).2 hab).reachable
    exact key j (h i j hi hj) hj

end Published3.Links.PairingConnected
