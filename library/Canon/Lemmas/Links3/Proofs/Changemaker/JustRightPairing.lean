/-
The pairing graph of a just right standard basis.
-/
import Canon.Lemmas.Greene.JustRightGraph
import Canon.Lemmas.Links3.Proofs.Changemaker.GappyPairing

/-!
# The graph of a just right standard basis

The proofs record a just right standard basis by the function `low` with the vectors
`-e_j + e_{j-1} + ⋯ + e_{low j}`.  The graph that they attach to it is the pairing graph of these
vectors.

## Main results

* `Published3.Links.JustRightPairing.adj_iff`: the graphs agree.
-/

open Finset Greene

namespace Published3.Links.JustRightPairing

variable {low : ℕ → ℕ} {n : ℕ}

/-- **The pairing graph.**  Two indices are adjacent in the graph of the function `low` exactly when
they are joined in the pairing graph of the vectors `-e_j + e_{j-1} + ⋯ + e_{low j}`. -/
theorem adj_iff (h : ∀ j, 1 ≤ j → j ≤ n → low j < j) (i j : Fin (n + 1)) :
    JustRight.Adj low i j ↔ (pairingGraph (dotProductBilin ℤ ℤ)
      (GappyPairing.supportVector (fun j => Ico (low j) j) n)).Adj i j := by
  have key : ∀ i j : Fin (n + 1),
      JustRight.AdjLt low i j ↔ Gappy.AdjLt (fun j => Ico (low j) j) i j := fun i j =>
    and_congr_right fun hij => by
      rw [Gappy.pairing_Ico (supp := fun j => Ico (low j) j) rfl rfl hij]
      have := h i
      have := i.2
      split_ifs <;> omega
  rw [← GappyPairing.adj_iff fun j _ i hi => (mem_Ico.1 hi).2]
  exact or_congr (key i j) (key j i)

end Published3.Links.JustRightPairing
