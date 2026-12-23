import Canon.Lemmas.Greene.Tight.Bridge
import Canon.Lemmas.Links3.Proofs.Changemaker.IntersectionGraph

/-!
# Abutting indices

Some proofs about changemakers with a tight vector speak of indices, as numbers, whose intervals
abut.  These are the edges of the official intersection graph of the standard basis.

## Main result

* `Published3.Links.AbuttingIndices.abutting_iff`: the abutting indices.
-/

namespace Published3.Links.AbuttingIndices

open Greene Greene.Gappy LinearIntervals IntersectionGraph

variable {n : ℕ} {σ : Fin (n + 1) → ℤ} {M : Greene.LinearModel σ} {m : ℕ} {r : Fin m → ℕ}
  {p : (Σ k, Fin (r k)) → ℕ}

/-- **Abutting indices** are the numbers from `1` to `n` whose vectors are joined in the official
intersection graph of the standard basis. -/
theorem abutting_iff (hp : IsNumbering M.data p) (h : Greene.IsChangemaker σ) {i j : ℕ} :
    Greene.Tight.Abutting M h i j ↔ ∃ (hi : 1 ≤ i ∧ i ≤ n) (hj : 1 ≤ j ∧ j ≤ n),
      ((toOfficial M hp).intersectionGraph fun k : Idx n => h.standard k.2).Adj
        (idx i hi) (idx j hj) := by
  rw [intersectionGraph_toOfficial]
  rfl

end Published3.Links.AbuttingIndices
