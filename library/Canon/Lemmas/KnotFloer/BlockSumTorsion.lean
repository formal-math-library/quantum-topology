/-
The torsion orders of a knot and of a knot presented by a block sum.
-/
import Canon.Lemmas.Grid.Torsion.BlockNormalForm
import Canon.Lemmas.Grid.Torsion.BlockSumInjective
import Canon.Lemmas.KnotFloer.TorsionDistance

/-!
# The torsion order of a block sum

If a knot is presented by the first diagram of a block sum and another one by the second, the
torsion order of the first knot is at most that of the knot presented by the sum: the homology of
the first diagram injects into that of the sum.

## Main results

* `KnotFloer.torsionOrder_le_of_presentsAt_blockSum`.
-/

open scoped Manifold

namespace KnotFloer

/-- **The torsion order of a summand is at most that of a block sum.** -/
theorem torsionOrder_le_of_presentsAt_blockSum {o k : ℕ}
    {K J S : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {G₁ : Grid.Diagram (o + 1)} {G₂ : Grid.Diagram (k + 1)} (h₁ : G₁.IsBlockLeft)
    (h₂ : G₂.IsBlockRight) {c₁ : Fin (o + 1)} (hK : G₁.PresentsAt ![c₁] K)
    {c₂ : Fin (k + 1)} (hJ : G₂.PresentsAt ![c₂] J) {c : Fin (o + 1 + k)}
    (hS : (Grid.Diagram.blockSum G₁ h₂).PresentsAt ![c] S) :
    torsionOrder K ≤ torsionOrder S := by
  have hknot : ∀ {n : ℕ} {G : Grid.Diagram n} {a : Fin n}
      {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
      G.PresentsAt ![a] L → ∀ i j, G.next.SameCycle i j := by
    intro n G a L h i j
    obtain ⟨u, hu⟩ := h.bijective.2 (G.comp i)
    obtain ⟨u', hu'⟩ := h.bijective.2 (G.comp j)
    exact G.comp_eq_comp_iff.1 (by rw [← hu, ← hu', Subsingleton.elim u u'])
  rw [torsionOrder_eq_of_presentsAt (hK.column 0), torsionOrder_eq_of_presentsAt
    (hS.column (Fin.cast (Nat.add_right_comm o k 1) 0))]
  exact Grid.Diagram.powTorsionOrder_markedMinusHomology_le_blockSum h₁ h₂ (hknot hK) (hknot hJ)

end KnotFloer
