import Canon.Other.Proofs.QuantumInvariant.TuraevViro.Admissible
import Canon.Topology.ThreeManifold.TuraevViro.AdmissibleTriple

/-!
# Admissible triples of integer colours

The admissible triples of colours at a level `r` are defined twice: `Canon.IsAdmissibleTriple`
bounds the colours by the truncated difference `r - 2`, and `TuraevViro.IsAdmissibleTriple` writes
the same bounds without subtraction.  The two agree at every level `r ≥ 2`, and at no other level.

## Main results

* `Published.Links.TuraevViro.isAdmissibleTriple_iff`: the agreement at the levels `r ≥ 2`.
* `Published.Links.TuraevViro.forall_isAdmissibleTriple_iff`: these are the only such levels.
-/

namespace Published.Links.TuraevViro

/-- **Admissible triples agree.** At every level `r ≥ 2`, so at all the levels `r ≥ 3` of the state
sums, a triple of natural numbers satisfies `Canon.IsAdmissibleTriple` exactly when it satisfies
`TuraevViro.IsAdmissibleTriple`. -/
theorem isAdmissibleTriple_iff {r : ℕ} (hr : 2 ≤ r) (i j k : ℕ) :
    Canon.IsAdmissibleTriple r i j k ↔ TuraevViro.IsAdmissibleTriple r i j k := by
  simp only [Canon.IsAdmissibleTriple, TuraevViro.IsAdmissibleTriple, Nat.even_iff]
  omega

/-- Below the level `2` the truncated bounds of `Canon.IsAdmissibleTriple` still admit the triple
`(0, 0, 0)` and nothing else, while `TuraevViro.IsAdmissibleTriple` admits no triple. -/
theorem isAdmissibleTriple_of_lt_two {r : ℕ} (hr : r < 2) (i j k : ℕ) :
    (Canon.IsAdmissibleTriple r i j k ↔ i = 0 ∧ j = 0 ∧ k = 0) ∧
      ¬ TuraevViro.IsAdmissibleTriple r i j k := by
  simp only [Canon.IsAdmissibleTriple, TuraevViro.IsAdmissibleTriple, Nat.even_iff]
  omega

/-- `Canon.IsAdmissibleTriple` and `TuraevViro.IsAdmissibleTriple` have the same admissible triples
at the level `r` exactly when `r ≥ 2`. -/
theorem forall_isAdmissibleTriple_iff (r : ℕ) :
    (∀ i j k, Canon.IsAdmissibleTriple r i j k ↔ TuraevViro.IsAdmissibleTriple r i j k) ↔
      2 ≤ r := by
  refine ⟨fun h => ?_, fun hr => isAdmissibleTriple_iff hr⟩
  by_contra hr
  obtain ⟨h₁, h₂⟩ := isAdmissibleTriple_of_lt_two (not_le.mp hr) 0 0 0
  exact h₂ ((h 0 0 0).mp (h₁.mpr ⟨rfl, rfl, rfl⟩))

end Published.Links.TuraevViro
