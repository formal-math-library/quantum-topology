/-
Blocks with one letter hold the same strands.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BlockPlaces

/-!
# Blocks with one letter hold the same strands

If the letters of two braids in blocks agree in a step, the strands with the same numbers agree
there and near it.

## Main results

* `KnotContact.Thin.Blocks.eventually_strandAt_eq`
-/

open Filter Set

namespace KnotContact.Thin

/-- **Blocks with one letter hold the same strands**, up to `l` steps away. -/
theorem Blocks.eventually_strandAt_eq (n : ℕ) {M : ℕ} (hM : 0 < M) {d : ℝ}
    (hd : d ∈ Icc (1 / 2) (3 / 2)) (a b : ℝ) (l : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ β β' : Blocks n, β.length = M → β'.length = M →
      ∀ s : ZMod (2 * (M * q)), β.letter q s = β'.letter q s →
      ∀ θ : ℝ, |θ - wideAngle s| ≤ l * Real.pi / (M * q : ℕ) → ∀ i,
        ripple (M * q) a b (β.radius d) (β.strandAt q s i) θ =
          ripple (M * q) a b (β'.radius d) (β'.strandAt q s i) θ ∧
        ripple (M * q) a b (β.height d) (β.strandAt q s i) θ =
          ripple (M * q) a b (β'.height d) (β'.strandAt q s i) θ := by
  filter_upwards [eventually_ge_atTop (6 * (l + 1))] with q hq β β' hβ hβ' s hs θ hθ i
  simp only [ripple, radius, height, turn_strandAt_congr hd hM hβ hβ' hq hs hθ i, and_self]

end KnotContact.Thin
