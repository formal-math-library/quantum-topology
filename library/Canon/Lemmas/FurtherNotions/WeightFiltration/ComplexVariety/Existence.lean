/-
Complex varieties have hypercoverings with normal crossings at infinity.
-/
import Canon.Lemmas.ComparisonTheorems.DeligneWeights.Refinement

/-!
# Existence of compactified hypercoverings

The common refinement of no hypercoverings at all is a hypercovering.

## Main results

* `FurtherNotions.ComplexVariety.nonempty_compactifiedHypercovering`
-/

namespace FurtherNotions

/-- **Every complex variety has a smooth hypercovering with normal crossings compactifications.** -/
theorem ComplexVariety.nonempty_compactifiedHypercovering {M : Type} [TopologicalSpace M]
    (X : ComplexVariety M) (r : ℕ) : Nonempty (CompactifiedHypercovering X r) := by
  obtain ⟨E, -⟩ := ComparisonTheorems.DeligneWeights.exists_hypercoveringHom
    (Empty.rec : Empty → CompactifiedHypercovering X r)
  exact ⟨E⟩

end FurtherNotions
