import Canon.Lemmas.FloerAnalysis.SURG.SurgeryLabel
import Canon.Lemmas.HeegaardFloer.PointModel

/-!
# The generators of the middle classes of a frame

For lifts of the map of a frame that agree in the bands, the surgery label has odd classes and
the class of `C - a - t` of a winding diagram with many
turns consists, in the middle, of the generators with `k = a + baseTurns σ + t ≤ a + b` full
turns over the crossing tuples `σ` of the knot's diagram: the form in which the selected
triangles take their first corner.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.surgeryLabel_add_turns`: changing lifts by whole
  turns shifts the label. -/

open Set Function Module HeegaardFloer

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery

open _root_.FloerAnalysis.Surgery

/-- Lifts that differ by whole turns give labels that differ by the sum of the turns. -/
theorem surgeryLabel_add_turns {S : Type*} [TopologicalSpace S] {d N : ℕ} {c : Fin d → Circle → S}
    {H H' : Fin d → ℝ → ℝ} {k : Fin d → ℤ} (h : ∀ j θ, H' j θ = H j θ + k j * (2 * π))
    (x : SymmetricProductSpace S d) :
    surgeryLabel N c H' x = surgeryLabel N c H x + ∑ j, (k j : ZMod N) := by
  rw [surgeryLabel, surgeryLabel, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [turnLabel, turnLabel, h, add_div, mul_div_assoc, div_self (by positivity), mul_one,
    round_add_intCast, Int.cast_add]

end FurtherProofs.DInvariant.FloerAnalysis.Surgery

end
