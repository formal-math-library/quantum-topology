import Canon.Lemmas.Links3.Proofs.Knot.LinkingNumber
import Canon.Lemmas.Port.Notions.Knot.LinkingNumber

/-!
# The linking number of `Port`

The linking number `Port.linkingNumber` rounds the integral of Gauss of two disjoint closed curves
of period one.  It is the linking number `Knot.lk` of the same curves run with period `2π`.

## Main results

* `Published3.Links.portLinkingNumber_eq_lk`: the numbers agree, for curves of period one.
* `Published3.Links.lk_eq_portLinkingNumber`: the same, for curves of period `2π`.
-/

noncomputable section

open Real

namespace Published3.Links

/-- The linking number of two disjoint closed curves of period one is the linking number `Knot.lk`
of the same curves run with period `2π`. -/
theorem portLinkingNumber_eq_lk {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : Port.AreDisjointLoops γ δ) :
    Port.linkingNumber h = Knot.lk (fun s => γ ((2 * π)⁻¹ * s)) (fun t => δ ((2 * π)⁻¹ * t)) :=
  linkingNumber_eq_lk ⟨h.contDiff_left, h.contDiff_right, h.periodic_left, h.periodic_right,
    h.apply_ne⟩

/-- The linking number `Knot.lk` of two disjoint closed curves of period `2π` is the linking number
of the same curves run with period one. -/
theorem lk_eq_portLinkingNumber {A B : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : Port.AreDisjointLoops (fun s => A (2 * π * s)) (fun t => B (2 * π * t))) :
    Knot.lk A B = Port.linkingNumber h := by
  have hp : (2 * π) ≠ 0 := by positivity
  simp only [portLinkingNumber_eq_lk, mul_inv_cancel_left₀ hp]

end Published3.Links
