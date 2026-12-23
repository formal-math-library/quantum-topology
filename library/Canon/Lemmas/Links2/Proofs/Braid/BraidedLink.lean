import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Knot.Transverse.BraidAxis
import Canon.Other.Proofs.Lemmas.Braid.BraidedLink

/-!
# Closed braids about the vertical axis

The proofs on links of period one call a link braided, `Canon.Link.IsBraided`, when its projection
along the vertical axis turns anticlockwise about the origin at every time.  These are the closed
braids about the axis, `Knot.Link.IsClosedBraidAboutAxis`, after the change of parameter
`t ↦ 2πt`.

## Main results

* `Published2.Links.Braid.isBraided_toPeriodOne_iff`: for every link of period `2π`.
* `Published2.Links.Braid.isBraided_iff`: for every link of period one.
-/

open scoped Manifold
open Real

namespace Published2.Links.Braid

variable {n : ℕ}

/-- A link of `ℝ³`, run once in the time one, is braided in the sense of the proofs exactly when it
is a closed braid about the vertical axis. -/
theorem isBraided_toPeriodOne_iff (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.toPeriodOne.IsBraided ↔ L.IsClosedBraidAboutAxis := by
  have hc : (0 : ℝ) < 2 * π := by positivity
  have key : ∀ (i : Fin n) (t : ℝ), Canon.Link.planeCross (L.toPeriodOne.shadow i t)
      (deriv (L.toPeriodOne.shadow i) t) = 2 * π * (L i (2 * π * t) 0 * deriv (L i) (2 * π * t) 1 -
        L i (2 * π * t) 1 * deriv (L i) (2 * π * t) 0) := fun i t => by
    have hd : HasDerivAt (L.toPeriodOne.curve i) ((2 * π) • deriv (L i) (2 * π * t)) t := by
      rw [← Knot.Link.deriv_curve_comp_const_mul]
      exact ((L.toPeriodOne.smooth i).differentiable (by simp) t).hasDerivAt
    have h := hasDerivAt_pi.1 ((EuclideanSpace.equiv (Fin 3) ℝ).hasFDerivAt.comp_hasDerivAt t hd)
    rw [(show HasDerivAt (L.toPeriodOne.shadow i) _ t from (h 0).prodMk (h 1)).deriv]
    change L i (2 * π * t) 0 * (2 * π * deriv (L i) (2 * π * t) 1) -
      L i (2 * π * t) 1 * (2 * π * deriv (L i) (2 * π * t) 0) = _
    ring
  constructor
  · intro h i t
    have := h i (t / (2 * π))
    rw [key, mul_div_cancel₀ t hc.ne'] at this
    exact (mul_pos_iff_of_pos_left hc).1 this
  · intro h (i : Fin n) t
    rw [key]
    exact mul_pos hc (h i _)

/-- A link of period one is braided in the sense of the proofs exactly when it is a closed braid
about the vertical axis, run once in the time `2π`. -/
theorem isBraided_iff (M : Canon.Link) :
    M.IsBraided ↔ (Knot.Link.ofPeriodOne M (Equiv.refl _)).IsClosedBraidAboutAxis := by
  rw [← isBraided_toPeriodOne_iff, Knot.Link.toPeriodOne_ofPeriodOne]

end Published2.Links.Braid
