import Canon.Bridge.Proofs.Knot.Link
import Canon.Bridge.Proofs.Knot.PlaneSumLink
import Canon.Published3.Knot.Reparametrization

/-!
# Changes of parametrization of links

The change of parametrization of a link of period one is `Canon.Link.reparamComponents`; the
official one, for links of period `2π`, is `Published3.reparametrizedLink`.  Both run every
component through an orientation-preserving diffeomorphism of its own of the parametrizing circle,
given by a lift to the line.  Under the change of parameter `t ↦ 2πt` the lifts correspond, and so
do the links.
-/

noncomputable section

open scoped Manifold ContDiff
open Real

namespace Published3.Links.Reparametrization

/-- The lift `t ↦ 2π h(t / 2π)` of a diffeomorphism of `ℝ / 2πℤ` that belongs to the lift `h` of a
diffeomorphism of `ℝ / ℤ`. -/
def lift (h : Canon.CircleReparam) (t : ℝ) : ℝ := 2 * π * h.toFun ((2 * π)⁻¹ * t)

/-- The lift of period `2π` is smooth. -/
theorem contDiff_lift (h : Canon.CircleReparam) : ContDiff ℝ ∞ (lift h) :=
  contDiff_const.mul (h.smooth.comp (contDiff_const.mul contDiff_id))

/-- The lift of period `2π` has positive derivative. -/
theorem deriv_lift_pos (h : Canon.CircleReparam) (t : ℝ) : 0 < deriv (lift h) t := by
  have hd : deriv (lift h) t = _ := ((h.differentiable _).hasDerivAt.comp t
    ((hasDerivAt_id t).const_mul ((2 * π)⁻¹))).const_mul (2 * π) |>.deriv
  rw [hd]
  exact mul_pos (by positivity) (mul_pos (h.deriv_pos _) (by positivity))

/-- The lift of period `2π` commutes with the translation by `2π`. -/
theorem lift_add_two_pi (h : Canon.CircleReparam) (t : ℝ) :
    lift h (t + 2 * π) = lift h t + 2 * π := by
  have hp : (2 * π) ≠ 0 := by positivity
  simp only [lift, mul_add, inv_mul_cancel₀ hp, h.map_add_one, mul_one]

/-- Every lift of an orientation-preserving diffeomorphism of `ℝ / 2πℤ` comes from exactly one lift
of a diffeomorphism of `ℝ / ℤ`. -/
theorem existsUnique_lift_eq {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hpos : ∀ t, 0 < deriv φ t)
    (hper : ∀ t, φ (t + 2 * π) = φ t + 2 * π) : ∃! h : Canon.CircleReparam, lift h = φ := by
  have hp : (2 * π) ≠ 0 := by positivity
  refine ⟨⟨fun t => (2 * π)⁻¹ * φ (2 * π * t),
    contDiff_const.mul (hφ.comp (contDiff_const.mul contDiff_id)), fun t => ?_, fun t => ?_⟩,
    funext fun t => ?_, fun g hg => ?_⟩
  · have hd : deriv (fun t => (2 * π)⁻¹ * φ (2 * π * t)) t = _ :=
      ((hφ.differentiable (by simp) _).hasDerivAt.comp t
        ((hasDerivAt_id t).const_mul (2 * π))).const_mul ((2 * π)⁻¹) |>.deriv
    rw [hd]
    exact mul_pos (by positivity) (mul_pos (hpos _) (by positivity))
  · simp only [mul_add, mul_one, hper, inv_mul_cancel₀ hp]
  · simp only [lift, mul_inv_cancel_left₀ hp]
  · obtain ⟨f, _, _, _⟩ := g
    congr 1
    funext t
    rw [← hg, lift, inv_mul_cancel_left₀ hp, inv_mul_cancel_left₀ hp]

variable {n : ℕ}

/-- **Change of parametrization of a link.**  Running the components of the form of period one of a
link `L` through the diffeomorphisms `h i` of `ℝ / ℤ` gives the form of period one of the official
change of parametrization of `L` by the corresponding diffeomorphisms of `ℝ / 2πℤ`. -/
theorem reparamComponents_toPeriodOne (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (h : Fin n → Canon.CircleReparam) :
    L.toPeriodOne.reparamComponents h =
      (reparametrizedLink L (fun i => lift (h i)) (fun i => contDiff_lift (h i))
        (fun i => deriv_lift_pos (h i)) fun i => lift_add_two_pi (h i)).toPeriodOne := by
  have hc : ∀ (i : Fin n) (t : ℝ), L i (2 * π * (h i).toFun t) = L i (lift (h i) (2 * π * t)) :=
    fun i t => by rw [lift, inv_mul_cancel_left₀ (by positivity : (2 * π) ≠ 0)]
  unfold Canon.Link.reparamComponents Knot.Link.toPeriodOne
  congr 1
  exact funext fun i => funext fun t => hc i t

end Published3.Links.Reparametrization
