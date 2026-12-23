import Canon.Lemmas.Kirby.DualHandles.Squeeze
import Canon.Published2.Hyperbolic.BallTranslation

/-!
# Boosts of the ring

The boosts `Kirby.DualHandles.boost` act on the last two of the coordinates `(u, a, b)`.  Read as
the point `(a, re b, im b)` of `ℝ³`, these are moved by the official hyperbolic translation of the
Poincaré ball by the point `(l, 0, 0)`.
-/

open Kirby.DualHandles

namespace Published2.Links.Boost

/-- The coordinates `a` and `b` as a point of `ℝ³`. -/
def point (c : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[c.1, c.2.re, c.2.im]

/-- **Boosts are hyperbolic translations**: the boost of parameter `l` keeps the coordinate `u` and
moves the point `(a, b)` by the official translation of the Poincaré ball by `(l, 0, 0)`.  This
holds for all real numbers `l` and all points. -/
theorem boost_eq_translation (l : ℝ) (c : ℂ × ℝ × ℂ) :
    (boost l c).1 = c.1 ∧
      point (boost l c).2 = BallTranslation.translation !₂[l, 0, 0] (point c.2) := by
  refine ⟨rfl, ?_⟩
  have h1 : ‖(!₂[l, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = l ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have h2 : ‖point c.2‖ ^ 2 = c.2.1 ^ 2 + ‖c.2.2‖ ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, point, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    ring
  have h3 : inner ℝ !₂[l, 0, 0] (point c.2) = l * c.2.1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, point, mul_comm]
  have h4 : 1 + 2 * (l * c.2.1) + l ^ 2 * (c.2.1 ^ 2 + ‖c.2.2‖ ^ 2) = boostDenom l c := by
    rw [boostDenom]
    ring
  rw [BallTranslation.translation, PoincareBall.moebiusTranslation, h1, h2, h3, h4]
  ext i
  fin_cases i
  · simp [point, boost, div_eq_inv_mul]
    ring
  · simp [point, boost, Complex.smul_re, -Complex.real_smul]
    ring
  · simp [point, boost, Complex.smul_im, -Complex.real_smul]
    ring

end Published2.Links.Boost
