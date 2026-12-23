/-
The Jones polynomial and the symmetrised Alexander polynomial of a link diagram at `t = -1`.
-/
import Canon.Lemmas.LinkPoly.ConwayDescent
import Canon.Lemmas.LinkPoly.JonesNegOne
import Canon.LinkPoly.SymmetrizedAlexander

/-!
# The Jones and Alexander polynomials at `t = -1`

At a square root `x` of `-1`, standing for `t ^ (1 / 2)`, the Jones polynomial of a link is the
value of its Conway polynomial at `z = -2 x` (`LinkPoly.jonesAt_eq_eval₂_of_sq_eq_neg_one`), and
`-2 x = x⁻¹ - x` is the value of `t ^ (1 / 2) - t ^ (-1 / 2)` at the other square root `x⁻¹` of
`-1`.  So the Jones polynomial at `x` is the symmetrised Alexander polynomial at `x⁻¹`; over the
complex numbers `x⁻¹` is the conjugate of `x`, and the two values at `x` have the same absolute
value.

## Main results

* `LinkPoly.eval₂_jones_eq_eval₂_inv_symmetrizedAlexander`: the Jones polynomial of a diagram at
  `t ^ (1 / 2) = x` is its symmetrised Alexander polynomial at `t ^ (1 / 2) = x⁻¹`.
* `LinkPoly.norm_eval₂_symmetrizedAlexander_eq_norm_eval₂_jones`: over the complex numbers the
  two polynomials have the same absolute value at `t = -1`.
-/

open scoped Manifold LaurentPolynomial

namespace LaurentPolynomial

/-- The value of an integral Laurent polynomial at the inverse of a complex number of absolute
value `1` is the complex conjugate of its value at the number. -/
theorem eval₂_inv_eq_conj (x : ℂˣ) (hx : ‖(x : ℂ)‖ = 1) (p : ℤ[T;T⁻¹]) :
    eval₂ (Int.castRingHom ℂ) x⁻¹ p = (starRingEnd ℂ) (eval₂ (Int.castRingHom ℂ) x p) := by
  have hinv : ((x⁻¹ : ℂˣ) : ℂ) = (starRingEnd ℂ) (x : ℂ) := by
    rw [Units.val_inv_eq_inv_val, Complex.inv_def, Complex.normSq_eq_norm_sq, hx]
    simp
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | C_mul_T n a =>
    rw [eval₂_C_mul_T, eval₂_C_mul_T, map_mul, Units.val_zpow_eq_zpow_val,
      Units.val_zpow_eq_zpow_val, hinv, map_zpow₀]
    simp

end LaurentPolynomial

namespace LinkPoly

open Diagram LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- **The Jones polynomial at `t = -1` is a value of the symmetrised Alexander polynomial.**  Let
`x` be a square root of `-1` in a commutative ring in which `2` is not a zero divisor, and
`(P, o)` an oriented diagram of a link of the 3-sphere with at least one component.  The Jones
polynomial of `(P, o)` at `t ^ (1 / 2) = x` is the symmetrised Alexander polynomial of `(P, o)`
at `t ^ (1 / 2) = x⁻¹`, the other square root of `-1`. -/
theorem eval₂_jones_eq_eval₂_inv_symmetrizedAlexander (x : Rˣ) (hx : (x : R) ^ 2 = -1)
    (h2 : IsLeftRegular (2 : R)) {n : ℕ}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ}
    {P : PD} {o : P.Orientation} (hP : P.IsDiagramOfSphere o K) :
    eval₂ (Int.castRingHom R) x (jones P o) =
      eval₂ (Int.castRingHom R) x⁻¹ (symmetrizedAlexander P o) := by
  have hjones : eval₂ (Int.castRingHom R) x (jones P o) = jonesAt x P o := by
    rw [jones, map_jonesAt]
    congr 1
    ext
    simp
  have hinv : ((x⁻¹ : Rˣ) : R) = -(x : R) := by
    have h1 : x * (-x) = 1 := by
      rw [mul_neg, ← sq]
      exact Units.ext (by simp [hx])
    rw [inv_eq_of_mul_eq_one_right h1, Units.val_neg]
  rw [hjones, jonesAt_eq_eval₂_of_sq_eq_neg_one x hx h2 isHomflyPT_conway (D := ⟨P, o⟩)
    (D' := ⟨P, o⟩) hP hP, eval₂_symmetrizedAlexander, inv_inv, hinv]
  congr 1
  ring

/-- **The Jones and Alexander polynomials at `t = -1` have the same absolute value.**  Let `x` be
a complex square root of `-1` and `(P, o)` an oriented diagram of a link of the 3-sphere with at
least one component.  The values at `t ^ (1 / 2) = x` of the symmetrised Alexander polynomial
and of the Jones polynomial of `(P, o)` have the same absolute value. -/
theorem norm_eval₂_symmetrizedAlexander_eq_norm_eval₂_jones (x : ℂˣ) (hx : (x : ℂ) ^ 2 = -1)
    {n : ℕ} {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ}
    {P : PD} {o : P.Orientation} (hP : P.IsDiagramOfSphere o K) :
    ‖eval₂ (Int.castRingHom ℂ) x (symmetrizedAlexander P o)‖ =
      ‖eval₂ (Int.castRingHom ℂ) x (jones P o)‖ := by
  have hn : ‖(x : ℂ)‖ = 1 := by
    have h := congrArg norm hx
    rw [norm_pow, norm_neg, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  have h2 : IsLeftRegular (2 : ℂ) := (IsRegular.of_ne_zero two_ne_zero).left
  rw [eval₂_jones_eq_eval₂_inv_symmetrizedAlexander x hx h2 hP,
    LaurentPolynomial.eval₂_inv_eq_conj x hn, Complex.norm_conj]

end LinkPoly
