/-
The Jones polynomial at a sixth root of unity of a link that is the closure of a braid.
-/
import Canon.Lemmas.LinkPoly.BracketTwelfthRoot
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.LinkPoly.NormalisedBracket

/-!
# The Jones polynomial at `t = e ^ (iπ / 3)` of the closure of a braid

Let `V` be the value of the Jones polynomial of a link of `ℝ³` at `t ^ (1 / 2) = e ^ (iπ / 6)`.
If the closure diagram of a braid word is a diagram of the link, then `3 |V|²` is the number of
vectors over `ℤ/3` that the Burau matrix of the braid at `t = -1` fixes.  The Jones polynomial
does not depend on the diagram, it is a unit times the normalised Kauffman bracket at
`A = e ^ (-iπ / 12)`, and the bracket of a closure diagram at this value is known.

## Main result

* `LinkPoly.three_mul_normSq_jonesAt_of_isDiagramOf`: the value of `3 |V|²` on every diagram of
  a link that has a closure diagram.
-/

open scoped Manifold

namespace LinkPoly

open Diagram Braid

/-- **The Jones polynomial at `t = exp (π i / 3)` of a link.**  If `(P, o)` and the closure
diagram of a braid word `w` are diagrams of one link of `ℝ³`, then at
`t ^ (1 / 2) = exp (π i / 6)` the Jones polynomial `V` of `(P, o)` satisfies `3 |V|² =` the
number of vectors over `ℤ/3` fixed by the Burau matrix of the braid at `t = -1`. -/
theorem three_mul_normSq_jonesAt_of_isDiagramOf {m n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m} {P : PD}
    {o : P.Orientation} (hP : P.IsDiagramOf o L) {w : List (Fin (n + 1 - 1) × Bool)}
    (hQ : (closureDiagram w).IsDiagramOf (closureOrientation w) L) (x : ℂˣ)
    (hx : (x : ℂ) = Complex.exp ((Real.pi / 6 : ℝ) * Complex.I)) :
    3 * Complex.normSq (jonesAt x P o) =
      (Burau.numFixed 3 (BraidGroup.mk (n + 1) (FreeGroup.mk w)) : ℝ) := by
  set A : ℂˣ := Units.mk0 (Complex.exp (-(Real.pi / 12 : ℝ) * Complex.I))
    (Complex.exp_ne_zero _) with hA
  have hAval : (A : ℂ) = Complex.exp (-(Real.pi / 12 : ℝ) * Complex.I) := rfl
  have hxA : x = A⁻¹ ^ 2 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, hAval, hx, ← Complex.exp_neg,
      ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hnA : Complex.normSq (A : ℂ) = 1 := by
    rw [hAval, Complex.normSq_eq_norm_sq, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I,
      one_pow]
  have hunit : ∀ k : ℤ, Complex.normSq (((-A ^ 3) ^ k : ℂˣ) : ℂ) = 1 := by
    intro k
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, Units.val_neg, Units.val_pow_eq_pow_val,
      Complex.normSq_neg, map_pow, hnA, one_pow, one_zpow]
  rw [jonesAt_eq_of_isDiagramOf x hP hQ, hxA, jonesAt_eq_zpow_mul_normBracket, map_mul, hunit,
    one_mul, three_mul_normSq_normBracket_closureDiagram A hAval w]

end LinkPoly
