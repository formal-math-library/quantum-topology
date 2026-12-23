/-
The modulus of the Jones polynomial of a link at the square root of minus one.
-/
import Canon.Lemmas.Braid.ClosureDiagram.Components
import Canon.Lemmas.Braid.ClosureDiagram.OfLink
import Canon.Lemmas.Burau.NumFixedTwo
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.LinkPoly.BracketSixteenthRoot
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.LinkPoly.NormalisedBracket

/-!
# The modulus of the Jones polynomial at `t = i`

Let `V` be the value of the Jones polynomial of a link of `ℝ³` with `m ≥ 1` components at
`t ^ (1 / 2) = e ^ (iπ / 4)`.  Then `V = 0` or `|V|² = 2 ^ (m - 1)`.  By Alexander's theorem the
link is the closure of a braid, and the closure diagram of a word of the braid is a second
diagram of the link; the Jones polynomial does not depend on the diagram, it is a unit times the
normalised Kauffman bracket at `A = e ^ (-iπ / 8)`, and twice the square modulus of the bracket of
a closure diagram at this value, when it is not zero, is the number of vectors over `ℤ/2` fixed by
the Burau matrix of the braid at `t = -1`: this is `2` to the number of cycles of the permutation
of the braid, which is the number of components of the closure.

## Main results

* `Burau.numFixed_two_mk`: the number of vectors over `ℤ/2` fixed by the Burau matrix of the
  braid of a word, and the number of components of the closure diagram of the word.
* `LinkPoly.normSq_jonesAt_exp_quarter_eq_zero_or`: the value of the Jones polynomial at `t = i`
  of a link with `m ≥ 1` components is zero or has square modulus `2 ^ (m - 1)`.
-/

open scoped Manifold

namespace Burau

/-- Modulo `2` the Burau matrix at `t = -1` is a permutation matrix: the number of vectors it
fixes, for the braid of a word, is `2` to the number of components of the closure diagram of the
word. -/
theorem numFixed_two_mk {n : ℕ} (w : List (Fin (n + 1 - 1) × Bool)) :
    numFixed 2 (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w)) =
      2 ^ (Braid.closureDiagram w).numComponentsB := by
  rw [numFixed_two_eq_two_pow_numCycles, Braid.numComponents_closureDiagram]

end Burau

namespace LinkPoly

open Diagram Braid

/-- **The modulus of the Jones polynomial at `t = i`.**  The Jones polynomial of a link of `ℝ³`
with `m ≥ 1` components takes at `t ^ (1 / 2) = e ^ (iπ / 4)` a value that is zero or has square
modulus `2 ^ (m - 1)`. -/
theorem normSq_jonesAt_exp_quarter_eq_zero_or {m : ℕ} (hm : 0 < m)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m} {P : PD}
    {o : P.Orientation} (hP : P.IsDiagramOf o L) (x : ℂˣ)
    (hx : (x : ℂ) = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)) :
    Complex.normSq (jonesAt x P o) = 0 ∨ Complex.normSq (jonesAt x P o) = 2 ^ (m - 1) := by
  obtain ⟨n, w, hQ⟩ := exists_closureDiagram_isDiagramOf hm L
  set A : ℂˣ := Units.mk0 (Complex.exp (-(Real.pi / 8 : ℝ) * Complex.I))
    (Complex.exp_ne_zero _) with hA
  have hAval : (A : ℂ) = Complex.exp (-(Real.pi / 8 : ℝ) * Complex.I) := rfl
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
    one_mul]
  rcases normSq_normBracket_closureDiagram_eq_zero_or A hAval w with h0 | h
  · exact Or.inl h0
  · right
    rw [Burau.numFixed_two_mk, hQ.numComponents_eq] at h
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast at h
    rw [pow_succ] at h
    linarith

end LinkPoly
