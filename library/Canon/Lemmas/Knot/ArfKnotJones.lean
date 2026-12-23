import Canon.Lemmas.LinkPoly.JonesFourthRootKnot
import Canon.Lemmas.LinkPoly.JonesFourthRootLink
import Canon.Lemmas.QuadraticForm.SignedCountDeterminant
import Canon.Lemmas.Knot.SeifertMatrixDeterminant
import Canon.Lemmas.LinearAlgebra.SkewCongruence
import Canon.Lemmas.Knot.SeifertMatrixIsotopy
import Canon.Lemmas.Knot.BranchedCoverHomology
import Canon.Lemmas.Braid.ClosedBraidDeterminant
import Canon.Lemmas.LinkPoly.JonesNegOne
import Canon.Lemmas.LinkPoly.JonesSeifertDeterminant
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsPlanar

/-!
# The Jones polynomial of a knot at `t = i` and the form modulo `2` of a Seifert matrix

For a knot `K` of `ℝ³` with a Seifert matrix `S` with `r` rows and an oriented diagram `(P, o)`,
the value `V` of the Jones polynomial of `(P, o)` at `t ^ (1 / 2) = e ^ (iπ / 4)` satisfies
`V * (√2) ^ r = #{x | xᵀ S x = 0} - #{x | xᵀ S x = 1}`, the vectors `x` having entries in
`ZMod 2`.

The determinant of `S - Sᵀ` is `1`, so `det (S + Sᵀ)` is odd and the right-hand side is
`χ₈ (det (S + Sᵀ)) * 2 ^ (r / 2)` (`QuadraticForm.signedCount_toQuadraticForm'_of_odd_det`).  The
absolute value of `det (S + Sᵀ)` is that of the Jones polynomial at `t = -1`, and the value `V`,
of absolute value at most `1` (`LinkPoly.normSq_jonesAt_exp_quarter_eq_zero_or`), is `χ₈` of the
value at `t = -1` (`LinkPoly.jonesAt_sq_eq_I_of_norm_le_one`).

* `Knot.IsSeifertMatrix.jonesAt_mul_eq_signedCount_of_knot`: the identity above.
-/

open scoped Manifold ContDiff Topology

namespace LinkPoly

/-- The square of `e ^ (iπ / 4)` is `i`. -/
theorem exp_quarter_sq : Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) ^ 2 = Complex.I := by
  rw [← Complex.exp_nat_mul]
  have h : ((2 : ℕ) : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = Real.pi / 2 * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_mul_I]
  simp

end LinkPoly

namespace Knot

open Diagram LinkPoly Matrix

/-- **The Jones polynomial of a knot at `t = i` and the form modulo `2` of a Seifert matrix.**
Let `(P, o)` be an oriented diagram of a knot `K` of `ℝ³` and `S` a Seifert matrix of `K` with
`r` rows.  The Jones state sum `V` of `(P, o)` at `t ^ (1 / 2) = e ^ (iπ / 4)` satisfies:
`V * (√2) ^ r` is the number of vectors `v` with entries in `ZMod 2` such that `vᵀ S v = 0` minus
the number of those with `vᵀ S v = 1`. -/
theorem IsSeifertMatrix.jonesAt_mul_eq_signedCount_of_knot
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix K S) {P : PD} {o : P.Orientation} (hP : P.IsDiagramOf o K) (x : ℂˣ)
    (hx : (x : ℂ) = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)) :
    jonesAt x P o * (Real.sqrt 2 : ℂ) ^ r =
      (QuadraticForm.signedCount
        (Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2))) : ℂ) := by
  have hx2 : (x : ℂ) ^ 2 = Complex.I := by rw [hx, exp_quarter_sq]
  have hN : ‖jonesAt x P o‖ ≤ 1 := by
    have h := normSq_jonesAt_exp_quarter_eq_zero_or one_pos hP x hx
    rw [Complex.normSq_eq_norm_sq, Nat.sub_self, pow_zero] at h
    by_contra hgt
    rw [not_le] at hgt
    rcases h with h | h <;> nlinarith
  obtain ⟨g, rfl, hdet⟩ := hS.exists_eq_two_mul_and_det_sub_transpose
  have hodd : Odd (S + Sᵀ).det := (odd_det_add_transpose_iff S).2 (by rw [hdet]; exact odd_one)
  have hy : ((x ^ 2 : ℂˣ) : ℂ) ^ 2 = -1 := by
    rw [Units.val_pow_eq_pow_val, hx2, Complex.I_sq]
  obtain ⟨m, hm, hVx⟩ := jonesAt_sq_eq_I_of_norm_le_one hP.isPlanar hP.numComponents_eq o x
    (x ^ 2) hx2 hy hN
  have hR6 := norm_jonesAt_eq_natAbs_det_add_transpose one_pos hP hS (x ^ 2) hy
  rw [hm, Complex.norm_intCast] at hR6
  have habs : m.natAbs = (S + Sᵀ).det.natAbs := by
    have h1 : ((m.natAbs : ℤ) : ℝ) = (((S + Sᵀ).det.natAbs : ℤ) : ℝ) := by
      rw [Int.natCast_natAbs, Int.cast_abs]
      simpa using hR6
    exact_mod_cast h1
  have hχ : ZMod.χ₈ (m : ZMod 8) = ZMod.χ₈ (((S + Sᵀ).det : ℤ) : ZMod 8) := by
    rcases Int.natAbs_eq_natAbs_iff.1 habs with h | h
    · rw [h]
    · rw [h, Int.cast_neg]
      have hneg : ∀ a : ZMod 8, ZMod.χ₈ (-a) = ZMod.χ₈ a := by decide
      exact hneg _
  rw [QuadraticForm.signedCount_toQuadraticForm'_of_odd_det S hodd, hVx, hχ, Fintype.card_fin,
    Nat.mul_div_cancel_left g two_pos, pow_mul, ← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num)]
  push_cast
  ring

end Knot
