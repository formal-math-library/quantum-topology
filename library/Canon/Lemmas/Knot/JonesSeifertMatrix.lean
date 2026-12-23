import Canon.Lemmas.Knot.ArfKnotJones
import Canon.Lemmas.Knot.SeifertBandSkein
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.LinkPoly.JonesSkein
import Canon.Lemmas.Knot.SkeinTriple.Diagram
import Canon.Lemmas.QuadraticForm.SignedCountBordered
import Canon.Knot.SeifertMatrix
import Canon.Knot.SkeinTriple
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Jones polynomial at `t = i` and the Seifert matrices of a link

For a Seifert matrix `S` with `r` rows of a link with `n ≥ 1` components, the value `V` of the
Jones polynomial at `t ^ (1 / 2) = e ^ (iπ / 4)` satisfies `V (√2) ^ r = (-1) ^ (n - 1) G`, where
`G` is the number of zeros minus the number of ones of the quadratic form `x ↦ xᵀ S x` modulo
`2`.  The proof is by induction on the number of components: a band between two components of
the Seifert surface gives a skein triple whose two other links have one component less and
Seifert matrices that are the given matrix, up to a change of basis, bordered by one row and one
column, with corner entries that differ by `1`; the signed counts of two such matrices add up
to twice the signed count of the given matrix
(`QuadraticForm.signedCount_toQuadraticForm'_reindex_bordered_add`).

## Main results

* `LinkPoly.jonesAt_add_jonesAt_of_isSkeinTriple`: at `t = i` the skein relation of the Jones
  polynomial reads `V(L₊) + V(L₋) = -√2 V(L₀)`.
* `Knot.IsSeifertMatrix.jonesAt_mul_eq_signedCount`: the identity.
-/

open scoped Manifold

noncomputable section

namespace LinkPoly

open Diagram

/-- **The skein relation of the Jones polynomial at `t = i`**: for a skein triple
`(L₊, L₋, L₀)` of oriented diagrams and `t ^ (1 / 2) = e ^ (iπ / 4)`,
`V(L₊) + V(L₋) = -√2 V(L₀)`. -/
theorem jonesAt_add_jonesAt_of_isSkeinTriple (x : ℂˣ)
    (hx : (x : ℂ) = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I))
    {P M Z : Σ D : PD, D.Orientation} (h : PD.IsSkeinTriple P M Z) :
    jonesAt x P.1 P.2 + jonesAt x M.1 M.2 = -(Real.sqrt 2 : ℂ) * jonesAt x Z.1 Z.2 := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt two_pos.le, Complex.ofReal_ofNat]
  have hx1 : (x : ℂ) = (Real.sqrt 2 : ℂ) / 2 + (Real.sqrt 2 : ℂ) / 2 * Complex.I := by
    rw [hx, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    push_cast
    ring
  have hx2 : ((x⁻¹ : ℂˣ) : ℂ) = (Real.sqrt 2 : ℂ) / 2 - (Real.sqrt 2 : ℂ) / 2 * Complex.I := by
    rw [Units.val_inv_eq_inv_val]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [hx1]
    linear_combination (1 / 2 : ℂ) * hs2 - ((Real.sqrt 2 : ℂ) ^ 2 / 4) * Complex.I_sq
  have k1 : ((Real.sqrt 2 : ℂ) / 2 - (Real.sqrt 2 : ℂ) / 2 * Complex.I) ^ 2 = -Complex.I := by
    linear_combination ((1 - 2 * Complex.I + Complex.I ^ 2) / 4) * hs2 +
      (1 / 2 : ℂ) * Complex.I_sq
  have k2 : ((Real.sqrt 2 : ℂ) / 2 + (Real.sqrt 2 : ℂ) / 2 * Complex.I) ^ 2 = Complex.I := by
    linear_combination ((1 + 2 * Complex.I + Complex.I ^ 2) / 4) * hs2 +
      (1 / 2 : ℂ) * Complex.I_sq
  have key := jonesAt_skein x h
  rw [hx1, hx2, k1, k2] at key
  linear_combination Complex.I * key +
    (jonesAt x P.1 P.2 + jonesAt x M.1 M.2 + (Real.sqrt 2 : ℂ) * jonesAt x Z.1 Z.2) *
      Complex.I_sq

end LinkPoly

namespace Knot

open LinkPoly Diagram

/-- For a Seifert matrix `S` with `r` rows of a link `L` with `n ≥ 1` components and a diagram
`(P, o)` of `L`, the value `V` of the Jones polynomial at `t ^ (1 / 2) = e ^ (iπ / 4)` satisfies
`V (√2) ^ r = (-1) ^ (n - 1)` times the signed count of the form `x ↦ xᵀ S x` modulo `2`. -/
theorem IsSeifertMatrix.jonesAt_mul_eq_signedCount {n : ℕ} (hn : 0 < n)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix L S) {P : PD} {o : P.Orientation} (hP : P.IsDiagramOf o L) (x : ℂˣ)
    (hx : (x : ℂ) = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)) :
    jonesAt x P o * (Real.sqrt 2 : ℂ) ^ r =
      (-1) ^ (n - 1) * (QuadraticForm.signedCount
        (Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2))) : ℂ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m generalizing r P with
  | zero =>
    rw [hS.jonesAt_mul_eq_signedCount_of_knot hP x hx]
    simp
  | succ m ih =>
    obtain ⟨L0, Lp, Lm, Q, u, v, c, hiso, hT, hQ, hSp, hSm⟩ := hS.exists_isSkeinTriple_bordered
    obtain ⟨Pp, Pm, Pz, hPMZ, hDp, hDm, hDz⟩ := hT.exists_isSkeinTriple_diagram
    have hp := ih hSp hDp
    have hm := ih hSm hDm
    have hz : jonesAt x P o = jonesAt x Pz.1 Pz.2 :=
      jonesAt_eq_of_isDiagramOf x (hP.of_isotopic hiso) hDz
    have hskein := jonesAt_add_jonesAt_of_isSkeinTriple x hx hPMZ
    have hG' := congrArg (Int.cast : ℤ → ℂ)
      (QuadraticForm.signedCount_toQuadraticForm'_reindex_bordered_add S Q hQ u v c)
    push_cast at hG'
    have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt two_pos.le, Complex.ofReal_ofNat]
    rw [hz]
    simp only [Nat.add_sub_cancel] at hp hm ⊢
    linear_combination (-1 / 2 : ℂ) * hp + (-1 / 2 : ℂ) * hm +
      ((Real.sqrt 2 : ℂ) ^ (r + 1) / 2) * hskein - ((-1 : ℂ) ^ m / 2) * hG' -
      (jonesAt x Pz.1 Pz.2 * (Real.sqrt 2 : ℂ) ^ r / 2) * hs2

end Knot
