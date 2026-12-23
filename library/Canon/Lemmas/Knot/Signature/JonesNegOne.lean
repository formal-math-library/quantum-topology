/-
The Jones polynomial at minus one as the determinant of a symmetrised Seifert matrix.
-/
import Canon.Lemmas.Knot.ArfKnotJones
import Canon.Lemmas.Knot.SeifertBandSkein
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.LinkPoly.JonesSkein
import Canon.Lemmas.Knot.SkeinTriple.Diagram
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The Jones polynomial at `t = -1` and the determinant of a Seifert matrix, with sign

For a Seifert matrix `S` with `r` rows of a link and a square root `x` of `-1`, standing for
`t ^ (1 / 2)`, the Jones state sum of a diagram of the link is `x ^ r * det (S + Sᵀ)`.  For a
knot both sides are integers with the same absolute value, the left one is `1` modulo `4` and
`det (S + Sᵀ)` is `(-1) ^ (r / 2)` modulo `4`.  A link with more components is the third link of
a skein triple whose other two links have Seifert matrices that are bordered by one row and one
column, with corner entries that differ by `1`.

## Main results

* `Matrix.four_dvd_det_add_transpose_sub_neg_one_pow`: `det (S + Sᵀ) ≡ (-1) ^ g` modulo `4` if
  `det (S - Sᵀ) = 1` and `S` has `2 g` rows.
* `Matrix.det_add_transpose_bordered_sub`: the determinant of a symmetrised bordered matrix is
  affine in the corner.
* `Knot.IsSeifertMatrix.jonesAt_eq_pow_mul_det`: the identity.
-/

open scoped Manifold

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `det (S - Sᵀ) = 1` and `S` has `2 g` rows, `det (S + Sᵀ)` is `(-1) ^ g` modulo `4`. -/
theorem four_dvd_det_add_transpose_sub_neg_one_pow (S : Matrix ι ι ℤ)
    (hdet : (S - Sᵀ).det = 1) {g : ℕ} (hg : Fintype.card ι = 2 * g) :
    (4 : ℤ) ∣ (S + Sᵀ).det - (-1) ^ g := by
  set A := S - Sᵀ with hA
  set W := A.adjugate
  have hWA : W * A = 1 := by rw [adjugate_mul, hdet, one_smul]
  have hAW : A * W = 1 := by rw [mul_adjugate, hdet, one_smul]
  have hWt : Wᵀ = -W := by
    have h1 : Aᵀ * Wᵀ = 1 := by rw [← transpose_mul, hWA, transpose_one]
    have h2 : Aᵀ = -A := by rw [hA, transpose_sub, transpose_transpose, neg_sub]
    rw [h2, neg_mul] at h1
    calc Wᵀ = (W * A) * Wᵀ := by rw [hWA, one_mul]
      _ = -W := by rw [mul_assoc, ← neg_neg (A * Wᵀ), h1, mul_neg, mul_one]
  have htr : Matrix.trace (W * Sᵀ) = -(g : ℤ) := by
    have h1 : Matrix.trace (W * S) = -Matrix.trace (W * Sᵀ) := by
      rw [← trace_transpose (W * S), transpose_mul, hWt, mul_neg, trace_neg, trace_mul_comm]
    have h2 : Matrix.trace (W * S) - Matrix.trace (W * Sᵀ) = 2 * g := by
      rw [← trace_sub, ← mul_sub, ← hA, hWA, trace_one, hg]
      push_cast
      ring
    omega
  have hsum : S + Sᵀ = A * (1 + (2 : ℤ) • (W * Sᵀ)) := by
    rw [mul_add, mul_one, mul_smul_comm, ← mul_assoc, hAW, one_mul, hA, two_smul]
    abel
  rw [hsum, det_mul, hdet, one_mul, det_one_add_smul, htr]
  have hpar : (4 : ℤ) ∣ 1 - 2 * g - (-1) ^ g := by
    rcases Nat.even_or_odd g with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, Even.neg_one_pow ⟨k, rfl⟩]
      exact ⟨-k, by push_cast; ring⟩
    · rw [hk, Odd.neg_one_pow ⟨k, rfl⟩]
      exact ⟨-k, by push_cast; ring⟩
  obtain ⟨a, ha⟩ := hpar
  generalize Polynomial.eval (2 : ℤ) _ = z
  exact ⟨a + z, by linear_combination ha⟩

/-- Raising the corner of a bordered matrix by `a` adds `a` times the determinant of the block. -/
theorem det_fromBlocks_add_corner {R : Type*} [CommRing R] (M : Matrix ι ι R)
    (U : Matrix ι (Fin 1) R) (V : Matrix (Fin 1) ι R) (D : Matrix (Fin 1) (Fin 1) R) (a : R) :
    (fromBlocks M U V (D + of fun _ _ => a)).det = (fromBlocks M U V D).det + a * M.det := by
  have hrow : fromBlocks M U V (D + of fun _ _ => a) = (fromBlocks M U V D).updateRow (Sum.inr 0)
      ((fromBlocks M U V D) (Sum.inr (0 : Fin 1)) + Sum.elim (0 : ι → R) fun _ => a) := by
    ext (i | i) (j | j) <;> simp [updateRow_apply] <;> fin_cases i <;> simp
  have hblock : (fromBlocks M U V D).updateRow (Sum.inr 0) (Sum.elim (0 : ι → R) fun _ => a) =
      fromBlocks M U 0 (of fun _ _ => a) := by
    ext (i | i) (j | j) <;> simp [updateRow_apply] <;> fin_cases i <;> simp
  rw [hrow, det_updateRow_add, updateRow_eq_self, hblock, det_fromBlocks_zero₂₁, det_fin_one]
  simp [mul_comm]

/-- Two matrices obtained by bordering `Qᵀ S Q`, `det Q = ± 1`, with the same column and row and
corners `c` and `c + 1`: the determinants of their symmetrisations differ by twice that of
`S`. -/
theorem det_add_transpose_bordered_sub {r : ℕ} (S Q : Matrix (Fin r) (Fin r) ℤ)
    (hQ : IsUnit Q.det) (u v : Fin r → ℤ) (c : ℤ) :
    let B : ℤ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := fun z =>
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks (Qᵀ * S * Q)
        (of fun i (_ : Fin 1) => u i) (of fun (_ : Fin 1) j => v j) (of fun _ _ => z))
    (B (c + 1) + (B (c + 1))ᵀ).det = (B c + (B c)ᵀ).det + 2 * (S + Sᵀ).det := by
  intro B
  have hQ2 : Q.det * Q.det = 1 := Int.isUnit_mul_self hQ
  have hB : ∀ z, B z + (B z)ᵀ = reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (Qᵀ * (S + Sᵀ) * Q) ((of fun i (_ : Fin 1) => u i) +
        (of fun (_ : Fin 1) j => v j)ᵀ) ((of fun (_ : Fin 1) j => v j) +
        (of fun i (_ : Fin 1) => u i)ᵀ) (of fun _ _ => 2 * z)) := by
    intro z
    simp only [B, reindex_apply, transpose_submatrix, fromBlocks_transpose]
    rw [show ∀ (X Y : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) ℤ) (f : Fin (r + 1) → Fin r ⊕ Fin 1),
      X.submatrix f f + Y.submatrix f f = (X + Y).submatrix f f from fun _ _ _ => rfl,
      fromBlocks_add]
    congr 1
    rw [transpose_mul, transpose_mul, transpose_transpose, mul_add, add_mul, mul_assoc Qᵀ Sᵀ]
    congr 1
    ext i j
    simp
    ring
  rw [hB, hB, det_reindex_self, det_reindex_self,
    show (of fun _ _ => 2 * (c + 1) : Matrix (Fin 1) (Fin 1) ℤ) =
      (of fun _ _ => 2 * c) + of fun _ _ => 2 by ext i j; simp; ring,
    det_fromBlocks_add_corner, det_mul, det_mul, det_transpose]
  linear_combination (2 * (S + Sᵀ).det) * hQ2

end Matrix

namespace LinkPoly

open Diagram LaurentPolynomial

/-- The value at `t = -1` of the Jones polynomial of a knot diagram is an integer that is `1`
modulo `4`. -/
theorem exists_jonesAt_eq_one_add_four_mul {D : PD} (h : D.IsPlanar) (hk : D.numComponentsB = 1)
    (o : D.Orientation) (y : ℂˣ) (hy : (y : ℂ) ^ 2 = -1) :
    ∃ q : ℤ, jonesAt y D o = ((1 + 4 * q : ℤ) : ℂ) := by
  obtain ⟨Q, hQ⟩ := jones_eq_one_add_of_numComponents_eq_one h hk o
  let i : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hv : ((y ^ 2 : ℂˣ) : ℂ) = -1 := by rw [Units.val_pow_eq_pow_val, hy]
  obtain ⟨α, β, γ, -, h2⟩ := exists_eval₂_I_eq Q i (y ^ 2) rfl hv
  refine ⟨α + β + 2 * γ, ?_⟩
  rw [← eval₂_jones (Int.castRingHom ℂ), hQ, map_add, map_one, map_mul, map_pow, map_sub,
    map_one, eval₂_T, eval₂_eval₂_unit_T_two, h2, zpow_ofNat, Units.val_pow_eq_pow_val, hy]
  push_cast
  ring

/-- **The skein relation at `t = -1`**: `V(L₊) - V(L₋) = -2 x V(L₀)` for `x ^ 2 = -1`. -/
theorem jonesAt_sub_jonesAt_of_isSkeinTriple (x : ℂˣ) (hx : (x : ℂ) ^ 2 = -1)
    {P M Z : Σ D : PD, D.Orientation} (h : PD.IsSkeinTriple P M Z) :
    jonesAt x P.1 P.2 - jonesAt x M.1 M.2 = -(2 * (x : ℂ)) * jonesAt x Z.1 Z.2 := by
  have hinv : ((x⁻¹ : ℂˣ) : ℂ) = -(x : ℂ) :=
    Units.inv_eq_of_mul_eq_one_right (by linear_combination -hx)
  have key := jonesAt_skein x h
  rw [hinv, neg_sq, hx] at key
  linear_combination -key

end LinkPoly

namespace Knot

open LinkPoly Diagram Matrix

/-- **The Jones polynomial at `t = -1` and a Seifert matrix.**  Let `S` be a Seifert matrix with
`r` rows of a link with at least one component, `(P, o)` a diagram of the link and `x` a square
root of `-1`, standing for `t ^ (1 / 2)`.  The Jones state sum of `(P, o)` at `x` is
`x ^ r * det (S + Sᵀ)`. -/
theorem IsSeifertMatrix.jonesAt_eq_pow_mul_det {n : ℕ} (hn : 0 < n)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix L S) {P : PD} {o : P.Orientation} (hP : P.IsDiagramOf o L) (x : ℂˣ)
    (hx : (x : ℂ) ^ 2 = -1) :
    jonesAt x P o = (x : ℂ) ^ r * ((S + Sᵀ).det : ℂ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction m generalizing r P with
  | zero =>
    have hnorm := norm_jonesAt_eq_natAbs_det_add_transpose hn hP hS x hx
    obtain ⟨q, hq⟩ := exists_jonesAt_eq_one_add_four_mul hP.isPlanar hP.numComponents_eq o x hx
    obtain ⟨g, rfl, hdet⟩ := hS.exists_eq_two_mul_and_det_sub_transpose
    have h4 := four_dvd_det_add_transpose_sub_neg_one_pow S hdet (Fintype.card_fin _)
    rw [hq, Complex.norm_intCast] at hnorm
    have habs : |1 + 4 * q| = |(S + Sᵀ).det| := by
      rw [Nat.cast_natAbs] at hnorm
      exact_mod_cast hnorm
    have key : (1 + 4 * q : ℤ) = (-1) ^ g * (S + Sᵀ).det := by
      rcases neg_one_pow_eq_or ℤ g with h | h <;> rw [h] at h4 ⊢ <;>
        obtain ⟨j, hj⟩ := h4 <;> rcases abs_eq_abs.1 habs with h' | h' <;> omega
    rw [hq, key, pow_mul, hx]
    push_cast
    ring
  | succ m ih =>
    obtain ⟨L0, Lp, Lm, Q, u, v, c, hiso, hT, hQ, hSp, hSm⟩ := hS.exists_isSkeinTriple_bordered
    obtain ⟨Pp, Pm, Pz, hPMZ, hDp, hDm, hDz⟩ := hT.exists_isSkeinTriple_diagram
    have hp := ih (Nat.succ_pos _) hSp hDp
    have hm := ih (Nat.succ_pos _) hSm hDm
    have hz : jonesAt x P o = jonesAt x Pz.1 Pz.2 :=
      jonesAt_eq_of_isDiagramOf x (hP.of_isotopic hiso) hDz
    have hskein := jonesAt_sub_jonesAt_of_isSkeinTriple x hx hPMZ
    have hd := congrArg (Int.cast : ℤ → ℂ) (det_add_transpose_bordered_sub S Q hQ u v c)
    rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat] at hd
    rw [hp, hm, hd, pow_succ] at hskein
    rw [hz]
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero x.ne_zero) ?_
    linear_combination hskein

end Knot
