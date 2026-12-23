/-
The span of the Alexander polynomial of a Seifert matrix.
-/
import Canon.Knot.SeifertAlexander
import Canon.Lemmas.Knot.CrowellMurasugi.Crowell
import Mathlib.LinearAlgebra.Matrix.Polynomial

/-!
# The span of `det (V - t Vᵀ)`

For a square integer matrix `V` the exponents of `det (V - t Vᵀ)` lie between `0` and the size of
`V` (`Knot.CrowellMurasugi.coeff_seifertAlexander_eq_zero`), and the polynomial reads the same
backwards up to sign (`Knot.CrowellMurasugi.coeff_seifertAlexander_reflect`).
-/

open scoped LaurentPolynomial
open LaurentPolynomial

namespace Knot.CrowellMurasugi

/-- The exponents of `det (V - t Vᵀ)` lie between `0` and the size of `V`. -/
theorem coeff_seifertAlexander_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) {k : ℤ} (hk : k < 0 ∨ (Fintype.card ι : ℤ) < k) :
    V.seifertAlexander.coeff k = 0 := by
  set p : Polynomial ℤ :=
    ((Polynomial.X : Polynomial ℤ) • (-V.transpose).map Polynomial.C + V.map Polynomial.C).det
  have hp : V.seifertAlexander = Polynomial.toLaurent p := by
    rw [RingHom.map_det, Matrix.seifertAlexander]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.transpose_apply,
      RingHom.mapMatrix_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul, map_add, map_mul,
      map_neg, Polynomial.toLaurent_X, Polynomial.toLaurent_C]
    ring
  rw [hp]
  by_contra hne
  obtain ⟨n, hn, rfl⟩ : ∃ n ∈ p.support, (n : ℤ) = k := by
    have h := Finsupp.mem_support_iff.2 hne
    rw [LaurentPolynomial.support_coeff_toLaurent, Finset.mem_map] at h
    exact h
  have h1 : n ≤ Fintype.card ι :=
    (Polynomial.le_natDegree_of_mem_supp n hn).trans
      (Polynomial.natDegree_det_X_add_C_le (-V.transpose) V)
  omega

/-- `det (V - t Vᵀ)` reads the same backwards, up to sign. -/
theorem coeff_seifertAlexander_reflect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (k : ℤ) :
    V.seifertAlexander.coeff ((Fintype.card ι : ℤ) - k) =
      (-1) ^ Fintype.card ι * V.seifertAlexander.coeff k := by
  have hinv : invert V.seifertAlexander =
      (-T (-1)) ^ Fintype.card ι * V.seifertAlexander := by
    rw [Matrix.seifertAlexander, ← Matrix.det_smul,
      ← Matrix.det_transpose ((-T (-1)) • _), ← AlgEquiv.coe_ringEquiv,
      ← RingEquiv.coe_toRingHom, RingHom.map_det]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp [← mul_assoc, sub_eq_add_neg, add_comm]
  have hpow : (-T (-1) : ℤ[T;T⁻¹]) ^ Fintype.card ι =
      C ((-1) ^ Fintype.card ι) * T (-(Fintype.card ι : ℤ)) := by
    rw [neg_pow, T_pow, map_pow, map_neg, map_one, mul_neg_one]
  have h := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff (k - Fintype.card ι)) hinv
  simp only [invert_apply, neg_sub, hpow, coeff_C_mul_T_mul] at h
  rwa [sub_neg_eq_add, sub_add_cancel] at h

end Knot.CrowellMurasugi
