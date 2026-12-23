/-
The signature of a Seifert matrix modulo four and the phase of the Jones polynomial.
-/
import Canon.Lemmas.Knot.Signature.JonesNegOne
import Canon.Lemmas.Goeritz.SignatureStep
import Canon.Lemmas.Inertia.Perturbation
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The signature modulo four

The phase of the Jones polynomial at `t ^ (1 / 2) = I` is `I` to minus half the sum of the corner
signature and the writhe of a diagram, and the value is `I ^ r * det (S + Sᵀ)` for a Seifert
matrix `S` with `r` rows.  So the signature of `S + Sᵀ` agrees modulo four with minus half that
sum whenever the determinant is not zero.

## Main results

* `Knot.IsSeifertMatrix.oneCircleSum_ne_zero_iff`: the determinant vanishes with the sum over
  the states with one circle.
* `Knot.IsSeifertMatrix.eight_dvd_two_mul_signature_add`: the congruence.
-/

open scoped Manifold
open Diagram Matrix

namespace Matrix

/-- The determinant of the real matrix of an integer matrix. -/
theorem det_map_intCast_real {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) :
    (A.map (Int.cast : ℤ → ℝ)).det = (A.det : ℝ) :=
  ((Int.castRingHom ℝ).map_det A).symm

/-- The real symmetrisation of an integer matrix is Hermitian. -/
theorem isHermitian_map_add_transpose {ι : Type*} (A : Matrix ι ι ℤ) :
    ((A + Aᵀ).map (Int.cast : ℤ → ℝ)).IsHermitian := by
  ext i j
  simp [conjTranspose_apply, add_comm]

end Matrix

namespace Knot

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {r : ℕ}
  {S : Matrix (Fin r) (Fin r) ℤ}

/-- The sum over the states with one circle of a diagram vanishes exactly when `det (S + Sᵀ)`
does. -/
theorem IsSeifertMatrix.oneCircleSum_ne_zero_iff (hn : 0 < n) (hS : IsSeifertMatrix L S)
    {P : PD} {o : P.Orientation} (hP : P.IsDiagramOf o L) :
    Goeritz.oneCircleSum P ≠ 0 ↔ (S + Sᵀ).det ≠ 0 := by
  let x : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hx : (x : ℂ) ^ 2 = -1 := Complex.I_sq
  have hc : 0 < P.numComponentsB := by rwa [hP.numComponents_eq]
  rw [← norm_ne_zero_iff, ← Goeritz.norm_jonesAt_eq_norm_oneCircleSum o hc x hx,
    norm_ne_zero_iff, hS.jonesAt_eq_pow_mul_det hn hP x hx, mul_ne_zero_iff,
    and_iff_right (pow_ne_zero _ x.ne_zero), Int.cast_ne_zero]

/-- **The signature modulo four.**  If `det (S + Sᵀ) ≠ 0` for a Seifert matrix `S` of a link,
twice the signature of `S + Sᵀ` is minus the sum of the corner signature and the writhe of each
diagram of the link, modulo eight. -/
theorem IsSeifertMatrix.eight_dvd_two_mul_signature_add (hn : 0 < n) (hS : IsSeifertMatrix L S)
    (hdet : (S + Sᵀ).det ≠ 0) {P : PD} {o : P.Orientation} (hP : P.IsDiagramOf o L) :
    (8 : ℤ) ∣ 2 * ((S + Sᵀ).map (Int.cast : ℤ → ℝ)).signature +
      (Goeritz.cornerSig P + P.writhe o) := by
  let x : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hV : LinkPoly.jonesAt x P o = Complex.I ^ r * ((S + Sᵀ).det : ℂ) :=
    hS.jonesAt_eq_pow_mul_det hn hP x Complex.I_sq
  have hd0 : ((S + Sᵀ).det : ℂ) ≠ 0 := Int.cast_ne_zero.2 hdet
  obtain ⟨σ, hσ, hphase⟩ := Goeritz.exists_jonesAt_eq_zpow_mul_norm o
    (by rwa [hP.numComponents_eq]) x rfl
    (by rw [hV]; exact mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) hd0)
  obtain ⟨k, hk, hpos⟩ := exists_signature_eq_card_sub (isHermitian_map_add_transpose S)
    (by rw [det_map_intCast_real]; exact_mod_cast hdet)
  rw [det_map_intCast_real] at hpos
  rw [Fintype.card_fin] at hk
  set d : ℤ := (S + Sᵀ).det
  have hnorm : (‖LinkPoly.jonesAt x P o‖ : ℂ) = (-1) ^ k * (d : ℂ) := by
    have h : ‖LinkPoly.jonesAt x P o‖ = (-1) ^ k * (d : ℝ) := by
      rw [hV, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_intCast,
        ← abs_of_pos hpos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [h]
    push_cast
    ring
  have hneg : ((-1 : ℂ) ^ k) = Complex.I ^ (2 * (k : ℤ)) := by
    rw [_root_.zpow_mul, zpow_ofNat, Complex.I_sq, zpow_natCast]
  rw [hnorm, ← mul_assoc, hV, hneg, ← zpow_add₀ Complex.I_ne_zero,
    ← zpow_natCast Complex.I r] at hphase
  have h1 : Complex.I ^ (σ + 2 * (k : ℤ) - (r : ℤ)) = 1 := by
    rw [zpow_sub₀ Complex.I_ne_zero, ← mul_right_cancel₀ hd0 hphase,
      div_self (zpow_ne_zero _ Complex.I_ne_zero)]
  obtain ⟨q, hq⟩ := (Complex.isPrimitiveRoot_I.zpow_eq_one_iff_dvd _).1 h1
  push_cast at hq
  exact ⟨-q, by rw [hk]; omega⟩

end Knot
