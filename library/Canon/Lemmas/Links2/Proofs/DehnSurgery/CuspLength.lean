/-
The complex length of the longitude of a deformed cusp, in the proofs and in the official sense.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CuspNormalForm
import Canon.Published2.DehnSurgery.ComplexLength

/-!
# The complex length of the longitude of a deformed cusp

The proofs on hyperbolic Dehn surgery put the commuting matrices `M` and `L` of the meridian and the
longitude of a deformed cusp in upper triangular form by one explicit matrix, and take the length of
the longitude there.  This is the official complex length.

## Main results

* `Published2.Links.DehnSurgery.cuspLength_eq_complexLength`: the lengths agree.
* `Published2.Links.DehnSurgery.complexLength_meridian`: the parameter of the cusp is the official
  complex length of the meridian.
* `Published2.Links.DehnSurgery.isUpperTriangular_longitude`: the matrix puts the longitude in upper
  triangular form, as the official length asks.
-/

open Canon.CuspNormalForm Complex
open scoped MatrixGroups

namespace Published2.Links.DehnSurgery

/-- The principal logarithm of a square is twice the logarithm, if the imaginary part of the latter
lies between `-π` and `π`. -/
theorem log_sq {x : ℂ} (h₁ : -Real.pi < (2 * log x).im) (h₂ : (2 * log x).im ≤ Real.pi) :
    log (x ^ 2) = 2 * log x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [← log_exp h₁ h₂, two_mul, exp_add, exp_log hx, sq]

/-- The length of the longitude `L` of a cusp with the meridian `M` of parameter `c` is the official
complex length of `L` for the matrix of the proofs that puts `M` in triangular form, if its
imaginary part lies between `-π` and `π`. -/
theorem cuspLength_eq_complexLength {M L : SL(2, ℂ)} {c : ℂ}
    (h₁ : -Real.pi < (cuspLength M L c).im) (h₂ : (cuspLength M L c).im ≤ Real.pi) :
    cuspLength M L c = DehnSurgery.complexLength (cuspConjugator M c) L :=
  (log_sq h₁ h₂).symm

/-- The parameter `c` of the cusp is the official complex length of the meridian, if its imaginary
part lies between `-π` and `π`. -/
theorem complexLength_meridian {M : SL(2, ℂ)} {c : ℂ} (hM : M.1 0 1 ≠ 0)
    (hS : halfSinhSlope c ≠ 0) (htr : M.1 0 0 + M.1 1 1 = exp (c / 2) + exp (-(c / 2)))
    (h₁ : -Real.pi < c.im) (h₂ : c.im ≤ Real.pi) :
    DehnSurgery.complexLength (cuspConjugator M c) M = c := by
  rw [DehnSurgery.complexLength, mul_assoc, mul_cuspConjugator hM hS htr, inv_mul_cancel_left]
  change log ((bendMatrix c 1).1 0 0 ^ 2) = c
  rw [coe_bendMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_zero, mul_one,
    ← exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, log_exp h₁ h₂]

/-- The matrix of the proofs puts the longitude in upper triangular form too, if the meridian has
the trace `2 cosh (c / 2)`, is not lower triangular and commutes with the longitude, and `c` is no
non-zero multiple of `2 π i`. -/
theorem isUpperTriangular_longitude {M L : SL(2, ℂ)} {c : ℂ} (hM : M.1 0 1 ≠ 0)
    (hS : halfSinhSlope c ≠ 0) (htr : M.1 0 0 + M.1 1 1 = exp (c / 2) + exp (-(c / 2)))
    (hcomm : M * L = L * M) : ((cuspConjugator M c)⁻¹ * L * cuspConjugator M c) 1 0 = 0 := by
  set k := cuspConjugator M c
  have e : bendMatrix c 1 = k⁻¹ * M * k := by
    rw [mul_assoc, mul_cuspConjugator hM hS htr, inv_mul_cancel_left]
  have h : bendMatrix c 1 * (k⁻¹ * L * k) = k⁻¹ * L * k * bendMatrix c 1 := by
    rw [e, show k⁻¹ * M * k * (k⁻¹ * L * k) = k⁻¹ * (M * L) * k by group, hcomm]
    group
  generalize k⁻¹ * L * k = N at h ⊢
  have h00 := congrArg (fun A : SL(2, ℂ) => A.1 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two, coe_bendMatrix] at h00
  exact (mul_eq_zero.1 (show halfSinhSlope c * N.1 1 0 = 0 by
    linear_combination h00)).resolve_left hS

end Published2.Links.DehnSurgery
