/-
The Hermitian matrix of a point of hyperbolic 3-space, with the conjugate as a variable.
-/
import Canon.Published2.HermitianModel
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.PrimitiveGeometry

/-!
# The Hermitian matrix with the conjugate as a variable

`FiniteTypeFoundations.hermMatrix z z' t` is the matrix of determinant one whose entries are those
of the Hermitian matrix of the point `(z, t)` of hyperbolic 3-space, with a variable `z'` in place
of the conjugate of `z`. It is the official matrix of a point exactly when `z'` is that conjugate.

## Main results

* `Published2.Links.HermitianModel.hermMatrix_eq_toHermitian_iff`: when the two matrices agree.
-/

open ComplexConjugate Hyperbolic FiniteTypeFoundations Published2.HermitianModel

noncomputable section

namespace Published2.Links.HermitianModel

/-- **The Hermitian matrix of a point of hyperbolic 3-space.** For complex numbers `z`, `z'` and
`t`, the matrix of the proofs, in which `z'` stands for the conjugate of `z`, is the official matrix
of the point `p` of the upper half-space exactly when `z` and `t` are the coordinates of `p` and
`z'` is the conjugate of `z`. -/
theorem hermMatrix_eq_toHermitian_iff (z z' t : ℂ) (p : UpperHalfSpace) :
    hermMatrix z z' t = toHermitian p ↔ z = p.z ∧ z' = conj p.z ∧ t = p.t := by
  have hp : (p.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p.t_pos.ne'
  constructor
  · intro h
    have h11 : t⁻¹ = (p.t : ℂ)⁻¹ := by
      simpa [hermMatrix, toHermitian] using congr_fun₂ h 1 1
    have ht : t = p.t := inv_injective h11
    subst ht
    have h01 := congr_fun₂ h 0 1
    have h10 := congr_fun₂ h 1 0
    refine ⟨?_, ?_, rfl⟩
    · simpa [hermMatrix, toHermitian, div_eq_inv_mul, hp] using h01
    · simpa [hermMatrix, toHermitian, div_eq_inv_mul, hp] using h10
  · rintro ⟨rfl, rfl, rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hermMatrix, toHermitian, div_eq_inv_mul, Complex.mul_conj]

end Published2.Links.HermitianModel

end
