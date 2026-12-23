/-
The point of a positive definite Hermitian matrix, in the proofs and officially.
-/
import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.Point
import Canon.Published2.HermitianModel

/-!
# The point of a Hermitian matrix

The proofs about ideal tetrahedra take for every complex matrix of size two a point of their upper
half-space, `Canon.IdealTetrahedron.formPoint`. Officially only a positive definite Hermitian matrix
represents a point, `Published2.HermitianModel.ofHermitian`. For these matrices the two points have
the same coordinates, and for every other Hermitian matrix the proofs take the point `(0, 1)`.

## Main statements

* `Published2.Links.HermitianModel.formPoint_eq_toOther_ofHermitian`
* `Published2.Links.HermitianModel.formPoint_of_not_posDef`
-/

noncomputable section

open Canon.IdealTetrahedron Matrix
open scoped ComplexOrder ComplexConjugate

namespace Published2.Links.HermitianModel

open Hyperbolic.UpperHalfSpace (toOther)

variable {H : Matrix (Fin 2) (Fin 2) ℂ}

/-- **The two points of a positive definite Hermitian matrix agree**: the point of the matrix in the
proofs has the coordinates of the official one. -/
theorem formPoint_eq_toOther_ofHermitian (hH : H.PosDef) :
    formPoint H = toOther (HermitianModel.ofHermitian H hH) := by
  have h11 := Complex.pos_iff.1 (hH.diag_pos (i := 1))
  have hdet := Complex.pos_iff.1 hH.det_pos
  have e : ((H 1 1).re : ℂ) = H 1 1 := Complex.ext rfl (by simpa using h11.2)
  refine Canon.UpperHalfSpace3.ext ?_ ?_
  · rw [formPoint_base h11.1 hdet.1, e]
    simp [HermitianModel.ofHermitian]
  · rw [formPoint_height h11.1 hdet.1]
    simp [HermitianModel.ofHermitian]

/-- A Hermitian matrix of size two with positive last entry and determinant is positive definite. -/
private theorem posDef_of_pos (hH : H.IsHermitian) (h11 : 0 < (H 1 1).re) (hdet : 0 < H.det.re) :
    H.PosDef := by
  have hs := Real.sqrt_pos.2 hdet
  obtain ⟨g, hg⟩ := Canon.UpperHalfSpace3.exists_smul_eq_default (formPoint H)
  have h1 : (default : Canon.UpperHalfSpace3).toHermitian = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Canon.UpperHalfSpace3.toHermitian, default]
  have e := toHermitian_formPoint hH h11 hdet
  rw [← inv_smul_eq_iff.2 hg.symm, Canon.UpperHalfSpace3.toHermitian_smul, h1, mul_one,
    eq_inv_smul_iff₀ hs.ne'] at e
  rw [← e]
  refine PosDef.smul (PosDef.mul_conjTranspose_self _ (vecMul_injective_of_isUnit ?_)) hs
  exact (isUnit_iff_isUnit_det _).2 (by rw [(g⁻¹).2]; exact isUnit_one)

/-- For a Hermitian matrix that is not positive definite, which officially represents no point, the
proofs take the point `(0, 1)`. -/
theorem formPoint_of_not_posDef (hH : H.IsHermitian) (h : ¬ H.PosDef) :
    formPoint H = ⟨0, 1, one_pos⟩ :=
  dif_neg fun h' => h (posDef_of_pos hH h'.1 h'.2)

end Published2.Links.HermitianModel

end
