/-
The point of hyperbolic space on the ray of a vector of the future cone.
-/
import Canon.Lemmas.Links2.Proofs.Hyperbolic.FormPoint
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.HermitianMean
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.ConeLift

/-!
# The point of a ray

The proofs about smearing give Hermitian matrices of size two by four real coordinates. They send a
vector of the interior `Canon.UpperHalfSpace3.timelike` of the future cone to the point of
hyperbolic space on its ray, `Canon.UpperHalfSpace3.rayPoint`. The matrices of these vectors are
the positive definite ones, and the point is the official one that the matrix represents,
`Published2.HermitianModel.ofHermitian`.

## Main results

* `Published2.Links.HermitianModel.posDef_coordForm_iff`
* `Published2.Links.HermitianModel.rayPoint_eq_toOther_ofHermitian`
-/

open Canon.UpperHalfSpace3 Hyperbolic.UpperHalfSpace
open scoped ComplexOrder

namespace Published2.Links.HermitianModel

/-- The vectors of the interior of the future cone are those with a positive definite Hermitian
matrix. -/
theorem posDef_coordForm_iff {x : Fin 4 → ℝ} : (coordForm x).PosDef ↔ x ∈ timelike := by
  constructor
  · intro h
    refine ⟨by simpa [coordForm] using h.diag_pos (i := 1), ?_⟩
    have := (Complex.pos_iff.1 h.det_pos).1
    simp [coordForm, Matrix.det_fin_two] at this
    linarith
  · intro hx
    have h := (posDef_toHermitian (rayPoint x)).smul (Real.sqrt_pos.2 (formInner_self_pos hx))
    have e : formCoords (√(formInner x x) • (rayPoint x).toHermitian) = x := by
      conv_rhs => rw [eq_smul_lorentzPoint hx]
      ext k
      fin_cases k <;> simp [formCoords, lorentzPoint]
    rwa [← coordForm_formCoords h.1, e] at h

/-- **The point of a ray is the official point of its Hermitian matrices**, for every vector of the
interior of the future cone. -/
theorem rayPoint_eq_toOther_ofHermitian {x : Fin 4 → ℝ} (hx : x ∈ timelike) :
    rayPoint x = toOther (HermitianModel.ofHermitian (coordForm x) (posDef_coordForm_iff.2 hx)) :=
  formPoint_eq_toOther_ofHermitian _

/-- For every other vector, which officially represents no point, the proofs take the point
`(0, 1)`. -/
theorem rayPoint_of_notMem {x : Fin 4 → ℝ} (hx : x ∉ timelike) : rayPoint x = ⟨0, 1, one_pos⟩ :=
  formPoint_of_not_posDef (isHermitian_coordForm x) (mt posDef_coordForm_iff.1 hx)

end Published2.Links.HermitianModel
