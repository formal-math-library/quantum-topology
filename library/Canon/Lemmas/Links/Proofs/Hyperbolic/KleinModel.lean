/-
The projective model of hyperbolic space: the two definitions agree.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.Centraliser
import Canon.Published3.Hyperbolic.ProjectiveModel

/-!
# The projective model of hyperbolic space: the two definitions agree

A point of the hyperboloid over a vector `v` has the time coordinate `√(1 + |v|²)`, so the vectors
of `ℝⁿ` are coordinates on the sheet. `Published3.Hyperbolic.projectiveModel` is the central
projection of the sheet to the open unit ball, and `Hyperbolic.HyperboloidCoord.klein` is the same
map in these coordinates.

## Main definitions

* `Published.Links.KleinModel.sheetCoord`: the coordinates on the sheet.

## Main results

* `Published.Links.KleinModel.projectiveModel_eq`: the two projections agree.
* `Published.Links.KleinModel.map_klein`: the same in any Euclidean space of dimension `n`.
-/

noncomputable section

open Hyperbolic.HyperboloidCoord Hyperboloid

namespace Published.Links.KleinModel

variable {n : ℕ}

/-- The point of Minkowski space over the vector `v`, with the time coordinate `√(1 + |v|²)`, lies
on the sheet. -/
theorem cons_time_mem (v : EuclideanSpace ℝ (Fin n)) :
    (Fin.cons (time v) v.ofLp : Fin (n + 1) → ℝ) ∈ sheet n := by
  refine ⟨?_, time_pos v⟩
  rw [Published3.Hyperbolic.lorentzForm_eq, Fin.cons_zero, time_sq, EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.cons_succ]
  ring

/-- The spatial coordinates on the sheet of the hyperboloid. They determine the time coordinate and
take every value. -/
def sheetCoord : sheet n ≃ EuclideanSpace ℝ (Fin n) where
  toFun X := WithLp.toLp 2 fun i => (X : Fin (n + 1) → ℝ) i.succ
  invFun v := ⟨_, cons_time_mem v⟩
  left_inv X := by
    refine Subtype.ext (funext (Fin.cases ?_ fun _ => rfl))
    have h := X.2.1
    rw [Published3.Hyperbolic.lorentzForm_eq] at h
    refine Real.sqrt_eq_iff_eq_sq (by positivity) X.2.2.le |>.2 ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    linarith
  right_inv _ := rfl

/-- **The two central projections agree**: the map `Published3.Hyperbolic.projectiveModel` of the
sheet to the open unit ball is the map `Hyperbolic.HyperboloidCoord.klein` in the spatial
coordinates on the sheet. -/
theorem projectiveModel_eq (X : sheet n) :
    (Published3.Hyperbolic.projectiveModel n X : EuclideanSpace ℝ (Fin n)) =
      klein (sheetCoord X) := by
  obtain ⟨v, rfl⟩ := sheetCoord.symm.surjective X
  rfl

/-- In any Euclidean space `E` of dimension `n`, identified with `ℝⁿ` by a linear isometry, the map
`Hyperbolic.HyperboloidCoord.klein` is `Published3.Hyperbolic.projectiveModel`. -/
theorem map_klein {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (v : E) :
    e (klein v) = Published3.Hyperbolic.projectiveModel n (sheetCoord.symm (e v)) := by
  rw [projectiveModel_eq, Equiv.apply_symm_apply, klein, klein, map_smul, time, time, e.norm_map]

end Published.Links.KleinModel
