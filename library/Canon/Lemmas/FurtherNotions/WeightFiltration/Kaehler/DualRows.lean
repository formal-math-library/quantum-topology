/-
The coframe of a point of a complex Grassmannian that is dual to given vectors.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration
import Canon.Lemmas.FurtherTheory.Grassmannian.RegularMap
import Canon.Lemmas.Grassmannian.NonsingularPair

/-!
# Dual rows

A point `W` of a Grassmannian has, for vectors `w` with a non-zero Plücker coordinate, exactly one
coframe dual to `w`.  Its entries are quotients of Plücker coordinates, so it depends
holomorphically on any coframe of `W`.

## Main definitions

* `FurtherNotions.WeightFiltration.dualRows w A`: the coframe dual to `w` from the coframe `A`.
-/

open Module Module.Grassmannian Set Topology

namespace FurtherNotions.WeightFiltration

variable {n c : ℕ}

/-- The rows of the coframe dual to the vectors `w`, computed from the rows `A` of any coframe of
the same point. -/
noncomputable def dualRows (w A : Fin c → Fin n → ℂ) : Fin c → Fin n → ℂ := fun i j =>
  pluckerCoord (rowForm A) (Function.update w i (Pi.single j 1)) / pluckerCoord (rowForm A) w

/-- The linear form of a row is the sum of its entries times the coordinates. -/
theorem rowForm_apply {ι : Type} (A : ι → Fin n → ℂ) (i : ι) (u : Fin n → ℂ) :
    rowForm A i u = ∑ j, A i j * u j := by
  simp [rowForm]

/-- The value of the linear form of a row at a vector of the standard basis is an entry of the row.
-/
theorem rowForm_single {ι : Type} (A : ι → Fin n → ℂ) (i : ι) (j : Fin n) :
    rowForm A i (Pi.single j 1) = A i j := by
  simp [rowForm_apply, Pi.single_apply]

variable {W : Grassmannian ℂ (Fin n → ℂ) c} {w A A' : Fin c → Fin n → ℂ}

/-- The rows dual to `w` are a coframe of the same point. -/
theorem isCoframe_dualRows (hA : W.IsCoframe (rowForm A)) (hw : pluckerCoord (rowForm A) w ≠ 0) :
    W.IsCoframe (rowForm (dualRows w A)) := by
  rw [rowForm_eq_rowForms]
  exact FurtherTheory.isCoframe_rowForms_pluckerCoord hA hw

/-- The dual rows depend only on the point. -/
theorem dualRows_eq_dualRows (w : Fin c → Fin n → ℂ) (hA : W.IsCoframe (rowForm A))
    (hA' : W.IsCoframe (rowForm A')) : dualRows w A = dualRows w A' := by
  obtain ⟨k, hk⟩ := hA.pluckerCoord_proportional hA'
  have hk0 : k ≠ 0 := fun h0 => by
    obtain ⟨v, hv⟩ := hA'.exists_pluckerCoord_ne_zero
    exact hv (by rw [hk, h0, zero_mul])
  funext i j
  rw [dualRows, dualRows, hk, hk, mul_div_mul_left _ _ hk0]

/-- Rows that are dual to `w` are the dual rows. -/
theorem dualRows_eq_self (h : ∀ i k, rowForm A i (w k) = if i = k then 1 else 0) :
    dualRows w A = A := by
  have h1 : (Matrix.of fun i k => rowForm A i (w k)) = 1 := by
    ext i k
    rw [Matrix.of_apply, h, Matrix.one_apply]
  funext i j
  rw [dualRows, pluckerCoord_update, h1, Matrix.cramer_one, pluckerCoord, h1, Matrix.det_one,
    div_one]
  exact rowForm_single A i j

/-- The dual rows are dual to `w`. -/
theorem rowForm_dualRows (hw : pluckerCoord (rowForm A) w ≠ 0) (i k : Fin c) :
    rowForm (dualRows w A) i (w k) = if i = k then 1 else 0 := by
  have hlin : ∀ u, rowForm (dualRows w A) i u =
      pluckerCoord (rowForm A) (Function.update w i u) / pluckerCoord (rowForm A) w := by
    intro u
    let L : (Fin n → ℂ) →ₗ[ℂ] ℂ := (pluckerCoord (rowForm A) w)⁻¹ • (LinearMap.proj i ∘ₗ
      Matrix.cramer (Matrix.of fun i k => rowForm A i (w k)) ∘ₗ LinearMap.pi (rowForm A))
    have hL : ∀ u, L u =
        pluckerCoord (rowForm A) (Function.update w i u) / pluckerCoord (rowForm A) w := fun u => by
      rw [pluckerCoord_update, div_eq_inv_mul]
      rfl
    rw [← hL]
    refine LinearMap.congr_fun ((Pi.basisFun ℂ (Fin n)).ext fun j => ?_) u
    rw [Pi.basisFun_apply, rowForm_single, hL]
    rfl
  rw [hlin]
  split_ifs with hik
  · subst hik
    rw [Function.update_eq_self, div_self hw]
  · rw [pluckerCoord, Matrix.det_zero_of_column_eq hik fun j => by
      simp [Function.update_of_ne (Ne.symm hik)], zero_div]

/-- The Plücker coordinates depend holomorphically on the rows. -/
theorem differentiable_pluckerCoord_rowForm (v : Fin c → Fin n → ℂ) :
    Differentiable ℂ fun A : Fin c → Fin n → ℂ => pluckerCoord (rowForm A) v := by
  simp only [pluckerCoord, Matrix.det_apply', Matrix.of_apply, rowForm_apply]
  fun_prop

/-- The dual rows depend holomorphically on the coframe. -/
theorem differentiableAt_dualRows (hw : pluckerCoord (rowForm A) w ≠ 0) :
    DifferentiableAt ℂ (dualRows w) A := by
  refine differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => ?_
  simp only [dualRows, div_eq_mul_inv]
  exact (differentiable_pluckerCoord_rowForm _ A).fun_mul
    ((differentiable_pluckerCoord_rowForm w A).fun_inv hw)

end FurtherNotions.WeightFiltration
