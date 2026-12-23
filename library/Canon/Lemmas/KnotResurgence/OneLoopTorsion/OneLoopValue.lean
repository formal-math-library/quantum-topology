/-
The one-loop invariant in a decoration.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.TetDet
import Canon.Lemmas.ThreeDIndex.CuspKernel

/-!
# The one-loop invariant in a decoration

With shapes read from a decoration, the Neumann–Zagier matrix of the one-loop invariant is the
scaled gluing matrix with each column divided by a product of areas, and a flattening turns the
correcting monomial into the quotient by the areas of the edges.

## Main results

* `TuraevViro.GluedTetrahedra.Decoration.sum_pairProd`: the three products add up to zero.
* `TuraevViro.GluedTetrahedra.Decoration.oneLoopInvariant_sq`: the invariant squared.
-/

noncomputable section

open Finset Matrix Hyperbolic Hyperbolic.Spinor

namespace TuraevViro.GluedTetrahedra.Decoration

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (D : T.Decoration)

/-- The three products of areas add up to zero. -/
theorem sum_pairProd (t : T.Tet) : ∑ j, D.pairProd t j = 0 := by
  simp only [Fin.sum_univ_three, pairProd, w, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  simp only [omega]
  ring

/-- The products of areas do not vanish. -/
theorem pairProd_ne_zero (t : T.Tet) (j : Fin 3) : D.pairProd t j ≠ 0 := by
  fin_cases j <;> exact mul_ne_zero (D.w_ne t (by decide)) (D.w_ne t (by decide))

/-- The square of a product of areas at two opposite edges. -/
theorem pairProd_sq (t : T.Tet) (j : Fin 3) :
    D.pairProd t j ^ 2 = D.edgeAreaSq (T.joinEdge t 0 (![1, 2, 3] j)) *
      D.edgeAreaSq (T.joinEdge t (![2, 1, 1] j) (![3, 3, 2] j)) := by
  rw [D.edgeAreaSq_joinEdge t (by revert j; decide), D.edgeAreaSq_joinEdge t (by revert j; decide)]
  fin_cases j
  · exact mul_pow _ _ 2
  · show (D.w t 0 2 * D.w t 3 1) ^ 2 = D.w t 0 2 ^ 2 * D.w t 1 3 ^ 2
    rw [D.w_swap t 1 3]
    ring
  · exact mul_pow _ _ 2

/-- The squared areas of the edges do not vanish. -/
theorem edgeAreaSq_ne_zero (e : T.Edge) : D.edgeAreaSq e ≠ 0 := by
  obtain ⟨t, a, b, hab, rfl⟩ := T.exists_joinEdge e
  rw [D.edgeAreaSq_joinEdge t hab]
  exact pow_ne_zero _ (D.w_ne t hab)

/-- The monomial of a flattening in the products of areas, squared. -/
theorem prod_pairProd_zpow_sq (f : T.Tet → Fin 3 → ℤ)
    (hf : ∀ e, ∑ t, ∑ j, (T.edgeCount e t j : ℤ) * f t j = 2) :
    (∏ t, ∏ j, D.pairProd t j ^ f t j) ^ 2 = (∏ e, D.edgeAreaSq e) ^ 2 := by
  classical
  have hzs : ∀ (x : ℂ), x ≠ 0 → ∀ {α : Type} (S : Finset α) (g : α → ℤ),
      ∏ a ∈ S, x ^ g a = x ^ ∑ a ∈ S, g a := by
    intro x hx α S g
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => rw [prod_insert ha, sum_insert ha, zpow_add₀ hx, ih]
  have hcount : ∀ (t : T.Tet) (j : Fin 3), (∏ e, D.edgeAreaSq e ^ T.edgeCount e t j) =
      D.edgeAreaSq (T.joinEdge t 0 (![1, 2, 3] j)) *
        D.edgeAreaSq (T.joinEdge t (![2, 1, 1] j) (![3, 3, 2] j)) := by
    intro t j
    show _ = D.edgeAreaSq (T.edge t (TetEdge.join 0 (![1, 2, 3] j))) *
      D.edgeAreaSq (T.edge t (TetEdge.join (![2, 1, 1] j) (![3, 3, 2] j)))
    rw [← prod_pair (f := fun s => D.edgeAreaSq (T.edge t s))
      (show TetEdge.join 0 (![1, 2, 3] j) ≠ TetEdge.join (![2, 1, 1] j) (![3, 3, 2] j) by
        revert j; decide), ← TetEdge.filter_parameterIndex,
      ← prod_fiberwise (univ.filter fun s : TetEdge => s.parameterIndex = j) (T.edge t)]
    refine prod_congr rfl fun e _ => ?_
    rw [prod_congr rfl fun s hs => by rw [(mem_filter.1 hs).2], prod_const, filter_filter,
      edgeCount]
    congr 2
    exact filter_congr fun s _ => and_comm
  calc (∏ t, ∏ j, D.pairProd t j ^ f t j) ^ 2
      = ∏ t, ∏ j, ∏ e, D.edgeAreaSq e ^ ((T.edgeCount e t j : ℤ) * f t j) := by
        simp only [← prod_pow]
        refine prod_congr rfl fun t _ => prod_congr rfl fun j _ => ?_
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, D.pairProd_sq t j,
          ← hcount t j, ← prod_zpow]
        exact prod_congr rfl fun e _ => by rw [zpow_mul, zpow_natCast]
    _ = ∏ e, D.edgeAreaSq e ^ (2 : ℤ) := by
        rw [prod_congr rfl fun t _ => prod_comm (s := univ) (t := (univ : Finset T.Edge)),
          prod_comm]
        refine prod_congr rfl fun e _ => ?_
        rw [← hf e]
        simp only [hzs _ (D.edgeAreaSq_ne_zero e)]
    _ = (∏ e, D.edgeAreaSq e) ^ 2 := by simp [← prod_pow]

open Classical in
/-- **The one-loop invariant of the shapes of a decoration**, squared. -/
theorem oneLoopInvariant_sq {ι : Type*} (e : T.Tet ≃ T.Edge) (r : ι ↪ T.Tet)
    (L : ι → T.CuspLoop) {z : T.Tet → ℂ}
    (hz : ∀ t, z t = -(D.pairProd t 1 / D.pairProd t 2)) (f : T.Tet → Fin 3 → ℤ)
    (hf₁ : ∀ t, ∑ j, f t j = 1)
    (hf₂ : ∀ x, ∑ t, ∑ j, (T.edgeCount x t j : ℤ) * f t j = 2) :
    T.oneLoopInvariant e r L z f ^ 2 =
      ((D.scaledMatrix e r L).det / (2 * ∏ x, D.edgeAreaSq x)) ^ 2 := by
  have hz'' : ∀ t, 1 - 1 / z t = -(D.pairProd t 0 / D.pairProd t 1) := fun t => by
    have h := D.sum_pairProd t
    rw [Fin.sum_univ_three] at h
    have h1 := D.pairProd_ne_zero t 1
    rw [hz]
    field_simp
    linear_combination h
  have hA : ((T.gluingMatrix e r L 2 - T.gluingMatrix e r L 1).map (Int.cast : ℤ → ℂ) *
        diagonal (fun t => (z t)⁻¹) +
      (T.gluingMatrix e r L 0 - T.gluingMatrix e r L 1).map (Int.cast : ℤ → ℂ) *
        diagonal (fun t => 1 - 1 / z t)) * diagonal (fun t => -D.pairProd t 1) =
      D.scaledMatrix e r L := by
    ext i t
    have h := D.sum_pairProd t
    rw [Fin.sum_univ_three] at h
    have h1 := D.pairProd_ne_zero t 1
    simp only [Matrix.mul_diagonal, Matrix.add_apply, Matrix.map_apply, Matrix.sub_apply,
      scaledMatrix, scaledRow, Matrix.of_apply, Fin.sum_univ_three, hz'' t, Int.cast_sub]
    rw [hz t]
    have h2 := D.pairProd_ne_zero t 2
    field_simp
    linear_combination (-(T.gluingMatrix e r L 1 i t : ℂ)) * h
  have hdet := congrArg Matrix.det hA
  rw [det_mul, det_diagonal] at hdet
  have hmono : ∀ t, (z t ^ f t 2 * (1 - 1 / z t) ^ (-f t 0)) ^ 2 *
      (∏ j, D.pairProd t j ^ f t j) ^ 2 = (-D.pairProd t 1) ^ 2 := fun t => by
    have h0 := D.pairProd_ne_zero t 0
    have h1 := D.pairProd_ne_zero t 1
    have h2 := D.pairProd_ne_zero t 2
    have hsum := hf₁ t
    rw [Fin.sum_univ_three] at hsum
    rw [hz'', hz t, Fin.prod_univ_three, show f t 1 = 1 - f t 0 - f t 2 by omega,
      zpow_sub₀ h1, zpow_sub₀ h1, zpow_one, zpow_neg, neg_sq]
    simp only [← neg_one_mul (_ / _), mul_zpow, div_zpow]
    have e : ∀ m : ℤ, ((-1 : ℂ) ^ m) ^ 2 = 1 := fun m => by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
    simp only [mul_pow, div_pow, inv_pow, e, one_mul]
    field_simp
  rw [oneLoopInvariant, div_pow, div_pow, mul_pow, mul_pow, ← prod_pow,
    ← D.prod_pairProd_zpow_sq f hf₂, ← prod_pow]
  have h2 : ∏ t, (z t ^ f t 2 * (1 - 1 / z t) ^ (-f t 0)) ^ 2 *
      (∏ j, D.pairProd t j ^ f t j) ^ 2 = ∏ t, (-D.pairProd t 1) ^ 2 :=
    prod_congr rfl fun t _ => hmono t
  rw [prod_mul_distrib] at h2
  rw [← hdet, mul_pow, ← prod_pow]
  have hne : ∏ t, (∏ j, D.pairProd t j ^ f t j) ^ 2 ≠ 0 := prod_ne_zero_iff.2 fun t _ =>
    pow_ne_zero _ (prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (D.pairProd_ne_zero t j))
  rw [← h2, ← mul_assoc, mul_div_mul_right _ _ hne]

end TuraevViro.GluedTetrahedra.Decoration

end
