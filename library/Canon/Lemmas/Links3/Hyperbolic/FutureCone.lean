/-
Elementary properties of the future cone of Minkowski space.
-/
import Canon.Lemmas.Minkowski.TimelikeCone
import Canon.Published3.Hyperbolic.FutureCone

/-!
# Elementary properties of the future cone

The future cone of `ℝⁿ⁺¹` is convex, and it contains the points of the hyperboloid. A future vector
divided by the root of minus its square is a point of the hyperboloid.
-/

open Hyperboloid

namespace Published3.Hyperbolic

variable {n : ℕ}

/-- The value of the form at a vector, with the time coordinate apart. -/
theorem lorentzForm_eq (X : Fin (n + 1) → ℝ) :
    lorentzForm n X = ∑ i : Fin n, X i.succ ^ 2 - X 0 ^ 2 := by
  simp only [lorentzForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_succ,
    Fin.succ_ne_zero, ↓reduceIte, smul_eq_mul, neg_one_mul, one_mul]
  rw [add_comm, ← sub_eq_add_neg, pow_two]
  simp only [pow_two]

/-- The form is the negative of the square in Minkowski space with the signature `(1, n)`. -/
theorem lorentzForm_eq_neg_form (X : Fin (n + 1) → ℝ) :
    lorentzForm n X = -MinkowskiSpace.form (n + 1) X X := by
  rw [lorentzForm_eq, MinkowskiSpace.form_self_succ, neg_sub]

/-- The form is continuous. -/
theorem continuous_lorentzForm : Continuous fun X : Fin (n + 1) → ℝ => lorentzForm n X := by
  simp only [lorentzForm_eq]
  fun_prop

/-- A vector lies in the future cone if and only if the Euclidean length of its spatial part is less
than its time coordinate. -/
theorem mem_futureCone_iff_norm_lt {X : Fin (n + 1) → ℝ} :
    X ∈ futureCone n ↔ ‖(WithLp.toLp 2 fun i => X i.succ : EuclideanSpace ℝ (Fin n))‖ < X 0 := by
  have h : lorentzForm n X < 0 ↔ ∑ i : Fin n, X i.succ ^ 2 < X 0 ^ 2 := by
    rw [lorentzForm_eq, sub_neg]
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  refine ⟨fun hX => (Real.sqrt_lt' hX.2).2 (h.1 hX.1), fun hX => ?_⟩
  have h0 : 0 < X 0 := (Real.sqrt_nonneg _).trans_lt hX
  exact ⟨h.2 ((Real.sqrt_lt' h0).1 hX), h0⟩

/-- The future cone is convex. -/
theorem convex_futureCone : Convex ℝ (futureCone n) := by
  intro X hX Y hY a b ha hb hab
  rw [mem_futureCone_iff_norm_lt] at hX hY ⊢
  refine (norm_add_le (a • (WithLp.toLp 2 fun i => X i.succ : EuclideanSpace ℝ (Fin n)))
    (b • WithLp.toLp 2 fun i : Fin n => Y i.succ)).trans_lt ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    linarith
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hX ha')
      (mul_le_mul_of_nonneg_left hY.le hb)

/-- The points of hyperbolic space lie in the future cone. -/
theorem sheet_subset_futureCone : sheet n ⊆ futureCone n := fun x hx =>
  ⟨by rw [hx.1]; exact neg_one_lt_zero, hx.2⟩

/-- A future vector, divided by the root of minus its square, is a point of the hyperboloid. -/
theorem inv_sqrt_smul_mem_sheet {X : Fin (n + 1) → ℝ} (hX : X ∈ futureCone n) :
    (√(-lorentzForm n X))⁻¹ • X ∈ sheet n := by
  refine ⟨?_, mul_pos (inv_pos.2 (Real.sqrt_pos.2 (neg_pos.2 hX.1))) hX.2⟩
  rw [QuadraticMap.map_smul, smul_eq_mul, ← mul_inv, Real.mul_self_sqrt (neg_pos.2 hX.1).le,
    inv_neg, neg_mul, inv_mul_cancel₀ hX.1.ne]

/-- In the future cone the time coordinate is greater than each of the others. -/
theorem lt_of_mem_futureCone {X : Fin (n + 1) → ℝ} (hX : X ∈ futureCone n) (i : Fin n) :
    X i.succ < X 0 := by
  have h : X i.succ ^ 2 ≤ ∑ j : Fin n, X j.succ ^ 2 :=
    Finset.single_le_sum (f := fun j : Fin n => X j.succ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  have h1 := hX.1
  rw [lorentzForm_eq] at h1
  exact lt_of_pow_lt_pow_left₀ 2 hX.2.le (by linarith)

end Published3.Hyperbolic
