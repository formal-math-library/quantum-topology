/-
Anti-self-dual two-forms in dimension four in the coordinates of any frame.
-/
import Canon.Lemmas.Gauge.CurvatureEstimates.AntiSelfDual
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Rotation
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Anti-self-duality in other frames

A two-form that is anti-self-dual in one frame satisfies in another frame an equation with the
matrix of scalar products of the second frame and the determinant of the change of frame.

## Main results

* `FurtherProofs.PropertyP.rotated_dualForm_rotated`: the dual of a form in another frame.
* `FurtherProofs.PropertyP.det_smul_rotated_eq_neg_dualForm`: the equation of anti-self-duality.
-/

open Gauge.CurvatureEstimates
open scoped Matrix

noncomputable section

namespace FurtherProofs.PropertyP

/-- The determinant of four rows of the identity is the alternating symbol. -/
theorem det_submatrix_one (f : Fin 4 → Fin 4) :
    ((1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix f id).det =
      alternator (f 0) (f 1) (f 2) (f 3) := by
  have h : (Matrix.vandermonde fun i => ((f i : ℕ) : ℝ)).det =
      ((1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix f id).det *
        (Matrix.vandermonde fun i : Fin 4 => ((i : ℕ) : ℝ)).det := by
    rw [← Matrix.det_mul]
    congr 1
    ext i j
    simp [Matrix.mul_apply, Matrix.vandermonde, Matrix.one_apply]
  simp only [Matrix.det_vandermonde] at h
  norm_num [Fin.prod_univ_succ, show Fin.succ (2 : Fin 3) = 3 from rfl] at h
  rw [alternator]
  linear_combination (1 / 12 : ℝ) * -h

/-- The expansion of a determinant with rows repeated or exchanged. -/
theorem sum_alternator_mul (C : Matrix (Fin 4) (Fin 4) ℝ) (a b c d : Fin 4) :
    ∑ p, ∑ q, ∑ i, ∑ j, alternator p q i j * (C a p * C b q * C c i * C d j) =
      alternator a b c d * C.det := by
  set f : Fin 4 → Fin 4 := ![a, b, c, d]
  have h1 : (C.submatrix f id).det = alternator a b c d * C.det := by
    change _ = alternator (f 0) (f 1) (f 2) (f 3) * _
    rw [← det_submatrix_one f, ← Matrix.det_mul]
    congr 1
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [← h1]
  let L := (Matrix.detRowAlternating (R := ℝ) (n := Fin 4)).toMultilinearMap
  have h2 : C.submatrix f id = fun k => ∑ p, C (f k) p • (Pi.single p 1 : Fin 4 → ℝ) := by
    funext k p
    simp [Pi.single_apply]
  have h3 : (C.submatrix f id).det = ∑ r : Fin 4 → Fin 4,
      (∏ k, C (f k) (r k)) * alternator (r 0) (r 1) (r 2) (r 3) := by
    refine (congrArg L h2).trans ((L.map_sum _).trans (Finset.sum_congr rfl fun r _ => ?_))
    refine (L.map_smul_univ _ _).trans (congrArg _ ?_)
    rw [← det_submatrix_one r]
    refine congrArg Matrix.det (Matrix.ext fun k p => ?_)
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  let e : Fin 4 × Fin 4 × Fin 4 × Fin 4 ≃ (Fin 4 → Fin 4) :=
    ⟨fun x => ![x.1, x.2.1, x.2.2.1, x.2.2.2], fun r => (r 0, r 1, r 2, r 3), fun _ => rfl,
      fun r => funext fun k => by fin_cases k <;> rfl⟩
  rw [h3, ← e.sum_comp]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl
    fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.prod_univ_four, mul_comm]
  rfl

/-- Anti-self-dual forms are the negatives of their duals. -/
theorem dualForm_eq_neg_of_selfDual {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Fin 4 → Fin 4 → V} (hF : ∀ i j, F j i = -F i j) (h : ∀ i, selfDual F i = 0) :
    dualForm F = -F := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := dualForm_values hF
  have h1 : F 0 1 + F 2 3 = 0 := h 0
  have h2 : F 0 2 + F 3 1 = 0 := h 1
  have h3 : F 0 3 + F 1 2 = 0 := h 2
  have hD : ∀ p q, dualForm F q p = -dualForm F p q := fun p q => by
    have h (i j) : alternator q p i j = -alternator p q i j := by
      unfold alternator
      ring
    simp [dualForm, h, neg_div, neg_smul]
  have key : ∀ i j, dualForm F i j = -F i j → dualForm F j i = -F j i := fun i j h => by
    rw [hD, h, hF i j]
  have e1 := a1.trans (eq_neg_of_add_eq_zero_right h1)
  have e2 := a2.trans (eq_neg_of_add_eq_zero_right h2)
  have e3 := a3.trans (eq_neg_of_add_eq_zero_right h3)
  have e4 := a4.trans (eq_neg_of_add_eq_zero_left h1)
  have e5 := a5.trans (eq_neg_of_add_eq_zero_left h2)
  have e6 := a6.trans (eq_neg_of_add_eq_zero_left h3)
  have h0 : ∀ {X : Fin 4 → Fin 4 → V}, (∀ i j, X j i = -X i j) → ∀ i, X i i = 0 := fun hX i =>
    (smul_eq_zero_iff_right (two_ne_zero (α := ℝ))).1 (by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.2 (hX i i))
  funext i j
  show dualForm F i j = -F i j
  fin_cases i <;> fin_cases j <;>
    first
    | exact e1 | exact e2 | exact e3 | exact e4 | exact e5 | exact e6
    | exact key _ _ e1 | exact key _ _ e2 | exact key _ _ e3 | exact key _ _ e4
    | exact key _ _ e5 | exact key _ _ e6
    | exact (h0 hD _).trans (by rw [h0 hF, neg_zero])

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Two changes of frame. -/
theorem rotated_rotated (R S : Matrix (Fin 4) (Fin 4) ℝ) (F : Fin 4 → Fin 4 → V) :
    rotated R (rotated S F) = rotated (R * S) F := by
  funext i j
  have h1 : ∀ m n, (R * S) i m * (R * S) j n = ∑ k, ∑ l, R i k * R j l * (S k m * S l n) :=
    fun m n => by
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  simp only [rotated, h1, Finset.smul_sum, Finset.sum_smul, smul_smul]
  refine (Finset.sum_congr rfl fun k _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun m _ => Finset.sum_comm)).trans (Finset.sum_comm.trans
      (Finset.sum_congr rfl fun m _ => Finset.sum_comm))

theorem rotated_smul (R : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (F : Fin 4 → Fin 4 → V) :
    rotated R (c • F) = c • rotated R F := by
  funext i j
  simp only [rotated, Pi.smul_apply, Finset.smul_sum, smul_comm c]

theorem rotated_one (F : Fin 4 → Fin 4 → V) : rotated 1 F = F := by
  funext i j
  simp [rotated, Matrix.one_apply]

/-- The dual of a two-form in another frame. -/
theorem rotated_dualForm_rotated (C : Matrix (Fin 4) (Fin 4) ℝ) (F : Fin 4 → Fin 4 → V) :
    rotated C (dualForm (rotated Cᵀ F)) = C.det • dualForm F := by
  funext a b
  have key : ∀ T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → V,
      ∑ p, ∑ q, ∑ i, ∑ j, ∑ c, T p q i j c = ∑ c, ∑ p, ∑ q, ∑ i, ∑ j, T p q i j c := fun T =>
    (Finset.sum_congr rfl fun p _ => (Finset.sum_congr rfl fun q _ => (Finset.sum_congr rfl
      fun i _ => Finset.sum_comm).trans Finset.sum_comm).trans Finset.sum_comm).trans
        Finset.sum_comm
  simp only [rotated, dualForm, Pi.smul_apply, Finset.smul_sum, smul_smul]
  rw [key]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [key]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 := sum_alternator_mul C a b c d
  have h2 : C.det * (alternator a b c d / 2) = ∑ p, ∑ q, ∑ i, ∑ j,
      C a p * C b q * (alternator p q i j / 2 * (Cᵀ i c * Cᵀ j d)) := by
    rw [mul_div_assoc', mul_comm, ← h1]
    simp only [Finset.sum_div]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl
      fun i _ => Finset.sum_congr rfl fun j _ => by simp only [Matrix.transpose_apply]; ring
  rw [h2]
  simp only [Finset.sum_smul]

/-- **Anti-self-dual forms in coordinates.** -/
theorem det_smul_rotated_eq_neg_dualForm {C : Matrix (Fin 4) (Fin 4) ℝ} (hC : C.det ≠ 0)
    {F : Fin 4 → Fin 4 → V} (hF : dualForm F = -F) :
    C.det • rotated (Cᵀ * C)⁻¹ (rotated Cᵀ F) = -dualForm (rotated Cᵀ F) := by
  have hu : IsUnit C.det := hC.isUnit
  have h1 : (Cᵀ * C)⁻¹ * Cᵀ = C⁻¹ := by
    rw [Matrix.mul_inv_rev, mul_assoc, Matrix.nonsing_inv_mul _ (by rwa [Matrix.det_transpose]),
      mul_one]
  have h2 := congrArg (rotated C⁻¹) (rotated_dualForm_rotated C F)
  rw [rotated_rotated, Matrix.nonsing_inv_mul _ hu, rotated_one, hF, smul_neg, ← neg_smul,
    rotated_smul] at h2
  rw [rotated_rotated, h1, h2, neg_smul, neg_neg]

end FurtherProofs.PropertyP

end
