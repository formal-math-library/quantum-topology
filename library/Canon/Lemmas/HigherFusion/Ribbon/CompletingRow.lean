import Canon.Lemmas.HigherFusion.Ribbon.RowPairs
import Canon.Lemmas.HigherFusion.Ribbon.ThirdRow

/-!
# Completing two rows to a frame

Two rows that end at the standard ones are completed by third rows that depend continuously on them,
start at a given row and make the determinant positive after time zero.

## Main definitions

* `HigherFusion.thirdRow d R t`: the third row at the time `t`, for the rows `R` and the given row
  `d`.
-/

open scoped Matrix

noncomputable section

namespace HigherFusion

/-- A third row that completes the rows `R` at the time `t` to a frame: the row on the segment from
`d` to the standard one, moved along the cross product of `R` as far as the orientation asks. -/
def thirdRow (d : Fin 3 → ℝ) (R : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  (1 - t) • d + t • (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 +
    ((max 0 (-(((1 - t) • d + t • (1 : Matrix (Fin 3) (Fin 3) ℝ) 2) ⬝ᵥ rowCross R)) +
      t * (1 - t)) / (rowCross R ⬝ᵥ rowCross R)) • rowCross R

/-- The determinant with this third row. -/
theorem det_thirdRow (d : Fin 3 → ℝ) {R : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ}
    (hR : 0 < rowCross R ⬝ᵥ rowCross R) (t : ℝ) :
    (frameMatrix R (thirdRow d R t)).det =
      max 0 (((1 - t) • d + t • (1 : Matrix (Fin 3) (Fin 3) ℝ) 2) ⬝ᵥ rowCross R) + t * (1 - t) := by
  rw [det_frameMatrix, thirdRow, add_dotProduct, smul_dotProduct _ (rowCross R), smul_eq_mul,
    div_mul_cancel₀ _ hR.ne', ← add_assoc]
  congr 1
  generalize ((1 - t) • d + t • (1 : Matrix (Fin 3) (Fin 3) ℝ) 2) ⬝ᵥ rowCross R = a
  rcases le_total 0 a with h | h
  · rw [max_eq_left (neg_nonpos.2 h), max_eq_right h, add_zero]
  · rw [max_eq_right (neg_nonneg.2 h), max_eq_left h, add_neg_cancel]

/-- The third row at the time zero. -/
theorem thirdRow_zero {d : Fin 3 → ℝ} {R : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ}
    (h : 0 ≤ d ⬝ᵥ rowCross R) : thirdRow d R 0 = d := by
  simp [thirdRow, h]

/-- The third row of the unit matrix is the cross product of the others. -/
theorem rowCross_planeRows_one :
    rowCross (planeRows 1) = (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 := by
  rw [show (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 = Pi.single 2 1 from
    funext fun _ => Matrix.one_eq_pi_single]
  ext i
  fin_cases i <;> simp [rowCross, planeRows_apply, cross_apply]

/-- It has length one. -/
theorem one_two_dotProduct :
    (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 ⬝ᵥ (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 = 1 := by
  simp [dotProduct, Matrix.one_apply]

/-- The third row at the time one. -/
theorem thirdRow_one (d : Fin 3 → ℝ) :
    thirdRow d (planeRows 1) 1 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 := by
  simp [thirdRow, rowCross_planeRows_one, one_two_dotProduct]

/-- The third row is continuous. -/
theorem continuousOn_thirdRow : ContinuousOn
    (fun z : (Fin 3 → ℝ) × ((Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ) × ℝ => thirdRow z.1 z.2.1 z.2.2)
      {z | 0 < rowCross z.2.1 ⬝ᵥ rowCross z.2.1} := by
  let b (z : (Fin 3 → ℝ) × ((Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ) × ℝ) : Fin 3 → ℝ :=
    (1 - z.2.2) • z.1 + z.2.2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) 2
  have hb : Continuous b := by fun_prop
  have hc : Continuous fun z : (Fin 3 → ℝ) × ((Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ) × ℝ =>
      rowCross z.2.1 := continuous_rowCross.comp (by fun_prop)
  have hm : Continuous fun z => max 0 (-(b z ⬝ᵥ rowCross z.2.1)) + z.2.2 * (1 - z.2.2) :=
    (continuous_const.max (hb.dotProduct hc).neg).add (by fun_prop)
  have hq : ContinuousOn (fun z => (max 0 (-(b z ⬝ᵥ rowCross z.2.1)) + z.2.2 * (1 - z.2.2)) /
      (rowCross z.2.1 ⬝ᵥ rowCross z.2.1)) {z | 0 < rowCross z.2.1 ⬝ᵥ rowCross z.2.1} :=
    hm.continuousOn.div (hc.dotProduct hc).continuousOn fun z hz => ne_of_gt hz
  exact hb.continuousOn.add (hq.smul hc.continuousOn)

/-- The cross product of the first two rows of a matrix. -/
theorem rowCross_planeRows (A : Matrix (Fin 3) (Fin 3) ℝ) :
    rowCross (planeRows A) = A 0 ⨯₃ A 1 := by
  simp [rowCross, planeRows_apply]

/-- The cross product of rows that are independent is not zero. -/
theorem rowCross_planeRows_pos {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ v : Fin 3 → ℝ, v 2 = 0 → v ᵥ* A = 0 → v = 0) :
    0 < rowCross (planeRows A) ⬝ᵥ rowCross (planeRows A) := by
  have hne : rowCross (planeRows A) ≠ 0 := by
    rw [rowCross_planeRows, crossProduct_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff]
    intro s t hst
    have := h ![s, t, 0] rfl (by
      rw [← hst]
      ext j
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three])
    exact ⟨congrFun this 0, congrFun this 1⟩
  exact dotProduct_self_pos hne

/-- Matrices that act alike on horizontal vectors have the same first two rows. -/
theorem planeRows_eq_of_vecMul {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ v : Fin 3 → ℝ, v 2 = 0 → v ᵥ* A = v ᵥ* B) : planeRows A = planeRows B := by
  ext w i
  have h1 := h (Pi.single i.castSucc 1) (by fin_cases i <;> simp)
  rw [Matrix.single_one_vecMul, Matrix.single_one_vecMul] at h1
  exact congrArg (· ⬝ᵥ w) h1

/-- On horizontal vectors only the first two rows count. -/
theorem vecMul_frameMatrix {v : Fin 3 → ℝ} (hv : v 2 = 0) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (r : Fin 3 → ℝ) : v ᵥ* frameMatrix (planeRows A) r = v ᵥ* A := by
  ext j
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, hv, frameMatrix_eq, planeRows_apply]

end HigherFusion

end
