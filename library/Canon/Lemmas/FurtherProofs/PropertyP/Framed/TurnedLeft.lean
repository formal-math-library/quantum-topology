/-
Left multiplication of the form part by quaternions in a turned frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TurnedDeformation

/-!
# Left multiplication in a turned frame

A rotation `R` of the frame carries left multiplication of the form part by the quaternion `s` to
left multiplication by another quaternion, which depends on `s` by an automorphism of the
quaternions.  If `R` is `x ↦ p x q⁻¹` with unit quaternions `p` and `q`, it is `p s p⁻¹`.

## Main definitions

* `FurtherProofs.PropertyP.quaternionTurn R s`: this quaternion.

## Main results

* `FurtherProofs.PropertyP.formTurn_formLeft`, `FurtherProofs.PropertyP.valueTurn_formLeft`:
  left multiplication in the turned frame.
* `FurtherProofs.PropertyP.quaternionTurn_mul`: products.
-/

open scoped Quaternion Matrix

noncomputable section

namespace FurtherProofs.PropertyP

variable {R : Matrix (Fin 4) (Fin 4) ℝ}

/-- The quaternion to which `s` is carried by a rotation of the frame. -/
def quaternionTurn (R : Matrix (Fin 4) (Fin 4) ℝ) (s : ℍ[ℝ]) : ℍ[ℝ] :=
  let v := selfDualTurn R *ᵥ ![s.imI, s.imJ, s.imK]
  ⟨s.re, v 0, v 1, v 2⟩

/-- The matrix of left multiplication by a quaternion. -/
def leftMatrix (s : ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![s.re, -s.imI, -s.imJ, -s.imK; s.imI, s.re, -s.imK, s.imJ; s.imJ, s.imK, s.re, -s.imI;
    s.imK, -s.imJ, s.imI, s.re]

theorem formLeft_eq_formTurn (s : ℍ[ℝ]) : formLeft s = formTurn (leftMatrix s) := by
  ext a i : 2
  fin_cases i <;> simp [formLeft, formTurn_apply, leftMatrix, Fin.sum_univ_four] <;> abel

/-- Antisymmetric matrices agree if they do so on six entries. -/
private theorem eq_of_antisymm {G G' : Matrix (Fin 4) (Fin 4) ℝ} (hG : ∀ a b, G a b = -G b a)
    (hG' : ∀ a b, G' a b = -G' b a) (h0 : ∀ i : Fin 3, G 0 i.succ = G' 0 i.succ)
    (h1 : ∀ i : Fin 3, G (i + 1).succ (i + 2).succ = G' (i + 1).succ (i + 2).succ) : G = G' := by
  have hd (a) : G a a = G' a a := by linarith [hG a a, hG' a a]
  have hs {a b} (h : G a b = G' a b) : G b a = G' b a := by rw [hG, hG', h]
  ext a b
  fin_cases a <;> fin_cases b
  exacts [hd 0, h0 0, h0 1, h0 2, hs (h0 0), hd 1, h1 2, hs (h1 1), hs (h0 1), hs (h1 2), hd 2,
    h1 0, hs (h0 2), h1 1, hs (h1 0), hd 3]

/-- The matrices of left multiplications in the turned frame. -/
theorem mul_leftMatrix (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (s : ℍ[ℝ]) :
    R * leftMatrix s = leftMatrix (quaternionTurn R s) * R := by
  have hR' := (Matrix.mem_specialOrthogonalGroup_iff.1 hR).1
  let F : (Fin 3 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun w =>
    !![0, -w 0, -w 1, -w 2; w 0, 0, -w 2, w 1; w 1, w 2, 0, -w 0; w 2, -w 1, w 0, 0]
  have hF (w a b) : F w a b = -F w b a := by fin_cases a <;> fin_cases b <;> simp [F]
  have hF0 (w) (i : Fin 3) : F w 0 i.succ = -w i := by fin_cases i <;> rfl
  have hF1 (w) (i : Fin 3) : F w (i + 1).succ (i + 2).succ = -w i := by fin_cases i <;> rfl
  have hL (s : ℍ[ℝ]) : leftMatrix s = s.re • 1 + F ![s.imI, s.imJ, s.imK] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [leftMatrix, F]
  set v := ![s.imI, s.imJ, s.imK] with hv
  have hr (a b) : (R * F v * Rᵀ) a b = rotated R (F v) a b := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, rotated, Finset.sum_mul, smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have h1 : R * F v * Rᵀ = F (selfDualTurn R *ᵥ v) := by
    refine eq_of_antisymm (fun a b => ?_) (hF _) (fun i => ?_) fun i => ?_
    · simp only [hr, rotated_eq_sum_minor R (hF v), minor_swap (R a) (R b), neg_smul, ← neg_add,
        Finset.sum_neg_distrib]
    · rw [hr, rotated_eq_sum_minor R (hF v), hF0, Matrix.mulVec, dotProduct,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hF0, hF1, selfDualTurn, Matrix.of_apply, smul_eq_mul, smul_eq_mul]
      ring
    · rw [hr, rotated_eq_sum_minor R (hF v), hF1, Matrix.mulVec, dotProduct,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hF0, hF1, (minor_complement hR i j).1, (minor_complement hR i j).2, selfDualTurn,
        Matrix.of_apply, smul_eq_mul, smul_eq_mul]
      ring
  have h2 : R * leftMatrix s * Rᵀ = leftMatrix (quaternionTurn R s) := by
    have h3 : ![(quaternionTurn R s).imI, (quaternionTurn R s).imJ, (quaternionTurn R s).imK] =
        selfDualTurn R *ᵥ v := by
      ext i
      fin_cases i <;> rfl
    rw [hL, hL (quaternionTurn R s), h3, ← h1, mul_add, add_mul, mul_smul_comm, mul_one,
      smul_mul_assoc, (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1 hR']
    rfl
  rw [← h2, mul_assoc _ Rᵀ R, (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1 hR', mul_one]

theorem formTurn_mul (S T : Matrix (Fin 4) (Fin 4) ℝ) (a : FormSpace) :
    formTurn (S * T) a = formTurn S (formTurn T a) := by
  ext i : 1
  simp only [formTurn_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- **Left multiplication on one-forms in the turned frame.** -/
theorem formTurn_formLeft (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (s : ℍ[ℝ])
    (a : FormSpace) :
    formTurn R (formLeft s a) = formLeft (quaternionTurn R s) (formTurn R a) := by
  rw [formLeft_eq_formTurn, formLeft_eq_formTurn, ← formTurn_mul, ← formTurn_mul,
    mul_leftMatrix hR]

/-- **Left multiplication on the values of the deformation operator in the turned frame.** -/
theorem valueTurn_formLeft (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (s : ℍ[ℝ])
    (b : FormSpace) : formTurn (valueTurn R) (formLeft s b) =
      formLeft (quaternionTurn R s) (formTurn (valueTurn R) b) := by
  obtain ⟨a, rfl⟩ := isDiracSymbol_deformationSymbol.surjective 0 b
  rw [← deformationSymbol_formLeft, formTurn_deformationSymbol hR, formTurn_deformationSymbol hR]
  simp only [map_sum, map_smul, formTurn_formLeft hR, deformationSymbol_formLeft]

theorem leftMatrix_mul (s t : ℍ[ℝ]) : leftMatrix (s * t) = leftMatrix s * leftMatrix t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [leftMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- **The quaternions of a turned frame multiply.** -/
theorem quaternionTurn_mul (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (s t : ℍ[ℝ]) :
    quaternionTurn R (s * t) = quaternionTurn R s * quaternionTurn R t := by
  have h1 : leftMatrix (quaternionTurn R (s * t)) * R =
      leftMatrix (quaternionTurn R s * quaternionTurn R t) * R := by
    rw [← mul_leftMatrix hR, leftMatrix_mul, leftMatrix_mul, ← mul_assoc, mul_leftMatrix hR,
      mul_assoc, mul_leftMatrix hR, mul_assoc]
  have h2 := congrArg (fun T => T * Rᵀ) h1
  simp only [mul_assoc, (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 hR).1, mul_one] at h2
  have h3 (i) := congrFun (congrFun h2 i) 0
  exact Quaternion.ext _ _ (h3 0) (h3 1) (h3 2) (h3 3)

theorem quaternionTurn_neg_one (R : Matrix (Fin 4) (Fin 4) ℝ) : quaternionTurn R (-1) = -1 := by
  ext <;> simp [quaternionTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

end FurtherProofs.PropertyP
