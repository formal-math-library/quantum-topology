/-
The orthogonal part of an endomorphism depends smoothly on it and on the metric.
-/
import Canon.Lemmas.FloerAnalysis.CR.MatrixSmooth
import Canon.Lemmas.InstantonFloer.SelfDualEnd

/-!
# Smooth fields of endomorphisms

Products, determinants and inverses of smooth fields of matrices are smooth, and so is the
orthogonal part of a smooth field of endomorphisms, at the points where its self-dual part is not
zero.

## Main results

* `contDiffAt_selfDualEnd`, `contDiffAt_orthogonalPart`
-/

open Matrix
open FloerAnalysis.CR

namespace SingularInstanton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : WithTop ℕ∞} {x : E}
  {G A : E → Matrix (Fin 4) (Fin 4) ℝ}

/-- The product of smooth fields of matrices. -/
theorem contDiffAt_mul_apply (hG : ∀ i j, ContDiffAt ℝ r (fun x => G x i j) x)
    (hA : ∀ i j, ContDiffAt ℝ r (fun x => A x i j) x) (i j : Fin 4) :
    ContDiffAt ℝ r (fun x => (G x * A x) i j) x := by
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ => (hG i k).mul (hA k j)

/-- The determinant of a smooth field of matrices. -/
theorem contDiffAt_det (hG : ∀ i j, ContDiffAt ℝ r (fun x => G x i j) x) :
    ContDiffAt ℝ r (fun x => (G x).det) x :=
  (contDiff_matrix_det (A := fun M : Fin 4 → Fin 4 → ℝ => Matrix.of M)
    fun i j => contDiff_apply_apply ℝ ℝ i j).contDiffAt.comp x
      (contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => hG i j)

/-- The inverse of a smooth field of matrices. -/
theorem contDiffAt_inv_apply (hG : ∀ i j, ContDiffAt ℝ r (fun x => G x i j) x)
    (h : (G x).det ≠ 0) (i j : Fin 4) : ContDiffAt ℝ r (fun x => (G x)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact ((contDiffAt_det hG).inv h).mul
    ((contDiff_matrix_adjugate (A := fun M : Fin 4 → Fin 4 → ℝ => Matrix.of M)
      (fun i j => contDiff_apply_apply ℝ ℝ i j) i j).contDiffAt.comp x
        (contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => hG i j))

/-- The self-dual part of a smooth field of endomorphisms. -/
theorem contDiffAt_selfDualEnd (hG : ∀ i j, ContDiffAt ℝ r (fun x => G x i j) x)
    (hA : ∀ i j, ContDiffAt ℝ r (fun x => A x i j) x) (h : (G x).PosDef) (i j : Fin 4) :
    ContDiffAt ℝ r (fun x => selfDualEnd (G x) (A x) i j) x := by
  have h1 (i j : Fin 4) : ContDiffAt ℝ r (fun x => (G x * A x - (G x * A x)ᵀ) i j) x :=
    (contDiffAt_mul_apply hG hA i j).sub (contDiffAt_mul_apply hG hA j i)
  have h2 (i j : Fin 4) : ContDiffAt ℝ r
      (fun x => dualMatrix (G x * A x - (G x * A x)ᵀ) i j) x := by
    fin_cases i <;> fin_cases j
    exacts [contDiffAt_const, h1 2 3, h1 3 1, h1 1 2, h1 3 2, contDiffAt_const, h1 0 3, h1 2 0,
      h1 1 3, h1 3 0, contDiffAt_const, h1 0 1, h1 2 1, h1 0 2, h1 1 0, contDiffAt_const]
  exact (contDiffAt_mul_apply (contDiffAt_inv_apply hG h.det_pos.ne') h1 i j).add
    ((((contDiffAt_det hG).sqrt h.det_pos.ne').inv (Real.sqrt_pos.2 h.det_pos).ne').mul
      (contDiffAt_mul_apply h2 hG i j))

/-- **The orthogonal part** of a smooth field of endomorphisms. -/
theorem contDiffAt_orthogonalPart (hG : ∀ i j, ContDiffAt ℝ r (fun x => G x i j) x)
    (hA : ∀ i j, ContDiffAt ℝ r (fun x => A x i j) x) (h : (G x).PosDef)
    (h0 : selfDualEnd (G x) (A x) ≠ 0) (i j : Fin 4) :
    ContDiffAt ℝ r (fun x => orthogonalPart (G x) (A x) i j) x := by
  have h1 := contDiffAt_selfDualEnd hG hA h
  obtain ⟨s, hs, h2, h3⟩ := exists_selfDualEnd_eq_smul h h0
  have h4 : 0 < -(selfDualEnd (G x) (A x) * selfDualEnd (G x) (A x)) 0 0 := by
    rw [h2, Matrix.smul_mul, Matrix.mul_smul, h3]
    simpa using mul_pos hs hs
  exact (((contDiffAt_mul_apply h1 h1 0 0).neg.sqrt h4.ne').inv (Real.sqrt_pos.2 h4).ne').mul
    (h1 i j)

end SingularInstanton
