/-
The identity of Bianchi for one-forms with values in a division algebra on normed spaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Forms

/-!
# The identity of Bianchi in coordinates

## Main results

* `FurtherProofs.PropertyP.Local.exists_hasFDerivAt_formCurvature`: the derivative of the
  curvature.
* `FurtherProofs.PropertyP.Local.fderiv_formCurvature_add`: the identity of Bianchi.
-/

open scoped ContDiff

noncomputable section

namespace FurtherProofs.PropertyP.Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝔸 : Type*} [NormedDivisionRing 𝔸] [NormedAlgebra ℝ 𝔸] {A : E → E →L[ℝ] 𝔸} {x : E}

/-- The derivative of the curvature of a form. -/
theorem exists_hasFDerivAt_formCurvature (hA : ContDiffAt ℝ 2 A x) (v w : E) :
    ∃ L : E →L[ℝ] 𝔸, HasFDerivAt (fun y => formCurvature A y v w) L x ∧ ∀ u,
      L u = fderiv ℝ (fderiv ℝ A) x u v w - fderiv ℝ (fderiv ℝ A) x u w v +
        (⁅fderiv ℝ A x u v, A x w⁆ + ⁅A x v, fderiv ℝ A x u w⁆) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ A) x :=
    (hA.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h1 (v w : E) : HasFDerivAt (fun y => fderiv ℝ A y v w)
      (((fderiv ℝ (fderiv ℝ A) x).flip v).flip w) x := by
    have h3 : HasFDerivAt (fun y => fderiv ℝ A y v) ((fderiv ℝ (fderiv ℝ A) x).flip v) x := by
      simpa using hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
    simpa using h3.clm_apply (hasFDerivAt_const w x)
  have h2 (v : E) : HasFDerivAt (fun y => A y v) ((fderiv ℝ A x).flip v) x := by
    simpa using (hA.differentiableAt two_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  refine ⟨_, ((h1 v w).sub (h1 w v)).add (((h2 v).mul' (h2 w)).sub ((h2 w).mul' (h2 v))),
    fun u => ?_⟩
  simp [Ring.lie_def]
  abel

/-- **The identity of Bianchi**: the covariant exterior derivative of the curvature is zero. -/
theorem fderiv_formCurvature_add (hA : ContDiffAt ℝ 2 A x) (u v w : E) :
    fderiv ℝ (fun y => formCurvature A y v w) x u + fderiv ℝ (fun y => formCurvature A y w u) x v +
      fderiv ℝ (fun y => formCurvature A y u v) x w = -(⁅A x u, formCurvature A x v w⁆ +
        ⁅A x v, formCurvature A x w u⁆ + ⁅A x w, formCurvature A x u v⁆) := by
  obtain ⟨L1, h1, e1⟩ := exists_hasFDerivAt_formCurvature hA v w
  obtain ⟨L2, h2, e2⟩ := exists_hasFDerivAt_formCurvature hA w u
  obtain ⟨L3, h3, e3⟩ := exists_hasFDerivAt_formCurvature hA u v
  have hs := (hA.isSymmSndFDerivAt (by simp)).eq
  rw [h1.fderiv, h2.fderiv, h3.fderiv, e1, e2, e3, hs v w, hs w u, hs u v]
  simp only [formCurvature, Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
  abel

end FurtherProofs.PropertyP.Local
