/-
The standard contact form in cylindrical coordinates, and its exterior derivative.
-/
import Canon.Lemmas.Knot.ContactPushoff
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# The standard contact form

## Main results

* `Knot.standardContactForm_comp_fderiv_cylindrical`: it is `dz + r² dθ`.
* `Knot.exists_extDeriv_standardContactForm_ne_zero`: it is a contact form.
-/

open Real ContinuousAlternatingMap

noncomputable section

namespace Knot

/-- **In cylindrical coordinates the standard contact form is `dz + r² dθ`.** -/
theorem standardContactForm_comp_fderiv_cylindrical {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r θ z : E → ℝ} {q : E} (hr : DifferentiableAt ℝ r q)
    (hθ : DifferentiableAt ℝ θ q) (hz : DifferentiableAt ℝ z q) :
    (standardContactForm !₂[r q * cos (θ q), r q * sin (θ q), z q]).comp
        (fderiv ℝ (fun q => !₂[r q * cos (θ q), r q * sin (θ q), z q]) q) =
      fderiv ℝ z q + r q ^ 2 • fderiv ℝ θ q := by
  have h0 := hr.hasFDerivAt.mul hθ.hasFDerivAt.cos
  have h1 := hr.hasFDerivAt.mul hθ.hasFDerivAt.sin
  have hc : DifferentiableAt ℝ (fun q => !₂[r q * cos (θ q), r q * sin (θ q), z q]) q := by
    rw [differentiableAt_euclidean]
    intro i
    fin_cases i
    exacts [h0.differentiableAt, h1.differentiableAt, hz]
  have hd (i : Fin 3) : HasFDerivAt (fun q => !₂[r q * cos (θ q), r q * sin (θ q), z q] i)
      ((EuclideanSpace.proj i).comp
        (fderiv ℝ (fun q => !₂[r q * cos (θ q), r q * sin (θ q), z q]) q)) q :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp q hc.hasFDerivAt
  generalize fderiv ℝ (fun q => !₂[r q * cos (θ q), r q * sin (θ q), z q]) q = D at hd ⊢
  ext v
  have e0 : D v 0 = _ := DFunLike.congr_fun ((hd 0).unique h0) v
  have e1 : D v 1 = _ := DFunLike.congr_fun ((hd 1).unique h1) v
  have e2 : D v 2 = _ := DFunLike.congr_fun ((hd 2).unique hz.hasFDerivAt) v
  rw [ContinuousLinearMap.comp_apply, standardContactForm_apply, e0, e1, e2]
  simp
  linear_combination (r q ^ 2 * fderiv ℝ θ q v) * sin_sq_add_cos_sq (θ q)

/-- **The standard contact form is a contact form**: its exterior derivative does not degenerate on
the contact planes. -/
theorem exists_extDeriv_standardContactForm_ne_zero (p : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3)} (hu : standardContactForm p u = 0) (h0 : u ≠ 0) :
    ∃ v, standardContactForm p v = 0 ∧
      extDeriv (fun q => ofSubsingleton ℝ _ ℝ (0 : Fin 1) (standardContactForm q)) p ![u, v] ≠
        0 := by
  have hd (w : EuclideanSpace ℝ (Fin 3)) : HasFDerivAt (fun q => standardContactForm q w)
      (w 1 • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) -
        w 0 • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p := by
    have h (i : Fin 3) (c : ℝ) : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q i * c)
        (c • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.mul_const c
    simp_rw [standardContactForm_apply]
    exact ((h 0 (w 1)).const_add (w 2)).sub (h 1 (w 0))
  have hα : DifferentiableAt ℝ
      (fun q => ofSubsingleton ℝ _ ℝ (0 : Fin 1) (standardContactForm q)) p := by
    have e (q : EuclideanSpace ℝ (Fin 3)) :
        ofSubsingleton ℝ _ ℝ (0 : Fin 1) (standardContactForm q) =
          ofSubsingleton ℝ _ ℝ (0 : Fin 1) (EuclideanSpace.proj 2) +
            q 0 • ofSubsingleton ℝ _ ℝ (0 : Fin 1) (EuclideanSpace.proj 1) -
              q 1 • ofSubsingleton ℝ _ ℝ (0 : Fin 1) (EuclideanSpace.proj 0) := by
      ext v
      simp [standardContactForm]
    simp_rw [e]
    fun_prop
  have key (v) : extDeriv (fun q => ofSubsingleton ℝ _ ℝ (0 : Fin 1) (standardContactForm q)) p
      ![u, v] = 2 * (u 0 * v 1 - u 1 * v 0) := by
    rw [extDeriv_apply hα, Fin.sum_univ_two]
    have e0 := DFunLike.congr_fun (hd v).fderiv u
    have e1 := DFunLike.congr_fun (hd u).fderiv v
    simp [Fin.removeNth] at e0 e1 ⊢
    rw [e0, e1]
    ring
  refine ⟨!₂[-u 1, u 0, -(p 0 * u 0 + p 1 * u 1)], ?_, ?_⟩
  · rw [standardContactForm_apply]
    simp
  · rw [key]
    intro h
    rw [standardContactForm_apply] at hu
    have h' : u 0 ^ 2 + u 1 ^ 2 = 0 := by
      simp at h
      linarith
    have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have h2 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    refine h0 (PiLp.ext fun i => ?_)
    fin_cases i
    · exact h2
    · exact h1
    · simpa [h1, h2] using hu

end Knot

end
