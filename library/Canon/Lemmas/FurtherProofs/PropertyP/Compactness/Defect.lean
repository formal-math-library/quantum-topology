/-
The failure of a function to carry one connection on a framed manifold to another.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Calculus
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symmetry

/-!
# Functions which nearly carry one connection to another

A function `f` to the unit quaternions carries the connection `A` to `B` if and only if the form
`df + A f - f B` vanishes.  This form is the defect of `f`.  It is linear in `f`, so sums of
functions which nearly carry `A` to `B` nearly do so, and dividing by the norm at most doubles the
defect.

## Main definitions

* `FurtherProofs.PropertyP.defect e A B f`: the form `df + A f - f B`.

## Main results

* `FurtherProofs.PropertyP.norm_gaugeTransform_sub`: the distance of the transform and `B`.
* `FurtherProofs.PropertyP.defect_mul`: composition.
* `FurtherProofs.PropertyP.norm_defect_inv_norm_smul_le`: division by the norm.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}

variable (e) in
/-- The failure `df + A f - f B` of the function `f` to carry the form `A` to the form `B`. -/
def defect (A B : ι → M → ℍ[ℝ]) (f : M → ℍ[ℝ]) (i : ι) (x : M) : ℍ[ℝ] :=
  frameDeriv e i f x + A i x * f x - f x * B i x

variable {A B C : ι → M → ℍ[ℝ]} {f g : M → ℍ[ℝ]} {x : M}

/-- The transform of `A` by a function and the form `B`. -/
theorem gaugeTransform_sub (hf : f x ≠ 0) (i : ι) :
    gaugeTransform e f A i x - B i x = (f x)⁻¹ * defect e A B f i x := by
  have h : (f x)⁻¹ * (f x * B i x) = B i x := by rw [← mul_assoc, inv_mul_cancel₀ hf, one_mul]
  simp only [gaugeTransform, defect, mul_sub, mul_add, h, mul_assoc]
  abel

/-- **The distance of the transform of `A` and `B` is the norm of the defect.** -/
theorem norm_gaugeTransform_sub (hf : ‖f x‖ = 1) (i : ι) :
    ‖gaugeTransform e f A i x - B i x‖ = ‖defect e A B f i x‖ := by
  rw [gaugeTransform_sub (norm_ne_zero_iff.1 (by simp [hf])), norm_mul, norm_inv, hf, inv_one,
    one_mul]

/-- **The defect of a product.** -/
theorem defect_mul (hf : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) g x) (i : ι) :
    defect e A C (fun y => f y * g y) i x =
      defect e A B f i x * g x + f x * defect e B C g i x := by
  simp only [defect, frameDeriv_fun_mul e i hf hg]
  noncomm_ring

/-- A function carries a form to its transform. -/
theorem defect_gaugeTransform (hf : f x ≠ 0) (i : ι) :
    defect e A (gaugeTransform e f A) f i x = 0 := by
  have h := gaugeTransform_sub (e := e) (A := A) (B := gaugeTransform e f A) hf i
  rw [sub_self, eq_comm, mul_eq_zero] at h
  exact h.resolve_left (inv_ne_zero hf)

/-- The inverse function carries the transform back. -/
theorem defect_gaugeTransform_inv (hd : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f x) (hf : f x ≠ 0)
    (i : ι) : defect e (gaugeTransform e f A) A (fun y => (f y)⁻¹) i x = 0 := by
  have h : ∀ X : ℍ[ℝ], f x * ((f x)⁻¹ * X) = X := fun X => by
    rw [← mul_assoc, mul_inv_cancel₀ hf, one_mul]
  simp only [defect, gaugeTransform, frameDeriv_inv hd hf, add_mul, mul_assoc,
    mul_inv_cancel₀ hf, mul_one]
  abel

/-- The inverse of a smooth function with values in the quaternions is smooth. -/
theorem contMDiffAt_inv (hd : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ f x) (hf : f x ≠ 0) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => (f y)⁻¹) x := by
  have h : ContDiffAt ℝ ∞ Inv.inv (f x) := by
    simpa [Ring.inverse_eq_inv'] using contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 (f x) hf)
  exact h.comp_contMDiffAt hd

/-- Products of smooth functions with values in the quaternions are smooth. -/
theorem contMDiffAt_mul (hf : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ f x)
    (hg : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ g x) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => f y * g y) x :=
  (contDiff_mul (n := ∞)).contDiffAt.comp_contMDiffAt (hf.prodMk_space hg)

/-- The defect of a sum with real coefficients. -/
theorem defect_smul {w : M → ℝ} (hw : MDifferentiableAt I 𝓘(ℝ) w x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f x) (i : ι) :
    defect e A B (fun y => w y • f y) i x =
      w x • defect e A B f i x + frameDeriv e i w x • f x := by
  simp only [defect, frameDeriv_fun_smul e i hw hf, smul_sub, smul_add, mul_smul_comm,
    smul_mul_assoc]
  abel

theorem defect_add (hf : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) g x) (i : ι) :
    defect e A B (fun y => f y + g y) i x = defect e A B f i x + defect e A B g i x := by
  simp only [defect, frameDeriv_fun_add e i hf hg]
  noncomm_ring

/-- The derivative of the projection to the unit sphere. -/
theorem hasFDerivAt_inv_norm_smul {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {y : F} (hy : y ≠ 0) : HasFDerivAt (fun z : F => ‖z‖⁻¹ • z)
      (‖y‖⁻¹ • (ContinuousLinearMap.id ℝ F - (‖y‖ ^ 2)⁻¹ • (innerSL ℝ y).smulRight y)) y := by
  have h0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have h1 : HasFDerivAt (fun z : F => ‖z‖) (‖y‖⁻¹ • innerSL ℝ y) y := by
    have h := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sqrt (by positivity)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    refine h.congr_fderiv ?_
    ext v
    simp
    field_simp
  refine (((hasDerivAt_inv h0).comp_hasFDerivAt y h1).smul (hasFDerivAt_id y)).congr_fderiv ?_
  ext v
  simp only [smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, sub_apply, innerSL_apply_apply, Function.comp_apply, smul_sub,
    smul_smul, smul_eq_mul, id]
  module

/-- **Division by the norm does not increase the defect by more than the factor.** -/
theorem norm_defect_inv_norm_smul_le (hf : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f x) (h0 : f x ≠ 0)
    {i : ι} (hA : (A i x).re = 0) (hB : (B i x).re = 0) :
    ‖defect e A B (fun y => ‖f y‖⁻¹ • f y) i x‖ ≤ ‖f x‖⁻¹ * ‖defect e A B f i x‖ := by
  have hn : ‖f x‖ ≠ 0 := norm_ne_zero_iff.2 h0
  set d := frameDeriv e i f x with hd
  set D := defect e A B f i x with hD
  have h1 : frameDeriv e i (fun y => ‖f y‖⁻¹ • f y) x =
      ‖f x‖⁻¹ • (d - ((‖f x‖ ^ 2)⁻¹ * inner ℝ (f x) d) • f x) := by
    have h := ((hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_inv_norm_smul h0)).comp x
      hf.hasMFDerivAt).mfderiv
    refine (congrArg (fun L : TangentSpace I x →L[ℝ] ℍ[ℝ] => L (e i x)) h).trans ?_
    show ‖f x‖⁻¹ • (d - (‖f x‖ ^ 2)⁻¹ • inner ℝ (f x) d • f x) = _
    rw [smul_smul]
  have h2 : inner ℝ (f x) D = inner ℝ (f x) d := by
    have h4 : ∀ u v : ℍ[ℝ], v.re = 0 → inner ℝ u (v * u) = 0 := fun u v hv => by
      rw [Quaternion.inner_def, star_mul, ← mul_assoc, Quaternion.self_mul_star]
      simp [hv]
    have h5 : ∀ u v : ℍ[ℝ], v.re = 0 → inner ℝ u (u * v) = 0 := fun u v hv => by
      rw [Quaternion.inner_def, star_mul, ← mul_assoc, re_mul_comm, ← mul_assoc,
        Quaternion.star_mul_self]
      simp [hv]
    rw [hD, defect, inner_sub_right, inner_add_right, h4 _ _ hA, h5 _ _ hB, add_zero, sub_zero]
  have h3 : defect e A B (fun y => ‖f y‖⁻¹ • f y) i x =
      ‖f x‖⁻¹ • (D - ((‖f x‖ ^ 2)⁻¹ * inner ℝ (f x) D) • f x) := by
    rw [defect, h1, h2, hD, defect]
    simp only [mul_smul_comm, smul_mul_assoc]
    module
  rw [h3, norm_smul, norm_inv, norm_norm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sub_sq_real, norm_smul, inner_smul_right, real_inner_comm, mul_pow, Real.norm_eq_abs,
    sq_abs]
  have h6 : ((‖f x‖ ^ 2)⁻¹ * inner ℝ D (f x)) ^ 2 * ‖f x‖ ^ 2 =
      (‖f x‖ ^ 2)⁻¹ * inner ℝ D (f x) * inner ℝ D (f x) := by
    field_simp
  have h7 : 0 ≤ (‖f x‖ ^ 2)⁻¹ * inner ℝ D (f x) * inner ℝ D (f x) := by
    rw [mul_assoc]
    exact mul_nonneg (by positivity) (mul_self_nonneg _)
  rw [h6]
  linarith

end FurtherProofs.PropertyP
