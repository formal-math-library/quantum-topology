/-
Triple products of forms with values in the imaginary quaternions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SignModel

/-!
# Triple products

The product `⟨α u, (α v) (α w)⟩` of a form with values in the imaginary quaternions is a three-form.
For the form of a rotation about a moving axis it is the area which the axis sweeps, times the speed
of the rotation.

## Main results

* `FurtherProofs.PropertyP.inner_apply_mul`: the product of a form is a multiple of a determinant.
* `FurtherProofs.PropertyP.inner_frameForm_turnTowards`: the product for a rotation about an axis.
* `FurtherProofs.PropertyP.inner_frameForm_lowerTurn`: the product for the lower turn.
-/

open scoped ContDiff Quaternion Topology RealInnerProductSpace
open Set Module Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

section Algebra

/-- The triple product of combinations of three imaginary quaternions. -/
theorem inner_sum_mul {a : Fin 3 → ℍ[ℝ]} (ha : ∀ i, (a i).re = 0) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    ⟪∑ j, M j 0 • a j, (∑ j, M j 1 • a j) * ∑ j, M j 2 • a j⟫ = M.det * ⟪a 0, a 1 * a 2⟫ := by
  simp only [Fin.sum_univ_three, Matrix.det_fin_three, Quaternion.inner_def]
  simp [ha]
  ring

/-- **The triple product of a form** on three vectors. -/
theorem inner_apply_mul {F : Type*} [AddCommGroup F] [Module ℝ F] (b : Basis (Fin 3) ℝ F)
    {α : F →ₗ[ℝ] ℍ[ℝ]} (hα : ∀ v, (α v).re = 0) (w : Fin 3 → F) :
    ⟪α (w 0), α (w 1) * α (w 2)⟫ = b.det w * ⟪α (b 0), α (b 1) * α (b 2)⟫ := by
  have h : ∀ i, α (w i) = ∑ j, b.toMatrix w j i • α (b j) := fun i => by
    conv_lhs => rw [← b.sum_repr (w i), map_sum]
    simp [Basis.toMatrix_apply]
  rw [h, h, h, Basis.det_apply, inner_sum_mul fun i => hα _]

/-- The triple product of imaginary quaternions two of which commute vanishes. -/
theorem inner_mul_eq_zero {a b c : ℍ[ℝ]} (ha : a.re = 0) (hb : b.re = 0) (hc : c.re = 0)
    (h : b * c = c * b) : ⟪a, b * c⟫ = 0 := by
  have h1 : ⟪a, b * c⟫ = -⟪a, c * b⟫ := by
    simp [Quaternion.inner_def, ha, hb, hc]
    ring
  linarith [congrArg (fun z => ⟪a, z⟫) h]

/-- An imaginary quaternion which commutes with an imaginary unit is a multiple of it. -/
theorem eq_smul_of_mul_comm {T b : ℍ[ℝ]} (hT : T.re = 0) (h1 : ‖T‖ = 1) (hb : b.re = 0)
    (h : b * T = T * b) : b = ⟪b, T⟫ • T := by
  have h2 : T.imI ^ 2 + T.imJ ^ 2 + T.imK ^ 2 = 1 := by
    have h3 := Quaternion.normSq_eq_norm_mul_self T
    rw [h1, Quaternion.normSq_def', hT] at h3
    linarith
  have hI := congrArg (fun z : ℍ[ℝ] => z.imI) h
  have hJ := congrArg (fun z : ℍ[ℝ] => z.imJ) h
  have hK := congrArg (fun z : ℍ[ℝ] => z.imK) h
  simp [hT, hb] at hI hJ hK
  ext <;> simp [Quaternion.inner_def, hT, hb]
  · linear_combination (-b.imI) * h2 + (T.imJ / 2) * hK - (T.imK / 2) * hJ
  · linear_combination (-b.imJ) * h2 - (T.imI / 2) * hK + (T.imK / 2) * hI
  · linear_combination (-b.imK) * h2 + (T.imI / 2) * hJ - (T.imJ / 2) * hI

end Algebra

section Turn

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : F → ℍ[ℝ]} {θ : F → ℝ} {x : F}

/-- **The triple product of a turn** about an axis which is constant in the direction in which the
angle grows. -/
theorem inner_frameForm_turnTowards (hn : DifferentiableAt ℝ n x) (hθ : DifferentiableAt ℝ θ x)
    (h1 : n x * n x = -1) (hn1 : (n x).re = 0) {u v w : F} (hu : fderiv ℝ θ x u = 0)
    (hw : fderiv ℝ θ x w = 0) (hv : fderiv ℝ n x v = 0) :
    ⟪frameForm (fun y => turnTowards (n y) (θ y)) x u,
      frameForm (fun y => turnTowards (n y) (θ y)) x v *
        frameForm (fun y => turnTowards (n y) (θ y)) x w⟫ =
      -(fderiv ℝ θ x v * sin (θ x) ^ 2 * ⟪fderiv ℝ n x u, n x * fderiv ℝ n x w⟫) := by
  have hd : ∀ z, fderiv ℝ (fun y => turnTowards (n y) (θ y)) x z =
      -(sin (θ x) * fderiv ℝ θ x z) • (1 : ℍ[ℝ]) + ((cos (θ x) * fderiv ℝ θ x z) • n x +
        sin (θ x) • fderiv ℝ n x z) := fun z => by
    have h2 := (hθ.hasFDerivAt.cos.smul_const (1 : ℍ[ℝ])).add (hθ.hasFDerivAt.sin.smul
      hn.hasFDerivAt)
    refine (DFunLike.congr_fun h2.fderiv z).trans ?_
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, neg_mul]
    abel
  set c := cos (θ x)
  set s := sin (θ x)
  have hcs : s ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq (θ x)
  have hg : turnTowards (n x) (θ x) = c • 1 + s • n x := rfl
  have hstar : star (c • 1 + s • n x) = c • 1 - s • n x := by
    rw [star_add, Quaternion.star_smul, Quaternion.star_smul, star_one,
      Quaternion.star_eq_neg.2 hn1]
    simp [sub_eq_add_neg]
  have hv' : frameForm (fun y => turnTowards (n y) (θ y)) x v = -(fderiv ℝ θ x v • n x) := by
    rw [frameForm_apply, hd, hg, hstar, hv]
    simp only [smul_zero, add_zero, add_mul, mul_sub, smul_mul_smul_comm, one_mul, mul_one, h1]
    match_scalars
    · ring
    · linear_combination -(fderiv ℝ θ x v) * hcs
  have hz : ∀ z, fderiv ℝ θ x z = 0 → frameForm (fun y => turnTowards (n y) (θ y)) x z =
      -(s • (fderiv ℝ n x z * star (turnTowards (n x) (θ x)))) := fun z hz => by
    rw [frameForm_apply, hd, hz]
    simp
  have hu1 : turnTowards (n x) (θ x) * star (turnTowards (n x) (θ x)) = 1 := by
    rw [hg, hstar]
    simp only [add_mul, mul_sub, smul_mul_smul_comm, one_mul, mul_one, h1]
    match_scalars
    · linear_combination hcs
    · ring
  have hi : ∀ a b : ℍ[ℝ], ⟪a * star (turnTowards (n x) (θ x)),
      b * star (turnTowards (n x) (θ x))⟫ = ⟪a, b⟫ := fun a b => by
    have h2 : star (turnTowards (n x) (θ x)) * turnTowards (n x) (θ x) = 1 := by
      rw [Quaternion.star_mul_self, ← Quaternion.self_mul_star, hu1]
    rw [Quaternion.inner_def, Quaternion.inner_def, star_mul, star_star, mul_assoc,
      ← mul_assoc _ _ (star b), h2, one_mul]
  rw [hz u hu, hz w hw, hv', neg_mul_neg, smul_mul_smul_comm, ← mul_assoc, inner_neg_left,
    inner_smul_left, inner_smul_right, hi]
  simp
  ring

/-- The triple product of a multiple of a function with imaginary values. -/
theorem inner_fderiv_smul {ρ : F → ℝ} (hρ : DifferentiableAt ℝ ρ x) (hn : DifferentiableAt ℝ n x)
    (h0 : (n x).re = 0) {u w : F} (hu : (fderiv ℝ n x u).re = 0) (hw : (fderiv ℝ n x w).re = 0) :
    ⟪fderiv ℝ (fun y => ρ y • n y) x u, ρ x • n x * fderiv ℝ (fun y => ρ y • n y) x w⟫ =
      ρ x ^ 3 * ⟪fderiv ℝ n x u, n x * fderiv ℝ n x w⟫ := by
  have hd : ∀ z, fderiv ℝ (fun y => ρ y • n y) x z = ρ x • fderiv ℝ n x z + fderiv ℝ ρ x z • n x :=
    fun z => DFunLike.congr_fun (hρ.hasFDerivAt.smul hn.hasFDerivAt).fderiv z
  rw [hd, hd]
  simp [Quaternion.inner_def, h0, hu, hw]
  ring

end Turn

section Axis

variable {T V : ℍ[ℝ]} {x : ℝ × ℂ}

theorem fderiv_torusVector (w : ℝ × ℂ) : fderiv ℝ (torusVector T V) x w =
    -(π * w.2.im * sin (π * x.2.im)) • T + (-(π * w.1 * sin (π * x.1)) • V +
      (π * w.1 * cos (π * x.1) * sin (π * x.2.im) +
        π * w.2.im * sin (π * x.1) * cos (π * x.2.im)) • (T * V)) := by
  have h1 : HasFDerivAt (fun y : ℝ × ℂ => π * y.1) (π • ContinuousLinearMap.fst ℝ ℝ ℂ) x :=
    hasFDerivAt_fst.const_mul π
  have h2 : HasFDerivAt (fun y : ℝ × ℂ => π * y.2.im)
      (π • Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) x :=
    (Complex.imCLM.hasFDerivAt.comp x hasFDerivAt_snd).const_mul π
  have h3 := ((h2.cos.smul_const T).add (h1.cos.smul_const V)).add
    ((h1.sin.mul h2.sin).smul_const (T * V))
  refine (DFunLike.congr_fun h3.fderiv w).trans ?_
  simp
  module

theorem inner_eq_neg_re {a : ℍ[ℝ]} (ha : a.re = 0) (b : ℍ[ℝ]) : ⟪a, b⟫ = -(a * b).re := by
  simp [Quaternion.inner_def, ha]
  ring

/-- **The triple product of the axis** before normalisation. -/
theorem inner_torusVector (hT : ‖T‖ = 1) (hV : ‖V‖ = 1) (h : T * V = -(V * T)) :
    ⟪fderiv ℝ (torusVector T V) x (1, 0), torusVector T V x *
      fderiv ℝ (torusVector T V) x (0, Complex.I)⟫ =
      π ^ 2 * (1 - (cos (π * x.1) * cos (π * x.2.im)) ^ 2) := by
  have hT0 : T ≠ 0 := norm_ne_zero_iff.1 (by simp [hT])
  have hV0 : V ≠ 0 := norm_ne_zero_iff.1 (by simp [hV])
  have hTT := mul_self_eq_neg_one_of_anticommute hT hV0 h
  have hVT : V * T = -(T * V) := by rw [h, neg_neg]
  have hVV := mul_self_eq_neg_one_of_anticommute hV hT0 hVT
  have h1 : T * (T * V) = -V := by rw [← mul_assoc, hTT, neg_one_mul]
  have h2 : V * (T * V) = T := by
    rw [← mul_assoc, hVT, neg_mul, mul_assoc, hVV, mul_neg_one, neg_neg]
  have h3 : T * V * T = V := by rw [mul_assoc, hVT, mul_neg, h1, neg_neg]
  have h4 : T * V * V = -T := by rw [mul_assoc, hVV, mul_neg_one]
  have h5 : T * V * (T * V) = -1 := by rw [mul_assoc, h2, hTT]
  have hTr := re_eq_zero_of_norm_of_mul_self hT hTT
  have hVr := re_eq_zero_of_norm_of_mul_self hV hVV
  have hTV := re_eq_zero_of_norm_of_mul_self (n := T * V) (by rw [norm_mul, hT, hV, one_mul]) h5
  have hs := sin_sq_add_cos_sq (π * x.1)
  have hs' := sin_sq_add_cos_sq (π * x.2.im)
  rw [inner_eq_neg_re (by simp [fderiv_torusVector, hVr, hTV])]
  simp only [fderiv_torusVector, torusVector]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1, h2, h3, h4, h5, hTT, hVV, hVT,
    mul_neg, smul_neg, Quaternion.re_add, Quaternion.re_smul, Quaternion.re_neg, hTr, hVr,
    hTV]
  simp [-Quaternion.re_mul, hTV, hVr]
  linear_combination π ^ 2 * (sin (π * x.2.im) ^ 2 + cos (π * x.2.im) ^ 2) * hs + π ^ 2 * hs'

/-- **The triple product of the turns** on the lower sheet. -/
theorem inner_frameForm_lowerTurn (hT : ‖T‖ = 1) (hV : ‖V‖ = 1) (h : T * V = -(V * T))
    (s : Fin 3 → ℤˣ) : ⟪frameForm (lowerTurn T V s) x (1, 0),
      frameForm (lowerTurn T V s) x (0, 1) * frameForm (lowerTurn T V s) x (0, Complex.I)⟫ =
      -(π * (signAngle (s 2) * deriv turns x.2.re) *
        sin (π * (signAngle (s 2) * turns x.2.re)) ^ 2 * (‖torusVector T V x‖⁻¹ ^ 3 *
          (π ^ 2 * (1 - (cos (π * x.1) * cos (π * x.2.im)) ^ 2)))) := by
  have hn : DifferentiableAt ℝ (torusAxis T V) x :=
    (contDiff_torusAxis hT hV h).differentiable (by simp) x
  have hθ : HasFDerivAt (fun y : ℝ × ℂ => π * (signAngle (s 2) * turns y.2.re))
      (π • signAngle (s 2) • deriv turns x.2.re •
        Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) x :=
    (((contDiff_turns.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x
      (Complex.reCLM.hasFDerivAt.comp x hasFDerivAt_snd)).const_mul _).const_mul _
  have hv : fderiv ℝ (torusAxis T V) x (0, 1) = 0 := by
    rw [← hn.lineDeriv_eq_fderiv, lineDeriv]
    simp [torusAxis, torusVector]
  have h1 := inner_frameForm_turnTowards hn hθ.differentiableAt (torusAxis_mul_self hT hV h)
    (re_eq_zero_of_norm_of_mul_self (norm_torusAxis hT hV h) (torusAxis_mul_self hT hV h))
    (u := (1, 0)) (v := (0, 1)) (w := (0, Complex.I)) (by simp [hθ.fderiv]) (by simp [hθ.fderiv]) hv
  have hTT := mul_self_eq_neg_one_of_anticommute hT (norm_ne_zero_iff.1 (by simp [hV])) h
  have hVV := mul_self_eq_neg_one_of_anticommute hV (norm_ne_zero_iff.1 (by simp [hT]))
    (show V * T = -(T * V) by rw [h, neg_neg])
  have hTr := re_eq_zero_of_norm_of_mul_self hT hTT
  have hVr := re_eq_zero_of_norm_of_mul_self hV hVV
  have hTV : (T * V).re = 0 := by
    have h2 := congrArg (fun z : ℍ[ℝ] => z.re) h
    have h3 := re_mul_comm T V
    simp only [Quaternion.re_neg] at h2
    linarith
  have h2 := inner_fderiv_smul ((contDiff_inv_norm_torusVector hT hV h).differentiable (by simp) x)
    (contDiff_torusVector.differentiable (by simp) x) (n := torusVector T V)
    (by simp [-Quaternion.re_mul, torusVector, hTr, hVr, hTV]) (u := (1, 0)) (w := (0, Complex.I))
    (by simp [-Quaternion.re_mul, fderiv_torusVector, hVr, hTV])
    (by simp [-Quaternion.re_mul, fderiv_torusVector, hTr, hTV])
  rw [inner_torusVector hT hV h] at h2
  refine h1.trans ?_
  rw [hθ.fderiv]
  refine congrArg Neg.neg (congrArg₂ _ ?_ h2)
  simp

end Axis

end FurtherProofs.PropertyP
