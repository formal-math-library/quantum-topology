/-
A family of diffeomorphisms of the circle that fix the base point.
-/
import Canon.Lemmas.HQFT.CircleModels
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A family of diffeomorphisms of the circle that fix the base point

For `t` in `[0, 1]` the map `θ ↦ θ + t sin(2πθ)/(4π)` of the circle `ℝ/ℤ` is a diffeomorphism: its
lift `r ↦ r + t sin(2πr)/(4π)` to the line has derivative at least `1/2`. It fixes the base point
`0`, it is the identity for `t = 0`, and for `t = 1` it moves the point `1/4`. The family is the
isotopy between two different X-homeomorphisms that the tests of isotopies use.

## Main definitions

* `HQFT.Model.pushCirc`: the map `θ ↦ θ + t sin(2πθ)/(4π)` of the circle.
* `HQFT.Model.pushDiffeo`: it as a diffeomorphism, for `t` in `[0, 1]`.
* `HQFT.Model.pushX`: it as an X-homeomorphism of the circle with a characteristic map that it
  preserves.

## Main statements

* `HQFT.Model.contMDiff_of_lift`: a map of the circle lifted by a smooth map of the line is
  smooth.
* `HQFT.Model.mfderiv_of_lift`: its derivative is the derivative of the lift.
* `HQFT.Model.contMDiff_pushCirc`: the family is jointly smooth in the point and the parameter.
* `HQFT.Model.pushCirc_one_quarter_ne`: the map for `t = 1` moves the point `1/4`.
-/

open Set Topology Filter
open scoped Manifold ContDiff Real

noncomputable section

namespace HQFT.Model

open Canon.Models.Annulus Bordism.HQFTBridge

section Lift

variable {F : Circ → Circ} {φ : ℝ → ℝ}

/-- A map of the circle lifted by a continuous map of the line is continuous. -/
theorem continuous_of_lift (hφ : Continuous φ) (h : ∀ r : ℝ, F r = (φ r : ℝ)) : Continuous F :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 <| by
    rw [show F ∘ (QuotientAddGroup.mk : ℝ → Circ) = fun r => ((φ r : ℝ) : Circ) from funext h]
    exact (AddCircle.continuous_mk' 1).comp hφ

/-- In the charts of the circle, a map lifted by `φ` is `φ` up to a translation. -/
theorem written_of_lift (hφ : Continuous φ) (h : ∀ r : ℝ, F r = (φ r : ℝ)) (θ : Circ) :
    ∃ k : ℝ, writtenInExtChartAt (𝓡 1) (𝓡 1) θ F =ᶠ[𝓝 (extChartAt (𝓡 1) θ θ)]
      fun w => WithLp.toLp 2 fun _ => φ (w 0) - k := by
  obtain ⟨k, hk⟩ := L_eventually (a := base (F θ)) (r₀ := φ (L (base θ) θ))
    (by rw [← h, coe_L]; exact ne_base _)
  refine ⟨k, ?_⟩
  have hc : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 1) => φ (w 0)) (extChartAt (𝓡 1) θ θ) :=
    (hφ.comp (PiLp.continuous_apply 2 _ 0)).continuousAt
  filter_upwards [hc.eventually hk] with w hw
  ext i
  show L (base (F θ)) (F ((w 0 : ℝ) : Circ)) = _
  rw [h, hw]

/-- A map of the circle lifted by a smooth map of the line is smooth. -/
theorem contMDiff_of_lift (hφ : ContDiff ℝ ∞ φ) (h : ∀ r : ℝ, F r = (φ r : ℝ)) :
    ContMDiff (𝓡 1) (𝓡 1) ∞ F := fun θ => by
  obtain ⟨k, hk⟩ := written_of_lift hφ.continuous h θ
  refine contMDiffAt_of_written (continuous_of_lift hφ.continuous h).continuousAt
    (g := fun w => WithLp.toLp 2 fun _ => φ (w 0) - k)
    ((contDiff_piLp 2).2 fun i => (hφ.comp contDiff_coord).sub contDiff_const) ?_
  rw [ModelWithCorners.range_eq_univ, nhdsWithin_univ]
  exact hk

/-- The derivative of a map of the circle lifted by `φ` is the multiplication by the derivative
of `φ`. -/
theorem mfderiv_of_lift (hφ : ContDiff ℝ ∞ φ) (h : ∀ r : ℝ, F r = (φ r : ℝ)) (θ : Circ) :
    mfderiv (𝓡 1) (𝓡 1) F θ = deriv φ (L (base θ) θ) •
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  obtain ⟨k, hk⟩ := written_of_lift hφ.continuous h θ
  have hd : HasDerivAt φ (deriv φ (L (base θ) θ)) (L (base θ) θ) :=
    (hφ.differentiable (by simp) _).hasDerivAt
  have hg : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) => (WithLp.toLp 2 fun _ => φ (w 0) - k :
      EuclideanSpace ℝ (Fin 1))) (deriv φ (L (base θ) θ) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) (extChartAt (𝓡 1) θ θ) := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp 2]
    intro i
    rw [hasFDerivWithinAt_univ]
    have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) => w 0)
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
        (extChartAt (𝓡 1) θ θ) :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
    convert (hd.comp_hasFDerivAt (extChartAt (𝓡 1) θ θ) h0).sub_const k using 1
    · rfl
    · ext v
      rw [Subsingleton.elim i 0]
      simp
  rw [((contMDiff_of_lift hφ h θ).mdifferentiableAt (by simp)).mfderiv,
    ModelWithCorners.range_eq_univ, fderivWithin_univ, hk.fderiv_eq]
  exact hg.fderiv

/-- A map of the circle lifted by a smooth map with positive derivative preserves the
orientation. -/
theorem isPreserving_of_lift (hφ : ContDiff ℝ ∞ φ) (h : ∀ r : ℝ, F r = (φ r : ℝ))
    (hpos : ∀ r, 0 < deriv φ r) : oddRowCircOrientation.IsPreserving oddRowCircOrientation F :=
  fun θ => by
    show 0 < (((1 * 1 : ℤˣ) : ℤ) : ℝ) * LinearMap.det (show EuclideanSpace ℝ (Fin 1) →L[ℝ]
      EuclideanSpace ℝ (Fin 1) from mfderiv (𝓡 1) (𝓡 1) F θ).toLinearMap
    rw [mfderiv_of_lift hφ h θ, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
      ContinuousLinearMap.coe_id, LinearMap.det_id, finrank_euclideanSpace_fin]
    simpa using hpos _

end Lift

/-! ### The family `θ ↦ θ + t sin(2πθ)/(4π)` -/

/-- The function `sin(2πθ)/(4π)` on the circle `ℝ/ℤ`. -/
def sinCirc (θ : Circ) : ℝ := (AddCircle.toCircle θ : ℂ).im / (4 * π)

/-- At the class of a real number `r` the function `sinCirc` takes the value `sin (2πr) / (4π)`. -/
theorem sinCirc_coe (r : ℝ) : sinCirc r = Real.sin (2 * π * r) / (4 * π) := by
  rw [sinCirc, AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one, Complex.exp_ofReal_mul_I_im]

/-- The function `sinCirc` on the circle is continuous. -/
theorem continuous_sinCirc : Continuous sinCirc :=
  (Complex.continuous_im.comp
    (continuous_subtype_val.comp AddCircle.continuous_toCircle)).div_const _

/-- The lift `r ↦ r + t sin(2πr)/(4π)` of `pushCirc t` to the line. -/
def pushLift (t r : ℝ) : ℝ := r + t * (Real.sin (2 * π * r) / (4 * π))

/-- The map `θ ↦ θ + t sin(2πθ)/(4π)` of the circle `ℝ/ℤ`. -/
def pushCirc (t : ℝ) (θ : Circ) : Circ := θ + ((t * sinCirc θ : ℝ) : Circ)

/-- At the class of a real number `r` the map `pushCirc t` takes as value the class of
`pushLift t r`. -/
theorem pushCirc_coe (t r : ℝ) : pushCirc t r = (pushLift t r : ℝ) := by
  rw [pushCirc, sinCirc_coe, pushLift, AddCircle.coe_add]

/-- The map `pushCirc 0` is the identity of the circle. -/
theorem pushCirc_zero_left (θ : Circ) : pushCirc 0 θ = θ := by
  rw [pushCirc, zero_mul, AddCircle.coe_zero, add_zero]

/-- Every map `pushCirc t` fixes the point `0` of the circle. -/
theorem pushCirc_zero_right (t : ℝ) : pushCirc t 0 = 0 := by
  rw [← coe_zero_circ, pushCirc_coe, pushLift, mul_zero, Real.sin_zero, zero_div, mul_zero,
    add_zero]

/-- The family is jointly continuous in the point and the parameter. -/
theorem continuous_pushCirc : Continuous fun p : Circ × ℝ => pushCirc p.2 p.1 :=
  continuous_fst.add ((AddCircle.continuous_mk' 1).comp
    (continuous_snd.mul (continuous_sinCirc.comp continuous_fst)))

/-- The family is jointly smooth in the point and the parameter: in the charts it is
`(r, t) ↦ pushLift t r` up to a translation. -/
theorem contMDiff_pushCirc :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ)) (𝓡 1) ∞ fun p : Circ × ℝ => pushCirc p.2 p.1 := fun p => by
  obtain ⟨k, hk⟩ := L_eventually (a := base (pushCirc p.2 p.1))
    (r₀ := pushLift p.2 (L (base p.1) p.1)) (by rw [← pushCirc_coe, coe_L]; exact ne_base _)
  have hd : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 1) × ℝ => pushLift w.2 (w.1 0) :=
    (contDiff_coord.comp contDiff_fst).add (contDiff_snd.mul ((Real.contDiff_sin.comp
      (contDiff_const.mul (contDiff_coord.comp contDiff_fst))).div_const _))
  refine contMDiffAt_of_written continuous_pushCirc.continuousAt
    (g := fun w => WithLp.toLp 2 fun _ => pushLift w.2 (w.1 0) - k)
    ((contDiff_piLp 2).2 fun _ => hd.sub contDiff_const) ?_
  have hc : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 1) × ℝ => pushLift w.2 (w.1 0))
      (extChartAt ((𝓡 1).prod 𝓘(ℝ)) p p) := hd.continuous.continuousAt
  filter_upwards [nhdsWithin_le_nhds (hc.eventually hk)] with w hw
  ext i
  show L (base (pushCirc p.2 p.1)) (pushCirc w.2 ((w.1 0 : ℝ) : Circ)) = _
  rw [pushCirc_coe, hw]

/-- The function `pushLift t` on the line is smooth. -/
theorem contDiff_pushLift (t : ℝ) : ContDiff ℝ ∞ (pushLift t) :=
  contDiff_id.add (contDiff_const.mul
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _))

/-- The function `pushLift t` has the derivative `1 + t cos (2πr) / 2` at `r`. -/
theorem hasDerivAt_pushLift (t r : ℝ) :
    HasDerivAt (pushLift t) (1 + t * (Real.cos (2 * π * r) / 2)) r := by
  have h1 : HasDerivAt (fun r : ℝ => 2 * π * r) (2 * π) r := by
    simpa using (hasDerivAt_id r).const_mul (2 * π)
  have h2 : HasDerivAt (pushLift t) (1 + t * (Real.cos (2 * π * r) * (2 * π) / (4 * π))) r :=
    (hasDerivAt_id r).add ((h1.sin.div_const (4 * π)).const_mul t)
  refine h2.congr_deriv ?_
  have hπ := Real.pi_pos
  field_simp
  ring

/-- For `t` in `[0, 1]` the derivative `1 + t cos (2πr) / 2` of `pushLift t` is positive. -/
theorem deriv_pushLift_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (r : ℝ) :
    0 < 1 + t * (Real.cos (2 * π * r) / 2) := by
  nlinarith [mul_nonneg ht.1 (neg_le_iff_add_nonneg.1 (Real.neg_one_le_cos (2 * π * r))), ht.2]

/-- For `t` in `[0, 1]` the function `pushLift t` is strictly increasing. -/
theorem strictMono_pushLift {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : StrictMono (pushLift t) :=
  strictMono_of_deriv_pos fun r => by
    rw [(hasDerivAt_pushLift t r).deriv]
    exact deriv_pushLift_pos ht r

/-- For `t` in `[0, 1]` the function `pushLift t` moves no point by more than `1`. -/
theorem abs_pushLift_sub_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (r : ℝ) :
    |pushLift t r - r| ≤ 1 := by
  have hπ : (1 : ℝ) ≤ 4 * π := by linarith [Real.two_le_pi]
  rw [pushLift, add_sub_cancel_left, abs_mul, abs_div, abs_of_nonneg ht.1,
    abs_of_pos (by linarith : (0 : ℝ) < 4 * π)]
  have h1 : |Real.sin (2 * π * r)| / (4 * π) ≤ 1 :=
    (div_le_one (by linarith)).2 ((Real.abs_sin_le_one _).trans hπ)
  calc t * (|Real.sin (2 * π * r)| / (4 * π)) ≤ 1 * 1 :=
        mul_le_mul ht.2 h1 (div_nonneg (abs_nonneg _) (by linarith)) zero_le_one
    _ = 1 := one_mul 1

/-- For `t` in `[0, 1]` the function `pushLift t` is surjective. -/
theorem surjective_pushLift {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Function.Surjective (pushLift t) := by
  refine (contDiff_pushLift t).continuous.surjective ?_ ?_
  · refine tendsto_atTop_mono (fun r => ?_) (tendsto_atTop_add_const_right _ (-1) tendsto_id)
    show r + -1 ≤ pushLift t r
    linarith [(abs_le.1 (abs_pushLift_sub_le ht r)).1]
  · refine tendsto_atBot_mono (fun r => ?_) (tendsto_atBot_add_const_right _ 1 tendsto_id)
    show pushLift t r ≤ r + 1
    linarith [(abs_le.1 (abs_pushLift_sub_le ht r)).2]

/-- The function `pushLift t` commutes with the translations of the line by integers. -/
theorem pushLift_sub_intCast (t r : ℝ) (m : ℤ) : pushLift t (r - m) = pushLift t r - m := by
  rw [pushLift, pushLift, mul_sub, mul_comm (2 * π) (m : ℝ), Real.sin_sub_int_mul_two_pi]
  ring

/-- The lift `r ↦ r + t sin(2πr)/(4π)` as a homeomorphism of the line, for `t` in `[0, 1]`. -/
def pushHomeo (t : unitInterval) : ℝ ≃ₜ ℝ :=
  ((strictMono_pushLift t.2).orderIsoOfSurjective _ (surjective_pushLift t.2)).toHomeomorph

/-- The homeomorphism `pushHomeo t` takes the value `pushLift t r` at `r`. -/
theorem pushHomeo_apply (t : unitInterval) (r : ℝ) : pushHomeo t r = pushLift t r := rfl

/-- The inverse of the homeomorphism `pushHomeo t` is smooth. -/
theorem contDiff_pushHomeo_symm (t : unitInterval) : ContDiff ℝ ∞ (pushHomeo t).symm :=
  (pushHomeo t).contDiff_symm_deriv (fun r => (deriv_pushLift_pos t.2 r).ne')
    (hasDerivAt_pushLift t) (contDiff_pushLift t)

/-- The inverse of the homeomorphism `pushHomeo t` commutes with the translations of the line by
integers. -/
theorem pushHomeo_symm_sub_intCast (t : unitInterval) (r : ℝ) (m : ℤ) :
    (pushHomeo t).symm (r - m) = (pushHomeo t).symm r - m := by
  rw [Homeomorph.symm_apply_eq, pushHomeo_apply, pushLift_sub_intCast, ← pushHomeo_apply,
    Homeomorph.apply_symm_apply]

/-- The inverse of `pushCirc t`, for `t` in `[0, 1]`. -/
def pushCircInv (t : unitInterval) (θ : Circ) : Circ := (((pushHomeo t).symm (L 0 θ) : ℝ) : Circ)

/-- At the class of a real number `r` the map `pushCircInv t` takes as value the class of
`(pushHomeo t).symm r`. -/
theorem pushCircInv_coe (t : unitInterval) (r : ℝ) :
    pushCircInv t r = ((pushHomeo t).symm r : ℝ) := by
  rw [pushCircInv, L_coe_eq, pushHomeo_symm_sub_intCast, AddCircle.coe_sub, intCast_circ,
    sub_zero]

/-- The map `θ ↦ θ + t sin(2πθ)/(4π)` as a diffeomorphism of the circle, for `t` in `[0, 1]`. -/
def pushDiffeo (t : unitInterval) : Circ ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circ where
  toFun := pushCirc t
  invFun := pushCircInv t
  left_inv θ := by
    rw [← coe_L 0 θ, pushCirc_coe, pushCircInv_coe, ← pushHomeo_apply,
      Homeomorph.symm_apply_apply]
  right_inv θ := by
    rw [← coe_L 0 θ, pushCircInv_coe, pushCirc_coe, ← pushHomeo_apply,
      Homeomorph.apply_symm_apply]
  contMDiff_toFun := contMDiff_of_lift (contDiff_pushLift t) (pushCirc_coe t)
  contMDiff_invFun := contMDiff_of_lift (contDiff_pushHomeo_symm t) (pushCircInv_coe t)

/-- The map for `t = 1` moves the point `1/4` of the circle. -/
theorem pushCirc_one_quarter_ne : pushCirc 1 ((1 / 4 : ℝ) : Circ) ≠ ((1 / 4 : ℝ) : Circ) := by
  have hπ := Real.two_le_pi
  have h0 : pushLift 1 (1 / 4) = 1 / 4 + 1 / (4 * π) := by
    rw [pushLift, show 2 * π * (1 / 4) = π / 2 by ring, Real.sin_pi_div_two, one_mul]
  have h1 : 1 / (4 * π) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h2 : (0 : ℝ) < 1 / (4 * π) := by positivity
  rw [pushCirc_coe, h0, Ne, AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
    ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩]
  linarith

universe v

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- The map `θ ↦ θ + t sin(2πθ)/(4π)`, for `t` in `[0, 1]`, as an X-homeomorphism of the circle
with a characteristic map that it preserves. -/
def pushX (t : unitInterval) (g : C(Circ, X)) (hg : g 0 = x)
    (h : ∀ θ, g (pushCirc t θ) = g θ) : (circleX g hg).XHomeomorph (circleX g hg) where
  toDiffeomorph := pushDiffeo t
  isPreserving := isPreserving_of_lift (contDiff_pushLift t) (pushCirc_coe t) fun r => by
    rw [(hasDerivAt_pushLift t r).deriv]
    exact deriv_pushLift_pos t.2 r
  image_basepoints := by
    show pushCirc t '' {0} = {0}
    rw [image_singleton, pushCirc_zero_right]
  charMap_comp := h

end HQFT.Model
