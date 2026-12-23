/-
Thickened annuli round the caps of a plat.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.AnnularStrand
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.OutlineLink
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Thickened annuli round the caps of a plat

The circles round a cap of a plat that are close to it fill a thickened annulus: the first
coordinate runs along the circles, the second one along the cap, and the third one away from it.

## Main results

* `Canon.PlatModel.isAnnularChart_capAnnulus`: these coordinates.
* `Canon.PlatModel.annularRing_capAnnulus`, `Canon.PlatModel.annularStrand_capAnnulus`: the rings
  are cuffs, the strands run along the cap in the sheet.
-/

open scoped Manifold ContDiff
open Set Function Real

noncomputable section

namespace Canon.PlatModel

open Canon.Skein

/-- The determinant of a differential of space, from the partial derivatives. -/
theorem det_fderiv_eq {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {q : EuclideanSpace ℝ (Fin 3)} (hF : DifferentiableAt ℝ F q)
    {c : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ j, HasDerivAt (fun τ : ℝ => F (q + τ • EuclideanSpace.single j 1)) (c j) 0) :
    LinearMap.det (fderiv ℝ F q).toLinearMap = (Matrix.of fun i j => c j i).det := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  congr 1
  ext i j
  have hl : HasDerivAt (fun τ : ℝ => q + τ • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add q
  have h := (hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).unique (hc j)
  simp [LinearMap.toMatrix_apply, h]

/-- The straightening map preserves the orientation. -/
theorem det_fderiv_straighten_pos (q : EuclideanSpace ℝ (Fin 3)) :
    0 < LinearMap.det (fderiv ℝ straighten q).toLinearMap := by
  have h := det_fderiv_eq (F := straighten) (straighten.contDiff.differentiable (by simp) q)
    (c := ![!₂[verticalStretch (q 2), 0, 0], !₂[0, 1, 0],
      !₂[deriv verticalStretch (q 2) * q 0, 0, 1]]) fun j => by
    have h1 (x : ℝ) : HasDerivAt (fun τ => x + τ) 1 0 := (hasDerivAt_id 0).const_add x
    have h2 : HasDerivAt (fun τ : ℝ => verticalStretch (q 2 + τ)) (deriv verticalStretch (q 2)) 0 :=
      HasDerivAt.comp_const_add (q 2) 0 (by
        simpa using (contDiff_verticalStretch.differentiable (by simp) (q 2)).hasDerivAt)
    refine LineKink.hasDerivAt_of_coords fun i => ?_
    fin_cases j <;> fin_cases i <;> simp [straighten_apply] <;>
      first
        | exact hasDerivAt_const _ _
        | exact h1 _
        | exact h2.mul_const _
        | simpa using (h1 (q 0)).const_mul (verticalStretch (q 2))
  rw [h, Matrix.det_fin_three]
  simp [verticalStretch_pos]

/-- A smooth increasing function between given bounds with two given values. -/
theorem exists_increasing {a b x y s t : ℝ} (hx : a < x) (hxy : x < y) (hy : y < b) (hst : s < t) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ u, 0 < deriv F u) ∧ (∀ u, F u ∈ Ioo a b) ∧
      F s = x ∧ F t = y := by
  have hab : 0 < b - a := by linarith
  have key (z : ℝ) (hz : a < z) (hz' : z < b) : ∃ ξ, a + (b - a) * sigmoid ξ = z := by
    obtain ⟨ξ, hξ⟩ : (z - a) / (b - a) ∈ range sigmoid := by
      rw [range_sigmoid]
      exact ⟨div_pos (by linarith) hab, (div_lt_one hab).2 (by linarith)⟩
    exact ⟨ξ, by rw [hξ, mul_div_cancel₀ _ hab.ne']; ring⟩
  obtain ⟨ξ, rfl⟩ := key x hx (hxy.trans hy)
  obtain ⟨η, rfl⟩ := key y (hx.trans hxy) hy
  have h : 0 < (η - ξ) / (t - s) :=
    div_pos (sub_pos.2 (sigmoid_lt_iff.1 (by nlinarith))) (sub_pos.2 hst)
  refine ⟨fun u => a + (b - a) * sigmoid (ξ + (η - ξ) / (t - s) * (u - s)), ?_, fun u => ?_,
    fun u => ?_, by simp, ?_⟩
  · exact contDiff_const.add (contDiff_const.mul ((contDiff_sigmoid.of_le le_top).comp
      (by fun_prop)))
  · have h1 := (((hasDerivAt_sigmoid _).comp u ((((hasDerivAt_id u).sub_const s).const_mul
      ((η - ξ) / (t - s))).const_add ξ)).const_mul (b - a)).const_add a
    refine lt_of_lt_of_eq ?_ h1.deriv.symm
    have h2 := sigmoid_pos (ξ + (η - ξ) / (t - s) * (u - s))
    have h3 := sub_pos.2 (sigmoid_lt_one (ξ + (η - ξ) / (t - s) * (u - s)))
    simp only [id, mul_one]
    positivity
  · have h2 := mul_pos hab (sigmoid_pos (ξ + (η - ξ) / (t - s) * (u - s)))
    have h3 := mul_lt_mul_of_pos_left (sigmoid_lt_one (ξ + (η - ξ) / (t - s) * (u - s))) hab
    constructor <;> linarith
  · change a + (b - a) * sigmoid (ξ + (η - ξ) / (t - s) * (t - s)) = _
    rw [div_mul_cancel₀ _ (sub_pos.2 hst).ne', add_sub_cancel]

/-! ### Coordinates round a cap -/

/-- Coordinates round the cap in the plane `y = y₀`: the angle about the `y`-axis is a function `ψ`
of the second coordinate, the distance from the cap a function `ρ` of the third one, and the first
one runs round the cap from the side of the sheet. -/
def capAnnulus (y₀ : ℝ) (ψ ρ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  straighten (axialPoint (ψ (q 1)) (1 - ρ (q 2) * (y₀ * sin (2 * π * q 0)))
    (y₀ - ρ (q 2) * (y₀ * cos (2 * π * q 0))))

variable {y₀ : ℝ} {ψ ρ : ℝ → ℝ}

theorem contDiff_axialAnnulus (hψ : ContDiff ℝ ∞ ψ) (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) =>
      axialPoint (ψ (q 1)) (1 - ρ (q 2) * (y₀ * sin (2 * π * q 0)))
        (y₀ - ρ (q 2) * (y₀ * cos (2 * π * q 0))) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [axialPoint] <;> fun_prop

theorem contDiff_capAnnulus (hψ : ContDiff ℝ ∞ ψ) (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (capAnnulus y₀ ψ ρ) :=
  straighten.contDiff.comp (contDiff_axialAnnulus hψ hρ)

theorem one_sub_mul_sin_pos (hy : y₀ ^ 2 = 1) {r : ℝ} (hr : r ∈ Ioo 0 1) (x : ℝ) :
    0 < 1 - r * (y₀ * sin x) := by
  have h : (y₀ * sin x) ^ 2 ≤ 1 := by
    rw [mul_pow, hy, one_mul]
    exact sin_sq_le_one x
  nlinarith [hr.1, hr.2, abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h)]

/-- **The coordinates round a cap preserve the orientation.** -/
theorem isOrientationPreserving_capAnnulus (hψ : ContDiff ℝ ∞ ψ) (hψ' : ∀ s, deriv ψ s < 0)
    (hρ : ContDiff ℝ ∞ ρ) (hρ' : ∀ h, 0 < deriv ρ h) (hρm : ∀ h, ρ h ∈ Ioo 0 1) (hy : y₀ ^ 2 = 1) :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3)
      (capAnnulus y₀ ψ ρ) := by
  intro q
  show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
  have hG := (contDiff_axialAnnulus (y₀ := y₀) hψ hρ).differentiable (by simp) q
  rw [preservesOrientation_self_iff_det_pos, Skein.Closure.differential_eq_fderiv,
    show capAnnulus y₀ ψ ρ = straighten ∘ _ from rfl,
    fderiv_comp q (straighten.contDiff.differentiable (by simp) _) hG]
  refine (LinearMap.det_comp _ _).trans_gt (mul_pos (det_fderiv_straighten_pos _) ?_)
  have h0 : HasDerivAt (fun τ => 2 * π * (q 0 + τ)) (2 * π) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add (q 0)).const_mul (2 * π)
  have h1 : HasDerivAt (fun τ => ψ (q 1 + τ)) (deriv ψ (q 1)) 0 :=
    HasDerivAt.comp_const_add (q 1) 0 (by
      simpa using (hψ.differentiable (by simp) (q 1)).hasDerivAt)
  have h2 : HasDerivAt (fun τ => ρ (q 2 + τ)) (deriv ρ (q 2)) 0 :=
    HasDerivAt.comp_const_add (q 2) 0 (by
      simpa using (hρ.differentiable (by simp) (q 2)).hasDerivAt)
  have hs := ((h0.sin.const_mul y₀).const_mul (ρ (q 2))).const_sub 1
  have hc := ((h0.cos.const_mul y₀).const_mul (ρ (q 2))).const_sub y₀
  rw [add_zero] at hs hc
  set s := sin (2 * π * q 0)
  set c := cos (2 * π * q 0)
  set φ := ψ (q 1) with hφ
  set r := 1 - ρ (q 2) * (y₀ * s) with hr
  have h := det_fderiv_eq hG
    (c := ![!₂[-(ρ (q 2) * (y₀ * (c * (2 * π)))) * cos φ, -(ρ (q 2) * (y₀ * (-s * (2 * π)))),
        -(ρ (q 2) * (y₀ * (c * (2 * π)))) * sin φ],
      !₂[r * (-sin φ * deriv ψ (q 1)), 0, r * (cos φ * deriv ψ (q 1))],
      !₂[-(deriv ρ (q 2) * (y₀ * s)) * cos φ, -(deriv ρ (q 2) * (y₀ * c)),
        -(deriv ρ (q 2) * (y₀ * s)) * sin φ]]) fun j => by
    refine LineKink.hasDerivAt_of_coords fun i => ?_
    fin_cases j <;> fin_cases i
    · simpa [axialPoint] using hs.mul_const (cos φ)
    · simpa [axialPoint] using hc
    · simpa [axialPoint] using hs.mul_const (sin φ)
    · simpa [axialPoint] using h1.cos.const_mul r
    · simpa [axialPoint] using hasDerivAt_const (0 : ℝ) (y₀ - ρ (q 2) * (y₀ * c))
    · simpa [axialPoint] using h1.sin.const_mul r
    · simpa [axialPoint] using ((h2.mul_const (y₀ * s)).const_sub 1).mul_const (cos φ)
    · simpa [axialPoint] using (h2.mul_const (y₀ * c)).const_sub y₀
    · simpa [axialPoint] using ((h2.mul_const (y₀ * s)).const_sub 1).mul_const (sin φ)
  refine lt_of_lt_of_eq (b := 2 * π * (ρ (q 2) * deriv ρ (q 2)) * r * -deriv ψ (q 1))
    (mul_pos (mul_pos (mul_pos two_pi_pos (mul_pos (hρm _).1 (hρ' _)))
      (one_sub_mul_sin_pos hy (hρm _) _)) (neg_pos.2 (hψ' _)))
    (h.trans ?_).symm
  rw [Matrix.det_fin_three]
  simp
  linear_combination (-2 * π * (ρ (q 2) * deriv ρ (q 2)) * r * deriv ψ (q 1)) *
    ((s ^ 2 + c ^ 2) * (sin φ ^ 2 + cos φ ^ 2) * hy + (sin φ ^ 2 + cos φ ^ 2) *
      sin_sq_add_cos_sq (2 * π * q 0) + sin_sq_add_cos_sq φ)

/-- The angle, the distance from the axis and the coordinate along it determine a point. -/
theorem axialPoint_inj {φ φ' r r' y y' : ℝ} (hr : 0 < r) (hr' : 0 < r') (hφ : |φ - φ'| < 2 * π)
    (h : axialPoint φ r y = axialPoint φ' r' y') : φ = φ' ∧ r = r' ∧ y = y' := by
  have h0 : r * cos φ = r' * cos φ' := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h2 : r * sin φ = r' * sin φ' := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  have e : r = r' := by
    refine (sq_eq_sq₀ hr.le hr'.le).1 ?_
    linear_combination (r * cos φ + r' * cos φ') * h0 + (r * sin φ + r' * sin φ') * h2 -
      r ^ 2 * sin_sq_add_cos_sq φ + r' ^ 2 * sin_sq_add_cos_sq φ'
  subst e
  obtain ⟨h3, h4⟩ := eq_of_axialPoint_eq (φ := φ) (φ' := φ') (y := y) (y' := y') (by
    ext i
    fin_cases i
    · simpa [axialPoint] using mul_left_cancel₀ hr.ne' h0
    · exact show y = y' from congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    · simpa [axialPoint] using mul_left_cancel₀ hr.ne' h2) hφ
  exact ⟨h3, rfl, h4⟩

/-- **Thickened annuli round a cap.** -/
theorem isAnnularChart_capAnnulus (hψ : ContDiff ℝ ∞ ψ) (hψ' : ∀ s, deriv ψ s < 0)
    (hψm : ∀ s, ψ s ∈ Ioo 0 (2 * π)) (hρ : ContDiff ℝ ∞ ρ) (hρ' : ∀ h, 0 < deriv ρ h)
    (hρm : ∀ h, ρ h ∈ Ioo 0 1) (hy : y₀ ^ 2 = 1) :
    IsAnnularChart (standardOrientation 3) (capAnnulus y₀ ψ ρ) where
  smooth := (contDiff_capAnnulus hψ hρ).contMDiff
  positive := isOrientationPreserving_capAnnulus hψ hψ' hρ hρ' hρm hy
  periodic q := by
    have h : 2 * π * (q 0 + 1) = 2 * π * q 0 + 2 * π := by ring
    simp [capAnnulus, h]
  injective p q h := by
    have hp := hψm (p 1)
    have hq := hψm (q 1)
    obtain ⟨h1, h2, h3⟩ := axialPoint_inj (one_sub_mul_sin_pos hy (hρm _) _)
      (one_sub_mul_sin_pos hy (hρm _) _)
      (abs_lt.2 ⟨by linarith [hp.1, hq.2], by linarith [hp.2, hq.1]⟩) (straighten.injective h)
    have hy0 : y₀ ≠ 0 := fun h => by simp [h] at hy
    have h4 : ρ (p 2) * sin (2 * π * p 0) = ρ (q 2) * sin (2 * π * q 0) :=
      mul_left_cancel₀ hy0 (by linear_combination -h2)
    have h5 : ρ (p 2) * cos (2 * π * p 0) = ρ (q 2) * cos (2 * π * q 0) :=
      mul_left_cancel₀ hy0 (by linear_combination -h3)
    have h6 : ρ (p 2) = ρ (q 2) := by
      refine (sq_eq_sq₀ (hρm _).1.le (hρm _).1.le).1 ?_
      linear_combination
        (ρ (p 2) * sin (2 * π * p 0) + ρ (q 2) * sin (2 * π * q 0)) * h4 +
          (ρ (p 2) * cos (2 * π * p 0) + ρ (q 2) * cos (2 * π * q 0)) * h5 -
            ρ (p 2) ^ 2 * sin_sq_add_cos_sq (2 * π * p 0) +
              ρ (q 2) ^ 2 * sin_sq_add_cos_sq (2 * π * q 0)
    rw [h6] at h4 h5
    obtain ⟨k, hk⟩ := FourPuncturedSphere.exists_int_of_cos_eq_sin_eq
      (mul_left_cancel₀ (hρm _).1.ne' h5) (mul_left_cancel₀ (hρm _).1.ne' h4)
    refine ⟨k, ?_⟩
    ext i
    fin_cases i
    · simpa using hk
    · simpa using (strictAnti_of_deriv_neg hψ').injective h1.symm
    · simpa using (strictMono_of_deriv_pos hρ').injective h6.symm

theorem fderiv_capAnnulus_vertical (hψ : ContDiff ℝ ∞ ψ) (hρ : ContDiff ℝ ∞ ρ) (x s h : ℝ) :
    fderiv ℝ (capAnnulus y₀ ψ ρ) !₂[x, s, h] vertical = deriv ρ h •
      fderiv ℝ straighten (axialPoint (ψ s) (1 - ρ h * (y₀ * sin (2 * π * x)))
        (y₀ - ρ h * (y₀ * cos (2 * π * x))))
        (axialPoint (ψ s) (-(y₀ * sin (2 * π * x))) (-(y₀ * cos (2 * π * x)))) := by
  have h2 : HasDerivAt (fun τ => ρ (h + τ)) (deriv ρ h) 0 :=
    HasDerivAt.comp_const_add h 0 (by simpa using (hρ.differentiable (by simp) h).hasDerivAt)
  have hl : HasDerivAt (fun τ : ℝ => !₂[x, s, h] + τ • vertical) vertical 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add !₂[x, s, h]
  have hi : HasDerivAt (fun τ : ℝ => axialPoint (ψ s) (1 - ρ (h + τ) * (y₀ * sin (2 * π * x)))
      (y₀ - ρ (h + τ) * (y₀ * cos (2 * π * x))))
      (deriv ρ h • axialPoint (ψ s) (-(y₀ * sin (2 * π * x))) (-(y₀ * cos (2 * π * x)))) 0 := by
    refine LineKink.hasDerivAt_of_coords fun i => ?_
    fin_cases i
    · refine (((h2.mul_const _).const_sub 1).mul_const (cos (ψ s))).congr_deriv ?_
      simp [axialPoint]
      ring
    · simpa [axialPoint] using (h2.mul_const (y₀ * cos (2 * π * x))).const_sub y₀
    · refine (((h2.mul_const _).const_sub 1).mul_const (sin (ψ s))).congr_deriv ?_
      simp [axialPoint]
      ring
  have hS := (straighten.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hi
  rw [map_smul, add_zero] at hS
  exact (((contDiff_capAnnulus hψ hρ).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hl (by simp)).unique (hS.congr_of_eventuallyEq (.of_forall fun τ => by
      simp [capAnnulus, vertical]))

/-! ### Rings and strands -/

theorem cos_sin_neg_add (hy : y₀ ^ 2 = 1) (x : ℝ) : cos (-(x + y₀ * (π / 2))) = -(y₀ * sin x) ∧
    sin (-(x + y₀ * (π / 2))) = -(y₀ * cos x) := by
  have h : cos (y₀ * (π / 2)) = 0 ∧ sin (y₀ * (π / 2)) = y₀ := by
    rcases sq_eq_one_iff.1 hy with rfl | rfl <;> simp
  rw [cos_neg, sin_neg, cos_add, sin_add, h.1, h.2]
  constructor <;> ring

/-- The points of a thickened annulus lie on circles round the cap. -/
theorem capAnnulus_eq_circle (hy : y₀ ^ 2 = 1) (ψ ρ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    capAnnulus y₀ ψ ρ q = straighten (axialPoint (ψ (q 1))
      (1 + ρ (q 2) * cos (-(2 * π * q 0 + y₀ * (π / 2))))
      (y₀ + ρ (q 2) * sin (-(2 * π * q 0 + y₀ * (π / 2))))) := by
  rw [(cos_sin_neg_add hy _).1, (cos_sin_neg_add hy _).2, mul_neg, mul_neg, ← sub_eq_add_neg,
    ← sub_eq_add_neg]
  rfl

/-- The cuff round a cap with framing of the length `κ`. -/
def scaledCuff (y₀ φ r κ : ℝ) : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  range fun t => spaceFramedPoint
    (straighten (axialPoint φ (1 + r * cos (2 * π * t)) (y₀ + r * sin (2 * π * t))))
    (κ • fderiv ℝ straighten (axialPoint φ (1 + r * cos (2 * π * t)) (y₀ + r * sin (2 * π * t)))
      (axialPoint φ (cos (2 * π * t)) (sin (2 * π * t))))

theorem scaledCuff_one (y₀ φ r : ℝ) : scaledCuff y₀ φ r 1 = cuff y₀ φ r := by
  simp only [scaledCuff, cuff_eq, one_smul]

/-- The rings of a thickened annulus round a cap are cuffs. -/
theorem annularRing_capAnnulus (hψ : ContDiff ℝ ∞ ψ) (hρ : ContDiff ℝ ∞ ρ) (hy : y₀ ^ 2 = 1)
    (b s h : ℝ) : annularRing (𝓡 3) (capAnnulus y₀ ψ ρ) b s h =
      scaledCuff y₀ (ψ s) (ρ h) (b * deriv ρ h) := by
  have hs : Surjective fun t : ℝ => -t - y₀ / 4 := fun t => ⟨-t - y₀ / 4, by ring⟩
  refine Eq.trans (congrArg range (funext fun t => ?_)) (hs.range_comp _)
  have h1 : 2 * π * (-t - y₀ / 4) = -(2 * π * t + y₀ * (π / 2)) := by ring
  rw [tangentMap_spaceFramedPoint, map_smul, fderiv_capAnnulus_vertical hψ hρ, comp_apply, h1,
    (cos_sin_neg_add hy _).1, (cos_sin_neg_add hy _).2, smul_smul, mul_neg, mul_neg,
    ← sub_eq_add_neg, ← sub_eq_add_neg]
  rfl

/-- The strands of a thickened annulus round a cap run along the cap, in the sheet. -/
theorem annularStrand_capAnnulus (hψ : ContDiff ℝ ∞ ψ) (hρ : ContDiff ℝ ∞ ρ)
    (hρ' : deriv ρ 0 ≠ 0) : annularStrand (𝓡 3) (capAnnulus y₀ ψ ρ) (-(deriv ρ 0)⁻¹) 0 =
      (fun s => spaceFramedPoint (straighten (axialPoint (ψ s) 1 (y₀ - ρ 0 * y₀)))
        (fderiv ℝ straighten (axialPoint (ψ s) 1 (y₀ - ρ 0 * y₀)) (axialPoint (ψ s) 0 y₀))) ''
          Ioo (-1) 1 := by
  refine image_congr fun s _ => ?_
  have h : axialPoint (ψ s) 0 y₀ = -axialPoint (ψ s) 0 (-y₀) := by
    ext i
    fin_cases i <;> simp [axialPoint]
  rw [tangentMap_spaceFramedPoint, map_smul, fderiv_capAnnulus_vertical hψ hρ, smul_smul, neg_mul,
    inv_mul_cancel₀ hρ', h]
  simp [capAnnulus]

end Canon.PlatModel

end
