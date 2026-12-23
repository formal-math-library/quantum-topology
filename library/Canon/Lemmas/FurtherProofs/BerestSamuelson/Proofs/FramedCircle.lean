/-
Framed circles under maps that are diffeomorphisms near them, and the cuffs of a plat.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.Outline

/-!
# Framed circles

A map of space carries a framed circle to a framed circle if it is injective and a diffeomorphism
near the circle.  The cuffs round the caps of a plat are such circles.

## Main results

* `Canon.Skein.IsSpaceKnot.map`: moved framed circles.
* `Canon.PlatModel.isSpaceKnot_cuff`, `Canon.PlatModel.cuff_eq`: cuffs.
-/

open scoped Manifold ContDiff Topology
open Set Function Real Filter

noncomputable section

namespace Canon.PlatModel

open Canon.Skein

/-! ### Moved circles -/

theorem injective_fderiv_diffeomorph
    (Θ : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    Injective (fderiv ℝ Θ q) := by
  have h := ((Θ.symm.contDiff.differentiable (by simp) (Θ q)).hasFDerivAt.comp q
    (Θ.contDiff.differentiable (by simp) q).hasFDerivAt).unique
      ((hasFDerivAt_id q).congr_of_eventuallyEq (.of_forall Θ.symm_apply_apply))
  exact LeftInverse.injective (g := fderiv ℝ Θ.symm (Θ q)) fun v => DFunLike.congr_fun h v

section Map

variable {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] {p w : X → EuclideanSpace ℝ (Fin 3)}

/-- A map that is a diffeomorphism near the moving points of a family moves them, and their
vectors, smoothly. -/
theorem contDiff_map (hp : ContDiff ℝ ∞ p) (hw : ContDiff ℝ ∞ w)
    (hF : ∀ x, ∃ Θ : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3), F =ᶠ[𝓝 (p x)] Θ) :
    ContDiff ℝ ∞ (fun x => F (p x)) ∧ ContDiff ℝ ∞ fun x => fderiv ℝ F (p x) (w x) := by
  have h : ∀ x, ContDiffAt ℝ ∞ F (p x) := fun x => by
    obtain ⟨Θ, hΘ⟩ := hF x
    exact Θ.contDiff.contDiffAt.congr_of_eventuallyEq hΘ
  exact ⟨contDiff_iff_contDiffAt.2 fun x => (h x).comp x hp.contDiffAt,
    contDiff_iff_contDiffAt.2 fun x => (((h x).fderiv_right (by simp)).comp x
      hp.contDiffAt).clm_apply hw.contDiffAt⟩

/-- **An injective map that is a diffeomorphism near a framed circle carries it to a framed
circle.** -/
theorem _root_.Canon.Skein.IsSpaceKnot.map {p w : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsSpaceKnot p w) (hF : Injective F)
    (hΘ : ∀ t, ∃ Θ : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3), F =ᶠ[𝓝 (p t)] Θ) :
    IsSpaceKnot (fun t => F (p t)) fun t => fderiv ℝ F (p t) (w t) where
  smooth := (contDiff_map h.smooth h.smooth_framing hΘ).1
  smooth_framing := (contDiff_map h.smooth h.smooth_framing hΘ).2
  periodic t := by simp only [(h.periodic t).1, (h.periodic t).2, and_self]
  injective s t e := h.injective s t (hF e)
  independent t := by
    obtain ⟨Θ, hΘt⟩ := hΘ t
    have hF := (hΘt.differentiableAt_iff.2 (Θ.contDiff.differentiable (by simp) _)).hasFDerivAt
    have hd : HasDerivAt (fun t => F (p t)) (fderiv ℝ F (p t) (deriv p t)) t :=
      hF.comp_hasDerivAt t (h.smooth.differentiable (by simp) t).hasDerivAt
    rw [hd.deriv, hΘt.fderiv_eq]
    rw [show ![fderiv ℝ Θ (p t) (deriv p t), fderiv ℝ Θ (p t) (w t)] =
      fderiv ℝ Θ (p t) ∘ ![deriv p t, w t] by funext i; fin_cases i <;> rfl]
    exact (h.independent t).map' (fderiv ℝ Θ (p t)).toLinearMap
      (LinearMap.ker_eq_bot.2 (injective_fderiv_diffeomorph Θ (p t)))

end Map

/-! ### Cuffs -/

/-- A circle of radius `ρ` in the half plane of the angle `φ`, framed by the outward normal. -/
theorem isSpaceKnot_axialCircle (r y φ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    IsSpaceKnot (fun t => axialPoint φ (r + ρ * cos (2 * π * t)) (y + ρ * sin (2 * π * t)))
      fun t => axialPoint φ (cos (2 * π * t)) (sin (2 * π * t)) where
  smooth := contDiff_euclidean.2 fun i => by fin_cases i <;> simp [axialPoint] <;> fun_prop
  smooth_framing := contDiff_euclidean.2 fun i => by fin_cases i <;> simp [axialPoint] <;> fun_prop
  periodic t := by
    have h : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
    simp only [h, cos_add_two_pi, sin_add_two_pi, and_self]
  injective s t h := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 : y + ρ * sin (2 * π * s) = y + ρ * sin (2 * π * t) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    change (r + ρ * cos (2 * π * s)) * cos φ = (r + ρ * cos (2 * π * t)) * cos φ at h0
    change (r + ρ * cos (2 * π * s)) * sin φ = (r + ρ * cos (2 * π * t)) * sin φ at h2
    have h3 : ρ * cos (2 * π * t) = ρ * cos (2 * π * s) := by
      linear_combination (ρ * cos (2 * π * s) - ρ * cos (2 * π * t)) * sin_sq_add_cos_sq φ -
        cos φ * h0 - sin φ * h2
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj
      (mul_left_cancel₀ hρ h3) (mul_left_cancel₀ hρ (add_left_cancel h1).symm))
    refine ⟨k, ?_⟩
    rw [← mul_sub, mul_right_inj' two_pi_pos.ne'] at hk
    linarith
  independent t := by
    have hl : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    have hr := (hl.cos.const_mul ρ).const_add r
    have hy := (hl.sin.const_mul ρ).const_add y
    have hp : HasDerivAt (fun t => axialPoint φ (r + ρ * cos (2 * π * t))
        (y + ρ * sin (2 * π * t))) _ t :=
      (ContDiff.differentiable (n := ∞) (contDiff_euclidean.2 fun i => by
        fin_cases i <;> simp [axialPoint] <;> fun_prop) (by simp) t).hasDerivAt
    have hi := fun i : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hp
    have e0 := (hi 0).unique
      ((hr.mul_const (cos φ)).congr_of_eventuallyEq (.of_forall fun _ => rfl))
    have e1 := (hi 1).unique (hy.congr_of_eventuallyEq (.of_forall fun _ => rfl))
    have e2 := (hi 2).unique
      ((hr.mul_const (sin φ)).congr_of_eventuallyEq (.of_forall fun _ => rfl))
    set v := deriv (fun t => axialPoint φ (r + ρ * cos (2 * π * t)) (y + ρ * sin (2 * π * t))) t
    change v 0 = _ at e0
    change v 1 = _ at e1
    change v 2 = _ at e2
    rw [LinearIndependent.pair_iff]
    intro α β h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    change α * v 0 + β * (cos (2 * π * t) * cos φ) = 0 at h0
    change α * v 1 + β * sin (2 * π * t) = 0 at h1
    change α * v 2 + β * (cos (2 * π * t) * sin φ) = 0 at h2
    rw [e0] at h0
    rw [e1] at h1
    rw [e2] at h2
    have h3 : α * (ρ * (-sin (2 * π * t) * (2 * π))) + β * cos (2 * π * t) = 0 := by
      linear_combination cos φ * h0 + sin φ * h2 - (α * (ρ * (-sin (2 * π * t) * (2 * π))) +
        β * cos (2 * π * t)) * sin_sq_add_cos_sq φ
    have h4 : α * (ρ * (2 * π)) = 0 := by
      linear_combination cos (2 * π * t) * h1 - sin (2 * π * t) * h3 -
        α * (ρ * (2 * π)) * sin_sq_add_cos_sq (2 * π * t)
    refine ⟨(mul_eq_zero.1 h4).resolve_right (mul_ne_zero hρ two_pi_pos.ne'), ?_⟩
    linear_combination sin (2 * π * t) * h1 + cos (2 * π * t) * h3 -
      β * sin_sq_add_cos_sq (2 * π * t)

/-- The framed points of a moved point. -/
theorem tangentMap_spaceFramedPoint (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p w : EuclideanSpace ℝ (Fin 3)) :
    tangentMap (𝓡 3) (𝓡 3) F (spaceFramedPoint p w) = spaceFramedPoint (F p) (fderiv ℝ F p w) := by
  rw [← mfderiv_eq_fderiv]
  rfl

/-- A framed circle in a part of space is a link there. -/
theorem _root_.Canon.Skein.IsSpaceKnot.isLinkIn {p w : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsSpaceKnot p w) {Y : Set (EuclideanSpace ℝ (Fin 3))} (hY : ∀ t, p t ∈ Y) :
    IsLinkIn Y (range fun t => spaceFramedPoint (p t) (w t)) :=
  ⟨spaceKnot h, support_spaceKnot h, (image_spaceKnot h).trans_subset (range_subset_iff.2 hY)⟩

theorem cuff_eq (y₀ φ ρ : ℝ) : cuff y₀ φ ρ = range fun t => spaceFramedPoint
    (straighten (axialPoint φ (1 + ρ * cos (2 * π * t)) (y₀ + ρ * sin (2 * π * t))))
    (fderiv ℝ straighten (axialPoint φ (1 + ρ * cos (2 * π * t)) (y₀ + ρ * sin (2 * π * t)))
      (axialPoint φ (cos (2 * π * t)) (sin (2 * π * t)))) :=
  congrArg range (funext fun _ => tangentMap_spaceFramedPoint _ _ _)

/-- **A cuff is a framed circle.** -/
theorem isSpaceKnot_cuff (y₀ φ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) : IsSpaceKnot
    (fun t => straighten (axialPoint φ (1 + ρ * cos (2 * π * t)) (y₀ + ρ * sin (2 * π * t))))
    fun t => fderiv ℝ straighten
      (axialPoint φ (1 + ρ * cos (2 * π * t)) (y₀ + ρ * sin (2 * π * t)))
      (axialPoint φ (cos (2 * π * t)) (sin (2 * π * t))) :=
  (isSpaceKnot_axialCircle 1 y₀ φ hρ).map straighten.injective fun _ => ⟨straighten, .rfl⟩

theorem isLinkIn_cuff {y₀ φ ρ : ℝ} (hρ : ρ ≠ 0) {Y : Set (EuclideanSpace ℝ (Fin 3))}
    (hY : ∀ t, straighten (axialPoint φ (1 + ρ * cos (2 * π * t)) (y₀ + ρ * sin (2 * π * t))) ∈ Y) :
    IsLinkIn Y (cuff y₀ φ ρ) := by
  rw [cuff_eq]
  exact (isSpaceKnot_cuff y₀ φ hρ).isLinkIn hY

end Canon.PlatModel
