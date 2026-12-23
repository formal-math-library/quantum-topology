/-
The exterior of the standard tube of a great circle of the 3-sphere is a solid torus.
-/
import Canon.Lemmas.Knot.StandardTube
import Canon.Lemmas.Knot.OpenBook

/-!
# The exterior of the standard tube of a great circle

The standard tube `Knot.sphereTube` of the great circle `z₂ = 0` of the 3-sphere is the set of the
points with `|z₂| ≤ 1 / 2`, in the complex coordinates `(z₁, z₂)` of `ℝ⁴ = ℂ²`.  The complement of
the open tube, the set of the points with `|z₂| ≥ 1 / 2`, is again a solid torus: it is
parametrised by the direction of `z₂`, a point of the circle, and by `z₁`, which ranges over a
closed disc of radius `√3 / 2`.  This is the genus one Heegaard splitting of the 3-sphere.

## Main results

* `Knot.z₁_sphereTube`, `Knot.z₂_sphereTube`: the complex coordinates of a point of the tube.
* `Knot.sphereTube_image_ball`: the open tube is the set `|z₂| < 1 / 2`.
* `Knot.nonempty_sphereTube_exterior_homeomorph`: the complement of the open tube is homeomorphic
  to the solid torus `Circle × D²`.
-/

namespace Knot

open Metric

/-- The first complex coordinate of a point of the standard tube is its circle coordinate, scaled
by the radius of the circle of latitude. -/
theorem z₁_sphereTube (p : Circle × closedBall (0 : ℂ) 1) :
    OpenBook.z₁ (sphereTube p : EuclideanSpace ℝ (Fin 4)) = tubeRadius p.2 • (p.1 : ℂ) := by
  apply Complex.ext <;> simp [sphereTube]

/-- The second complex coordinate of a point of the standard tube is half its disc coordinate. -/
theorem z₂_sphereTube (p : Circle × closedBall (0 : ℂ) 1) :
    OpenBook.z₂ (sphereTube p : EuclideanSpace ℝ (Fin 4)) = (p.2 : ℂ) / 2 := by
  apply Complex.ext <;> simp [sphereTube]

/-- The open standard tube, the image of the product of the circle and the open unit disc, is the
set of the points of the 3-sphere whose second complex coordinate has modulus less than `1 / 2`. -/
theorem sphereTube_image_ball :
    sphereTube '' {p : Circle × closedBall (0 : ℂ) 1 | ‖(p.2 : ℂ)‖ < 1} =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ‖OpenBook.z₂ (x : EuclideanSpace ℝ (Fin 4))‖ < 1 / 2} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' : ‖(p.2 : ℂ)‖ < 1 := hp
    change ‖OpenBook.z₂ (sphereTube p : EuclideanSpace ℝ (Fin 4))‖ < 1 / 2
    rw [z₂_sphereTube, norm_div]
    simp only [Complex.norm_ofNat]
    linarith
  · intro hx
    have hx' : ‖OpenBook.z₂ (x : EuclideanSpace ℝ (Fin 4))‖ < 1 / 2 := hx
    have hsum := OpenBook.sq_add_sq_of_mem_sphere x
    have hz2 := norm_nonneg (OpenBook.z₂ (x : EuclideanSpace ℝ (Fin 4)))
    have hz1 : 0 < ‖OpenBook.z₁ (x : EuclideanSpace ℝ (Fin 4))‖ := by
      by_contra h
      have h0 : ‖OpenBook.z₁ (x : EuclideanSpace ℝ (Fin 4))‖ = 0 :=
        le_antisymm (not_lt.1 h) (norm_nonneg _)
      rw [h0] at hsum
      nlinarith
    have hw : (2 * OpenBook.z₂ (x : EuclideanSpace ℝ (Fin 4))) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_ofNat]
      linarith
    have hz : OpenBook.z₁ (x : EuclideanSpace ℝ (Fin 4)) /
        ‖OpenBook.z₁ (x : EuclideanSpace ℝ (Fin 4))‖ ∈ Submonoid.unitSphere ℂ :=
      mem_sphere_zero_iff_norm.2 <| by
        rw [norm_div, Complex.norm_real, norm_norm, div_self hz1.ne']
    refine ⟨(⟨_, hz⟩, ⟨_, hw⟩), ?_, ?_⟩
    · change ‖2 * OpenBook.z₂ (x : EuclideanSpace ℝ (Fin 4))‖ < 1
      rw [norm_mul, Complex.norm_ofNat]
      linarith
    · apply Subtype.ext
      have hr : tubeRadius ⟨_, hw⟩ = ‖OpenBook.z₁ (x : EuclideanSpace ℝ (Fin 4))‖ := by
        have h4 : (2 * OpenBook.z₂ (x : EuclideanSpace ℝ (Fin 4))).re ^ 2 +
            (2 * OpenBook.z₂ (x : EuclideanSpace ℝ (Fin 4))).im ^ 2 =
            4 * ‖OpenBook.z₂ (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
          ring
        unfold tubeRadius
        rw [h4, show 1 - 4 * ‖OpenBook.z₂ (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 / 4 =
          ‖OpenBook.z₁ (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 by linarith,
          Real.sqrt_sq (norm_nonneg _)]
      rw [← OpenBook.pt_z₁_z₂ (sphereTube (⟨_, hz⟩, ⟨_, hw⟩) : EuclideanSpace ℝ (Fin 4)),
        z₁_sphereTube, z₂_sphereTube, hr]
      conv_rhs => rw [← OpenBook.pt_z₁_z₂ (x : EuclideanSpace ℝ (Fin 4))]
      congr 1
      · change (‖OpenBook.z₁ (x : EuclideanSpace ℝ (Fin 4))‖ : ℝ) •
          (OpenBook.z₁ (x : EuclideanSpace ℝ (Fin 4)) /
            ‖OpenBook.z₁ (x : EuclideanSpace ℝ (Fin 4))‖) = _
        rw [Complex.real_smul, mul_div_cancel₀]
        exact Complex.ofReal_ne_zero.2 hz1.ne'
      · change 2 * OpenBook.z₂ (x : EuclideanSpace ℝ (Fin 4)) / 2 = _
        ring

/-- The exterior of the standard tube of the great circle, the complement of the open tube in the
3-sphere, is homeomorphic to the solid torus: the direction of the second complex coordinate
gives the circle factor, and the first complex coordinate, divided by `√3 / 2`, the disc
factor. -/
theorem nonempty_sphereTube_exterior_homeomorph :
    Nonempty (↥((sphereTube '' {p : Circle × closedBall (0 : ℂ) 1 | ‖(p.2 : ℂ)‖ < 1})ᶜ) ≃ₜ
      Circle × closedBall (0 : ℂ) 1) := by
  rw [sphereTube_image_ball]
  have hc0 : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have hc2 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hu : ∀ w : closedBall (0 : ℂ) 1, ‖(Real.sqrt 3 / 2) • (w : ℂ)‖ ^ 2 ≤ 3 / 4 := by
    intro w
    have hw : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
    rw [norm_smul, Real.norm_of_nonneg hc0.le, mul_pow, hc2]
    nlinarith [norm_nonneg (w : ℂ)]
  have hu1 : ∀ w : closedBall (0 : ℂ) 1, ‖(Real.sqrt 3 / 2) • (w : ℂ)‖ < 1 := fun w => by
    nlinarith [hu w, norm_nonneg ((Real.sqrt 3 / 2) • (w : ℂ))]
  let u : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun w =>
    ⟨(Real.sqrt 3 / 2) • (w : ℂ), mem_closedBall_zero_iff.2 (hu1 w).le⟩
  have hmem : ∀ p : Circle × closedBall (0 : ℂ) 1, OpenBook.lift p.1 (u p.2) ∈
      ({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ‖OpenBook.z₂ (x : EuclideanSpace ℝ (Fin 4))‖ < 1 / 2}ᶜ) := by
    intro p
    change ¬ (‖OpenBook.z₂ (OpenBook.lift p.1 (u p.2) : EuclideanSpace ℝ (Fin 4))‖ < 1 / 2)
    rw [OpenBook.z₂_lift, OpenBook.norm_rad_smul, not_lt]
    have h1 := OpenBook.rad_sq (hu1 p.2).le
    have h2 := OpenBook.rad_nonneg ((Real.sqrt 3 / 2) • (p.2 : ℂ))
    have h3 := hu p.2
    change 1 / 2 ≤ OpenBook.rad ((Real.sqrt 3 / 2) • (p.2 : ℂ))
    nlinarith
  let g : Circle × closedBall (0 : ℂ) 1 → ↥({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      ‖OpenBook.z₂ (x : EuclideanSpace ℝ (Fin 4))‖ < 1 / 2}ᶜ) := fun p =>
    ⟨OpenBook.lift p.1 (u p.2), hmem p⟩
  have hu_cont : Continuous u :=
    Continuous.subtype_mk (continuous_subtype_val.const_smul (Real.sqrt 3 / 2)) _
  have hg : Continuous g :=
    Continuous.subtype_mk (OpenBook.continuous_lift.comp
      (continuous_fst.prodMk (hu_cont.comp continuous_snd))) _
  have hinj : Function.Injective g := by
    rintro ⟨θ, w⟩ ⟨θ', w'⟩ h
    have h' : OpenBook.lift θ (u w) = OpenBook.lift θ' (u w') := congrArg Subtype.val h
    have h1 : (u w : ℂ) = u w' := by
      rw [← OpenBook.z₁_lift θ (u w), ← OpenBook.z₁_lift θ' (u w'), h']
    have hw : w = w' := by
      apply Subtype.ext
      have h2 : (Real.sqrt 3 / 2) • (w : ℂ) = (Real.sqrt 3 / 2) • (w' : ℂ) := h1
      exact smul_right_injective ℂ hc0.ne' h2
    subst hw
    have h3 : OpenBook.rad (u w : ℂ) • (θ : ℂ) = OpenBook.rad (u w : ℂ) • (θ' : ℂ) := by
      rw [← OpenBook.z₂_lift θ (u w), ← OpenBook.z₂_lift θ' (u w), h']
    have h4 : θ = θ' :=
      Circle.ext (smul_right_injective ℂ (OpenBook.rad_pos (hu1 w)).ne' h3)
    rw [h4]
  have hsurj : Function.Surjective g := by
    rintro ⟨x, hx⟩
    have hx' : ¬ (‖OpenBook.z₂ (x : EuclideanSpace ℝ (Fin 4))‖ < 1 / 2) := hx
    rw [not_lt] at hx'
    have hsum := OpenBook.sq_add_sq_of_mem_sphere x
    have hax : x ∉ OpenBook.axis := fun h => by
      have h0 : OpenBook.z₂ (x : EuclideanSpace ℝ (Fin 4)) = 0 := h
      rw [h0, norm_zero] at hx'
      norm_num at hx'
    have hz1 : ‖OpenBook.z₁ (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 ≤ 3 / 4 := by nlinarith
    have hw : (Real.sqrt 3 / 2)⁻¹ • OpenBook.z₁ (x : EuclideanSpace ℝ (Fin 4)) ∈
        closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc0.le),
        inv_mul_le_iff₀ hc0, mul_one]
      nlinarith [norm_nonneg (OpenBook.z₁ (x : EuclideanSpace ℝ (Fin 4)))]
    refine ⟨(OpenBook.proj ⟨x, hax⟩, ⟨_, hw⟩), Subtype.ext ?_⟩
    have h5 : u ⟨_, hw⟩ = ⟨OpenBook.z₁ (x : EuclideanSpace ℝ (Fin 4)),
        mem_closedBall_zero_iff.2 (OpenBook.norm_z₁_le x)⟩ := by
      apply Subtype.ext
      change (Real.sqrt 3 / 2) • ((Real.sqrt 3 / 2)⁻¹ • OpenBook.z₁ (x : EuclideanSpace ℝ (Fin 4)))
        = OpenBook.z₁ (x : EuclideanSpace ℝ (Fin 4))
      rw [smul_smul, mul_inv_cancel₀ hc0.ne', one_smul]
    change OpenBook.lift (OpenBook.proj ⟨x, hax⟩) (u ⟨_, hw⟩) = x
    rw [h5]
    exact OpenBook.lift_z₁ (OpenBook.mem_page_proj ⟨x, hax⟩)
  exact ⟨(hg.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hinj, hsurj⟩)).symm⟩

end Knot
