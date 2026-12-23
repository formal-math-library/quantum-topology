/-
The changes of coordinates between the polar coordinates of the tube of a filled cusp and the
horospherical coordinates near its core.
-/
import Canon.Lemmas.Hyperbolic.FermiHomeomorph
import Canon.Lemmas.Hyperbolic.PinchedFilling.FermiTransitions
import Canon.Lemmas.Hyperbolic.TubeCoordinates

/-!
# Transition maps near the core of a filled cusp

The solid torus `D² × S¹` of a filled cusp carries two kinds of parametrisations: the polar
coordinates `Tube.polar R c τ h` of the tube, and the cylindrical coordinates
`Tube.core R c τ h` read in horospherical coordinates of hyperbolic space through Fermi
coordinates about the vertical axis. Two parameters with the same image differ by Fermi
coordinates and a power of the screw motion `(ζ, η) ↦ (ζ e^{icτ}, η + c h)`, an isometry of
hyperbolic space.

* `Hyperbolic.PinchedFilling.exists_transition_core_core`: from the core to the core.
* `Hyperbolic.PinchedFilling.exists_transition_polar_core`: from the tube to the core.
* `Hyperbolic.PinchedFilling.exists_transition_core_polar`: from the core to the tube.

Each change of parameter is smooth, commutes with the parametrisations and exchanges the metrics:
the hyperbolic metric `dr² + e^{2r} (dx² + dy²)` near the core, and the metric
`dr² + (c tubeF ρ)² dx² + (c tubeH ρ)² dy²` of the tube, at distance less than `ρ` from the core.
-/

open scoped Topology ContDiff
open Riemannian

noncomputable section

namespace Hyperbolic

namespace Tube

variable {R c τ h : ℝ}

/-- The cylindrical coordinates of the solid torus are invariant under the powers of the screw
motion `(ζ, η) ↦ (ζ e^{icτ}, η + c h)`, on the whole of `ℂ × ℝ`. -/
theorem core_screw (hc : c ≠ 0) (hh : h ≠ 0) (n : ℤ) (p : ℂ × ℝ) :
    core R c τ h (p.1 * (Circle.exp (n * (c * τ)) : ℂ), p.2 + n * (c * h)) = core R c τ h p := by
  have hnorm : ‖p.1 * (Circle.exp (n * (c * τ)) : ℂ)‖ = ‖p.1‖ := by
    rw [norm_mul, Circle.norm_coe, mul_one]
  have h2 : Circle.exp (2 * Real.pi * (p.2 + n * (c * h)) / (c * h)) =
      Circle.exp (2 * Real.pi * p.2 / (c * h)) := by
    rw [Circle.exp_eq_exp]
    refine ⟨n, ?_⟩
    field_simp
  refine Prod.ext (Subtype.ext ?_) h2
  change ((discPoint _ _ : Metric.closedBall (0 : ℂ) 1) : ℂ) =
    ((discPoint _ _ : Metric.closedBall (0 : ℂ) 1) : ℂ)
  rw [coe_discPoint, coe_discPoint]
  simp only [hnorm]
  by_cases hp : p.1 = 0
  · simp [hp]
  · have harg : Circle.exp (Complex.arg (p.1 * (Circle.exp (n * (c * τ)) : ℂ))) =
        Circle.exp (Complex.arg p.1) * Circle.exp (n * (c * τ)) := by
      apply Circle.ext
      have hn : ((‖p.1‖ : ℝ) : ℂ) ≠ 0 := by simpa using hp
      have e1 := Complex.norm_mul_exp_arg_mul_I (p.1 * (Circle.exp (n * (c * τ)) : ℂ))
      have e2 := Complex.norm_mul_exp_arg_mul_I p.1
      rw [hnorm] at e1
      rw [Circle.coe_mul, Circle.coe_exp, Circle.coe_exp (Complex.arg p.1)]
      apply mul_left_cancel₀ hn
      linear_combination e1 - (Circle.exp (n * (c * τ)) : ℂ) * e2
    have hsplit : Complex.arg (p.1 * (Circle.exp (n * (c * τ)) : ℂ)) -
        τ * (p.2 + n * (c * h)) / h =
        Complex.arg (p.1 * (Circle.exp (n * (c * τ)) : ℂ)) + -((n : ℝ) * (c * τ)) +
          -(τ * p.2 / h) := by
      field_simp
      ring
    have hexp : Circle.exp (Complex.arg (p.1 * (Circle.exp (n * (c * τ)) : ℂ)) -
        τ * (p.2 + n * (c * h)) / h) = Circle.exp (Complex.arg p.1 - τ * p.2 / h) := by
      rw [hsplit, Circle.exp_add, Circle.exp_add, harg, sub_eq_add_neg, Circle.exp_add,
        Circle.exp_neg ((n : ℝ) * (c * τ)), mul_inv_cancel_right]
    rw [hexp]

/-- Fermi coordinates of the point `(r e^{iθ}, ζ)`, for `r ≥ 0`, are the cylindrical coordinates
`(r, θ, ζ)`. -/
theorem fermi_mul_exp {r : ℝ} (hr : 0 ≤ r) (θ ζ : ℝ) :
    ConeModel.fermi ((r : ℂ) * (Circle.exp θ : ℂ), ζ) = ConeModel.fermiPolar r θ ζ := by
  have hnorm : ‖(r : ℂ) * (Circle.exp θ : ℂ)‖ = r := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]
  apply UpperHalfSpace.ext
  · rw [fermi_z, ConeModel.fermiPolar_z, hnorm, Circle.coe_exp]
    rcases hr.eq_or_lt with rfl | hr
    · simp
    · have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      have hdiv : (r : ℂ) * Complex.exp (θ * Complex.I) / r = Complex.exp (θ * Complex.I) :=
        mul_div_cancel_left₀ _ hr'
      rw [hdiv]
      push_cast
      ring
  · rw [fermi_t, ConeModel.fermiPolar_t, hnorm]

/-- The Fermi coordinates of the point with horospherical coordinates `fermiHoro c z`, for
`z 0 ≥ 0`. -/
theorem fermiHomeomorph_symm_fermiHoro (c : ℝ) {z : E3} (hz : 0 ≤ z 0) :
    fermiHomeomorph.symm (UpperHalfSpace.horo.symm (fermiHoro c z)) =
      ((z 0 : ℂ) * (Circle.exp (c * z 1) : ℂ), c * z 2) := by
  rw [Homeomorph.symm_apply_eq, fermiHomeomorph_apply, horo_symm_fermiHoro, fermi_mul_exp hz]

/-- A screw motion in horospherical coordinates, read in Fermi coordinates. -/
theorem fermiHomeomorph_symm_horo_isometry {φ s : ℝ} {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hγ : ∀ p : ℂ × ℝ, ConeModel.fermi (p.1 * (Circle.exp φ : ℂ), p.2 + s) =
      γ (ConeModel.fermi p)) (P : UpperHalfSpace) :
    fermiHomeomorph.symm (UpperHalfSpace.horo.symm (UpperHalfSpace.horo (γ P))) =
      ((fermiHomeomorph.symm P).1 * (Circle.exp φ : ℂ), (fermiHomeomorph.symm P).2 + s) := by
  rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_eq, fermiHomeomorph_apply, hγ,
    ← fermiHomeomorph_apply, Homeomorph.apply_symm_apply]

end Tube

namespace PinchedFilling

open Tube

/-- **Core to core.** Two points of horospherical coordinates in the tube of radius `R` about
the axis whose cylindrical coordinates have the same image in the solid torus are related by a
smooth map of three-space, a power of the screw motion: it commutes with the cylindrical
coordinates, preserves the distance from the axis and preserves the hyperbolic metric. -/
theorem exists_transition_core_core {R c τ h : ℝ} (hR : 0 < R) (hc : 0 < c) (hh : h ≠ 0)
    {y y' : E3} (hy : ‖(Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y)).1‖ < R)
    (hy' : ‖(Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y')).1‖ < R)
    (heq : Tube.core R c τ h (Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y)) =
      Tube.core R c τ h (Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y'))) :
    ∃ T : E3 → E3, ContDiff ℝ ∞ T ∧ T y = y' ∧
      (∀ z, Tube.core R c τ h (Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm (T z))) =
        Tube.core R c τ h (Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm z))) ∧
      (∀ z, ‖(Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm (T z))).1‖ =
        ‖(Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm z)).1‖) ∧
      ∀ z, PullsBackNear (warpedMetric Real.exp Real.exp) (warpedMetric Real.exp Real.exp) T z := by
  obtain ⟨n, hn2, hn1⟩ := (core_eq_core_iff hR hc hh hy hy').1 heq
  obtain ⟨γ, hγ⟩ := exists_isometry_fermi (n * (c * τ)) (n * (c * h))
  have key := fun z : E3 => fermiHomeomorph_symm_horo_isometry hγ (UpperHalfSpace.horo.symm z)
  refine ⟨fun z => UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm z)),
    contDiff_horo_isometry γ, ?_, fun z => ?_, fun z => ?_, pullsBackNear_horo_isometry γ⟩
  · change UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm y)) = y'
    rw [← Homeomorph.eq_symm_apply, ← Tube.fermiHomeomorph.symm.injective.eq_iff,
      ← Homeomorph.symm_apply_apply UpperHalfSpace.horo (γ _), key y]
    exact Prod.ext hn1.symm hn2.symm
  · rw [key z]
    exact core_screw hc.ne' hh n _
  · rw [key z, norm_mul, Circle.norm_coe, mul_one]

/-- The screw motion relating the polar coordinates of the tube to the cylindrical coordinates:
if a point `y` of the polar coordinates, off the core, and a point `y'` of horospherical
coordinates in the tube of radius `R` about the axis have the same image in the solid torus,
then Fermi coordinates followed by an isometry `γ` of hyperbolic space, a power of the screw
motion, send `y` to `y'`, commute with the parametrisations and send the radius to the distance
from the axis. -/
theorem exists_isometry_polar_core {R c τ h : ℝ} (hR : 0 < R) (hc : 0 < c) (hh : h ≠ 0)
    {y y' : E3} (hy0 : 0 < y 0) (hyR : y 0 < R)
    (hy' : ‖(Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y')).1‖ < R)
    (heq : Tube.polar R c τ h y =
      Tube.core R c τ h (Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y'))) :
    ∃ γ : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm (fermiHoro c y))) = y' ∧
      (∀ z : E3, 0 < z 0 → Tube.core R c τ h (Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm
        (UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm (fermiHoro c z)))))) =
          Tube.polar R c τ h z) ∧
      ∀ z : E3, 0 < z 0 → ‖(Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm
        (UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm (fermiHoro c z)))))).1‖ = z 0 := by
  have hnorm : ∀ z : E3, 0 ≤ z 0 → ‖(z 0 : ℂ) * (Circle.exp (c * z 1) : ℂ)‖ = z 0 := fun z hz => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hz]
  rw [polar_eq_core hc.ne' hy0] at heq
  have hyn : ‖(((y 0 : ℂ) * (Circle.exp (c * y 1) : ℂ), c * y 2) : ℂ × ℝ).1‖ < R := by
    rw [hnorm y hy0.le]
    exact hyR
  obtain ⟨n, hn2, hn1⟩ := (core_eq_core_iff hR hc hh hyn hy').1 heq
  obtain ⟨γ, hγ⟩ := exists_isometry_fermi (n * (c * τ)) (n * (c * h))
  have key : ∀ z : E3, 0 ≤ z 0 →
      Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm (UpperHalfSpace.horo
        (γ (UpperHalfSpace.horo.symm (fermiHoro c z))))) =
      ((z 0 : ℂ) * (Circle.exp (c * z 1) : ℂ) * (Circle.exp (n * (c * τ)) : ℂ),
        c * z 2 + n * (c * h)) := fun z hz => by
    rw [fermiHomeomorph_symm_horo_isometry hγ, fermiHomeomorph_symm_fermiHoro c hz]
  refine ⟨γ, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [← Homeomorph.eq_symm_apply, ← Tube.fermiHomeomorph.symm.injective.eq_iff,
      ← Homeomorph.symm_apply_apply UpperHalfSpace.horo (γ _), key y hy0.le]
    exact Prod.ext hn1.symm hn2.symm
  · rw [key z hz.le, polar_eq_core hc.ne' hz]
    exact core_screw hc.ne' hh n ((z 0 : ℂ) * (Circle.exp (c * z 1) : ℂ), c * z 2)
  · rw [key z hz.le, norm_mul, Circle.norm_coe, mul_one, hnorm z hz.le]

/-- **Tube to core.** Let a point `y` of the polar coordinates of the tube, off the core, and a
point `y'` of horospherical coordinates in the tube of radius `R` about the axis have the same
image in the solid torus. Then a smooth map of three-space, Fermi coordinates followed by a
power of the screw motion, sends `y` to `y'`, commutes with the parametrisations, sends the
radius to the distance from the axis, and pulls the hyperbolic metric back to the metric of the
tube at the points at distance less than `ρ` from the core. -/
theorem exists_transition_polar_core {R c τ h ρ : ℝ} (hR : 0 < R) (hc : 0 < c) (hh : h ≠ 0)
    {y y' : E3} (hy0 : 0 < y 0) (hyR : y 0 < R)
    (hy' : ‖(Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y')).1‖ < R)
    (heq : Tube.polar R c τ h y =
      Tube.core R c τ h (Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y'))) :
    ∃ T : E3 → E3, ContDiff ℝ ∞ T ∧ T y = y' ∧
      (∀ z, 0 < z 0 → Tube.core R c τ h (Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm (T z)))
        = Tube.polar R c τ h z) ∧
      (∀ z, 0 < z 0 → ‖(Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm (T z))).1‖ = z 0) ∧
      ∀ z, z 0 < ρ → PullsBackNear (warpedMetric (fun r => c * tubeF ρ r) fun r => c * tubeH ρ r)
        (warpedMetric Real.exp Real.exp) T z := by
  obtain ⟨γ, hγy, hγcore, hγnorm⟩ := exists_isometry_polar_core hR hc hh hy0 hyR hy' heq
  exact ⟨fun z => UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm (fermiHoro c z))),
    contDiff_fermiHoro_isometry c γ, hγy, hγcore, hγnorm,
    fun z hz => pullsBackNear_tube_fermiHoro γ hz⟩

/-- **Core to tube.** Let a point `y` of horospherical coordinates in the tube of radius `R`
about the axis and a point `y'` of the polar coordinates of the tube, off the core and at
distance less than `ρ` from it, have the same image in the solid torus. Then a map of
three-space, smooth at `y`, sends `y` to `y'`, commutes with the parametrisations near `y`, and
pulls the metric of the tube back to the hyperbolic metric. -/
theorem exists_transition_core_polar {R c τ h ρ : ℝ} (hR : 0 < R) (hc : 0 < c) (hh : h ≠ 0)
    {y y' : E3} (hy0 : 0 < y' 0) (hyR : y' 0 < R) (hyρ : y' 0 < ρ)
    (hy : ‖(Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y)).1‖ < R)
    (heq : Tube.core R c τ h (Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y)) =
      Tube.polar R c τ h y') :
    ∃ σ : E3 → E3, ContDiffAt ℝ ∞ σ y ∧ σ y = y' ∧
      (∀ᶠ z in 𝓝 y, Tube.polar R c τ h (σ z) =
        Tube.core R c τ h (Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm z))) ∧
      PullsBackNear (warpedMetric Real.exp Real.exp)
        (warpedMetric (fun r => c * tubeF ρ r) fun r => c * tubeH ρ r) σ y := by
  obtain ⟨γ, hγy, hγcore, -⟩ := exists_isometry_polar_core hR hc hh hy0 hyR hy heq.symm
  obtain ⟨σ, hσ, hσy, hr, -, hpb⟩ := exists_pullsBackNear_fermiHoro_symm (ρ := ρ) hc.ne' γ hy0 hyρ
  rw [hγy] at hσ hσy hr hpb
  refine ⟨σ, hσ, hσy, ?_, hpb⟩
  have hpos : ∀ᶠ z in 𝓝 y, 0 < (σ z) 0 := by
    have hcont : ContinuousAt (fun z => (σ z) 0) y :=
      (coord 0).continuous.continuousAt.comp hσ.continuousAt
    refine hcont.eventually (lt_mem_nhds ?_)
    change 0 < (σ y) 0
    rw [hσy]
    exact hy0
  filter_upwards [hr, hpos] with z hz hzpos
  rw [← hγcore (σ z) hzpos, hz]

end PinchedFilling

end Hyperbolic
