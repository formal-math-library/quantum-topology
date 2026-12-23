/-
The coordinates of a twisted field have no zeros.
-/
import Canon.Lemmas.EulerStructure.TubeTwist
import Canon.Lemmas.Knot.RadialShrink

/-!
# The coordinates of a twisted field have no zeros

The coordinates of a twisted field have no zeros, and the derivative of a radial map of the disc.

* `FurtherTheory.ChargeChern.twistCoords_ne_zero`: there are no zeros.
* `FurtherTheory.ChargeChern.fderiv_radialShrink_self`: the derivative along the radius.
-/

open scoped Manifold ContDiff

namespace FurtherTheory.ChargeChern

open Manifold3.ZeroSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {l K : Knot.Link (𝓡 3) M 1}

/-- The coordinates of a twist do not vanish. -/
theorem twistCoords_ne_zero (q : ℂ) : twistCoords q ≠ 0 := by
  intro h
  rw [twistCoords_eq] at h
  have hc := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  simp only [Prod.fst_zero, Prod.snd_zero, mul_eq_zero, Complex.ofReal_eq_zero,
    div_eq_zero_iff] at hc hs
  rcases hs with (hs | hs) | hs
  · simpa [hc, hs] using Real.sin_sq_add_cos_sq (Real.pi * ‖q‖)
  · simp [hs] at hc
  · simp [hs] at hc

/-- On the unit circle the coordinates of a twist are those of the field against the core. -/
theorem twistCoords_of_norm_eq_one {q : ℂ} (hq : ‖q‖ = 1) : twistCoords q = (-1, 0) := by
  rw [twistCoords_eq, hq]
  simp

/-- The differential of a radial shrinking on a radial vector. -/
theorem fderiv_radialShrink_self {S : ℝ} (hS : 0 ≤ S) (x : ℂ) :
    fderiv ℝ (Knot.radialShrink S) x x =
      ((1 + S * ‖x‖ ^ 2) * Real.sqrt (1 + S * ‖x‖ ^ 2))⁻¹ • x := by
  have hA : 0 < 1 + S * ‖x‖ ^ 2 := by positivity
  have hfun : (fun s : ℝ => Knot.radialShrink S (s • x)) =
      fun s : ℝ => ((Real.sqrt (1 + S * ‖x‖ ^ 2 * s ^ 2))⁻¹ * s) • x := by
    funext s
    rw [Knot.radialShrink, Complex.normSq_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, smul_smul]
    ring_nf
  have hd : HasDerivAt (fun s : ℝ => Knot.radialShrink S (s • x))
      (fderiv ℝ (Knot.radialShrink S) x x) 1 := by
    have h : HasFDerivAt (Knot.radialShrink S) (fderiv ℝ (Knot.radialShrink S) x)
        ((1 : ℝ) • x) := by
      rw [one_smul]
      exact (((Knot.contDiff_radialShrink (g := fun _ : ℂ => S) contDiff_const contDiff_id
        fun _ => hS).differentiable (by simp)) x).hasFDerivAt
    have h' := h.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const x)
    simp only [one_smul, id_eq] at h'
    exact h'
  rw [hfun] at hd
  refine hd.unique (HasDerivAt.smul_const ?_ x)
  have h1 : HasDerivAt (fun s : ℝ => 1 + S * ‖x‖ ^ 2 * s ^ 2) (2 * (S * ‖x‖ ^ 2)) 1 := by
    have h := ((hasDerivAt_pow 2 (1 : ℝ)).const_mul (S * ‖x‖ ^ 2)).const_add 1
    exact h.congr_deriv (by norm_num; ring)
  have hsq : Real.sqrt (1 + S * ‖x‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hA).ne'
  have h2 := ((h1.sqrt (by simpa using hA.ne')).inv (by simpa using hsq)).mul
    (hasDerivAt_id (1 : ℝ))
  convert h2 using 1
  · rfl
  · simp only [one_pow, mul_one, id_eq]
    rw [Real.sq_sqrt hA.le]
    simp only [Pi.inv_apply, one_pow, mul_one]
    field_simp
    ring_nf

end FurtherTheory.ChargeChern
