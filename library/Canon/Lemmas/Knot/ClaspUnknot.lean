/-
The clasp curves in the standard tube of the great circle of the 3-sphere are unknotted.
-/
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Knot.SphereCurveFamily
import Mathlib.Analysis.InnerProductSpace.Calculus
import Canon.Lemmas.Knot.SphereCable

/-!
# Clasp curves around the great circle are unknotted

The standard tube `(θ, w) ↦ (e^{iθ}, w) / √(1 + |w|²)` of the great circle `θ ↦ (e^{iθ}, 0)` of the
3-sphere carries the clasp curve `t ↦ (c sin t, a + r cos t + i ρ sin 2t)` to a knot.  For
`π < c < 2π` the two turning loops of the curve are hooked into each other inside the solid torus,
but in the 3-sphere the knot is trivial: this file gives an isotopy to the great circle.

Points of the sphere are written as rays in `ℝ⁴ = ℂ²`.  The isotopy has three steps.

* The disc coordinate is translated until the figure eight `r cos t + i ρ sin 2t` is centred at
  the core (`Knot.Tube.claspKnot_isotopic`).
* The first complex coordinate `e^{i c sin t}` moves along a straight line to `-i sin t`, while the
  second stays the figure eight (`Knot.SphereTube.claspRay`).  The figure eight alone separates
  all pairs of parameters except `π/2` and `3π/2`, and at these two the first coordinates stay on
  opposite sides of the real axis.
* The curve `(-i sin t, r cos t + i ρ sin 2t)` moves along a straight line to `(0, e^{it})`
  (`Knot.SphereTube.claspRay'`).

A closed curve `g` in `ℝ⁴` that avoids the origin gives the closed curve `t ↦ g t / ‖g t‖` on the
unit sphere; the radial projection is injective on `g` when no two points of `g` are positive
multiples of each other, and it has non-zero velocity where the velocity of `g` is not a multiple
of the position.

## Main results

* `Knot.Link.exists_isotopic_of_rayFamily`: a jointly smooth family of closed curves in punctured
  four-space, read up to positive scaling, gives two isotopic knots in the 3-sphere, the radial
  projections of the curves at the two ends.
* `Knot.SphereTube.clasp_isotopic_greatCircle`: the knot carried by the standard tube from a
  clasp curve with `π < c < 2π` is isotopic to the great circle.
-/

open scoped Manifold ContDiff
open Metric Real

noncomputable section

namespace Knot

namespace Link

/-- A jointly smooth family `G u` of closed curves in `ℝ⁴` such that, for `u` in `[0, 1]`, the
curve `G u` avoids the origin, has period `2π`, has a velocity that is nowhere a multiple of the
position, and has no two points on a common ray from the origin other than those at parameters
that differ by a multiple of `2π`, gives an isotopy in the 3-sphere: the radial projections of
`G 0` and of `G 1` are isotopic knots. -/
theorem exists_isotopic_of_rayFamily (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 4))
    (hG : ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 p.2)
    (hne : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, G u t ≠ 0)
    (hper : ∀ u ∈ Set.Icc (0 : ℝ) 1, Function.Periodic (G u) (2 * Real.pi))
    (hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ (t μ : ℝ), deriv (G u) t ≠ μ • G u t)
    (hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ (s t μ : ℝ), 0 < μ → G u s = μ • G u t →
      ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∃ L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, L.IsotopicB L' ∧
      (∀ t, (L 0 t : EuclideanSpace ℝ (Fin 4)) = ‖G 0 t‖⁻¹ • G 0 t) ∧
      (∀ t, (L' 0 t : EuclideanSpace ℝ (Fin 4)) = ‖G 1 t‖⁻¹ • G 1 t) := by
  set σ : ℝ → ℝ := Real.smoothTransition with hσ
  have hσm : ∀ u, σ u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  -- the family, run through by the smooth step function
  have hH : ContDiff ℝ ∞ fun p : ℝ × ℝ => G (σ p.1) p.2 :=
    hG.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hH0 : ∀ p : ℝ × ℝ, G (σ p.1) p.2 ≠ 0 := fun p => hne _ (hσm p.1) p.2
  have hΓ : ContDiff ℝ ∞ fun p : ℝ × ℝ => ‖G (σ p.1) p.2‖⁻¹ • G (σ p.1) p.2 :=
    ((hH.norm ℝ hH0).inv fun p => norm_ne_zero_iff.2 (hH0 p)).smul hH
  have hpair : ∀ u : ℝ, ContDiff ℝ ∞ fun t : ℝ => (u, t) := fun u =>
    contDiff_const.prodMk contDiff_id
  have hcurve : ∀ u, ContDiff ℝ ∞ (G (σ u)) := fun u => hH.comp (hpair u)
  have hcurve' : ∀ u, ContDiff ℝ ∞ fun t => ‖G (σ u) t‖⁻¹ • G (σ u) t := fun u =>
    (((hcurve u).norm ℝ fun t => hne _ (hσm u) t).inv fun t =>
      norm_ne_zero_iff.2 (hne _ (hσm u) t)).smul (hcurve u)
  have hmem : ∀ u t, ‖G (σ u) t‖⁻¹ • G (σ u) t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    intro u t
    have h0 : ‖G (σ u) t‖ ≠ 0 := norm_ne_zero_iff.2 (hne _ (hσm u) t)
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  have hper' : ∀ u, Function.Periodic (fun t => ‖G (σ u) t‖⁻¹ • G (σ u) t) (2 * Real.pi) := by
    intro u t
    show ‖G (σ u) (t + 2 * Real.pi)‖⁻¹ • G (σ u) (t + 2 * Real.pi) = _
    rw [hper _ (hσm u) t]
  have hderiv' : ∀ u t, deriv (fun t => ‖G (σ u) t‖⁻¹ • G (σ u) t) t ≠ 0 := by
    intro u t h
    have h0 : ‖G (σ u) t‖ ≠ 0 := norm_ne_zero_iff.2 (hne _ (hσm u) t)
    have hd : DifferentiableAt ℝ (G (σ u)) t := ((hcurve u).differentiable (by simp)) t
    have hn : DifferentiableAt ℝ (fun t => ‖G (σ u) t‖⁻¹) t :=
      ((hd.norm ℝ (hne _ (hσm u) t)).inv h0)
    rw [deriv_fun_smul hn hd] at h
    apply hderiv _ (hσm u) t (-(‖G (σ u) t‖ * deriv (fun t => ‖G (σ u) t‖⁻¹) t))
    have h1 : ‖G (σ u) t‖ • (‖G (σ u) t‖⁻¹ • deriv (G (σ u)) t +
        deriv (fun t => ‖G (σ u) t‖⁻¹) t • G (σ u) t) = 0 := by rw [h, smul_zero]
    rw [smul_add, smul_smul, mul_inv_cancel₀ h0, one_smul, smul_smul] at h1
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h1
  have hinj' : ∀ u (s t : ℝ), ‖G (σ u) s‖⁻¹ • G (σ u) s = ‖G (σ u) t‖⁻¹ • G (σ u) t →
      ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro u s t h
    have hs : 0 < ‖G (σ u) s‖ := norm_pos_iff.2 (hne _ (hσm u) s)
    have ht : 0 < ‖G (σ u) t‖ := norm_pos_iff.2 (hne _ (hσm u) t)
    refine hinj _ (hσm u) s t (‖G (σ u) s‖ * ‖G (σ u) t‖⁻¹) (by positivity) ?_
    have h1 : ‖G (σ u) s‖ • (‖G (σ u) s‖⁻¹ • G (σ u) s) =
        ‖G (σ u) s‖ • (‖G (σ u) t‖⁻¹ • G (σ u) t) := by rw [h]
    rwa [smul_smul, mul_inv_cancel₀ hs.ne', one_smul, smul_smul] at h1
  have hone : ∀ i j : Fin 1, i = j := fun i j => Subsingleton.elim i j
  refine ⟨ofSphereCurve (fun _ t => ‖G (σ 0) t‖⁻¹ • G (σ 0) t) (fun _ => hcurve' 0)
      (fun _ => hmem 0) (fun _ => hper' 0) (fun _ => hderiv' 0)
      (fun i j s t h => ⟨hone i j, hinj' 0 s t h⟩),
    ofSphereCurve (fun _ t => ‖G (σ 1) t‖⁻¹ • G (σ 1) t) (fun _ => hcurve' 1)
      (fun _ => hmem 1) (fun _ => hper' 1) (fun _ => hderiv' 1)
      (fun i j s t h => ⟨hone i j, hinj' 1 s t h⟩), ?_, ?_, ?_⟩
  · refine isotopic_of_sphereCurveFamily _ _ (fun u _ t => ‖G (σ u) t‖⁻¹ • G (σ u) t)
      (fun _ => hΓ) (fun u _ _ t => hmem u t) (fun u _ _ => hper' u) (fun u _ _ t => hderiv' u t)
      (fun u _ i j s t h => ⟨hone i j, hinj' u s t h⟩) (fun i t => ?_) (fun i t => ?_)
    · rw [ofSphereCurve_apply]
    · rw [ofSphereCurve_apply]
  · intro t
    rw [ofSphereCurve_apply, hσ, Real.smoothTransition.zero]
  · intro t
    rw [ofSphereCurve_apply, hσ, Real.smoothTransition.one]

end Link

namespace SphereTube

/-- The curves of the second step: the first complex coordinate moves from `e^{i c sin t}` at
`u = 0` to `-i sin t` at `u = 1`, the second is the figure eight `r cos t + i ρ sin 2t`. -/
def claspRay (c r ρ u t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[(1 - u) * cos (c * sin t), (1 - u) * sin (c * sin t) - u * sin t, r * cos t,
    ρ * sin (2 * t)]

/-- The curves of the third step, from `(-i sin t, r cos t + i ρ sin 2t)` at `v = 0` to
`(0, e^{it})` at `v = 1`. -/
def claspRay' (r ρ v t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[0, -((1 - v) * sin t), ((1 - v) * r + v) * cos t, (1 - v) * ρ * sin (2 * t) + v * sin t]

/-- The first coordinate of the curves of the second step. -/
theorem claspRay_apply_zero (c r ρ u t : ℝ) :
    claspRay c r ρ u t 0 = (1 - u) * cos (c * sin t) := rfl

/-- The second coordinate of the curves of the second step. -/
theorem claspRay_apply_one (c r ρ u t : ℝ) :
    claspRay c r ρ u t 1 = (1 - u) * sin (c * sin t) - u * sin t := rfl

/-- The third coordinate of the curves of the second step. -/
theorem claspRay_apply_two (c r ρ u t : ℝ) : claspRay c r ρ u t 2 = r * cos t := rfl

/-- The fourth coordinate of the curves of the second step. -/
theorem claspRay_apply_three (c r ρ u t : ℝ) : claspRay c r ρ u t 3 = ρ * sin (2 * t) := rfl

/-- The first coordinate of the curves of the third step. -/
theorem claspRay'_apply_zero (r ρ v t : ℝ) : claspRay' r ρ v t 0 = 0 := rfl

/-- The second coordinate of the curves of the third step. -/
theorem claspRay'_apply_one (r ρ v t : ℝ) : claspRay' r ρ v t 1 = -((1 - v) * sin t) := rfl

/-- The third coordinate of the curves of the third step. -/
theorem claspRay'_apply_two (r ρ v t : ℝ) :
    claspRay' r ρ v t 2 = ((1 - v) * r + v) * cos t := rfl

/-- The fourth coordinate of the curves of the third step. -/
theorem claspRay'_apply_three (r ρ v t : ℝ) :
    claspRay' r ρ v t 3 = (1 - v) * ρ * sin (2 * t) + v * sin t := rfl

/-- The curves of the second step depend smoothly on both parameters. -/
theorem contDiff_claspRay (c r ρ : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => claspRay c r ρ p.1 p.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1) * cos (c * sin p.2)
    fun_prop
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1) * sin (c * sin p.2) - p.1 * sin p.2
    fun_prop
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => r * cos p.2
    fun_prop
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => ρ * sin (2 * p.2)
    fun_prop

/-- The curves of the third step depend smoothly on both parameters. -/
theorem contDiff_claspRay' (r ρ : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => claspRay' r ρ p.1 p.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun _ : ℝ × ℝ => (0 : ℝ)
    fun_prop
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => -((1 - p.1) * sin p.2)
    fun_prop
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => ((1 - p.1) * r + p.1) * cos p.2
    fun_prop
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1) * ρ * sin (2 * p.2) + p.1 * sin p.2
    fun_prop

/-- The function `t ↦ sin (2 t)` has period `2 π`. -/
theorem sin_two_mul_add_two_pi (t : ℝ) : sin (2 * (t + 2 * π)) = sin (2 * t) := by
  have h2 : 2 * (t + 2 * π) = 2 * t + (2 : ℕ) * (2 * π) := by push_cast; ring
  rw [h2, sin_add_nat_mul_two_pi]

/-- The curves of the second step have period `2π`. -/
theorem claspRay_periodic (c r ρ u : ℝ) : Function.Periodic (claspRay c r ρ u) (2 * π) := by
  intro t
  simp only [claspRay, sin_add_two_pi, cos_add_two_pi, sin_two_mul_add_two_pi]

/-- The curves of the third step have period `2π`. -/
theorem claspRay'_periodic (r ρ v : ℝ) : Function.Periodic (claspRay' r ρ v) (2 * π) := by
  intro t
  simp only [claspRay', sin_add_two_pi, cos_add_two_pi, sin_two_mul_add_two_pi]

/-- At the two parameters where the figure eight passes through the core, the first complex
coordinate of the curves of the second step is not real. -/
theorem claspRay_one_ne_zero {c u : ℝ} (hc : sin c < 0) (hu : u ∈ Set.Icc (0 : ℝ) 1) {t : ℝ}
    (ht : cos t = 0) : (1 - u) * sin (c * sin t) - u * sin t ≠ 0 := by
  have h1 : sin t ^ 2 = 1 := by
    have e := sin_sq_add_cos_sq t
    rw [ht] at e
    linarith
  have hneg : (1 - u) * sin c - u < 0 := by
    rcases hu.1.eq_or_lt with h0 | h0
    · rw [← h0]
      linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (neg_nonneg.2 hc.le)]
  have h1' : sin t ^ 2 = 1 ^ 2 := by rw [h1]; norm_num
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1' with h2 | h2
  · rw [h2, mul_one, mul_one]
    exact hneg.ne
  · rw [h2, mul_neg, mul_one, sin_neg]
    intro h
    linarith

/-- The coordinates of the velocity of a smooth curve in `ℝ⁴` are the derivatives of its
coordinates. -/
theorem deriv_apply_of_contDiff {g : ℝ → EuclideanSpace ℝ (Fin 4)} (hg : ContDiff ℝ ∞ g)
    (i : Fin 4) {d t : ℝ} (h : HasDerivAt (fun s => g s i) d t) : deriv g t i = d :=
  (hasDerivAt_euclidean_iff.1 ((hg.differentiable (by simp)) t).hasDerivAt i).unique h

/-- Each curve of a smooth family of curves in `ℝ⁴` is smooth. -/
theorem contDiff_curve_of_family {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 4)}
    (hG : ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 p.2) (u : ℝ) : ContDiff ℝ ∞ (G u) := by
  have hpair : ContDiff ℝ ∞ fun t : ℝ => (u, t) := contDiff_const.prodMk contDiff_id
  exact hG.comp hpair

/-- The curves of the second step avoid the origin. -/
theorem claspRay_ne_zero {c r ρ : ℝ} (hc : sin c < 0) (hr : r ≠ 0) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) : claspRay c r ρ u t ≠ 0 := by
  intro h
  have h1 : claspRay c r ρ u t 1 = 0 := by rw [h]; rfl
  have h2 : claspRay c r ρ u t 2 = 0 := by rw [h]; rfl
  rw [claspRay_apply_two] at h2
  rw [claspRay_apply_one] at h1
  exact claspRay_one_ne_zero hc hu ((mul_eq_zero.1 h2).resolve_left hr) h1

/-- The velocity of a curve of the second step is nowhere a multiple of the position. -/
theorem deriv_claspRay_ne_smul (c : ℝ) {r ρ : ℝ} (hr : r ≠ 0) (hρ : ρ ≠ 0) (u t μ : ℝ) :
    deriv (claspRay c r ρ u) t ≠ μ • claspRay c r ρ u t := by
  intro h
  have hg := contDiff_curve_of_family (contDiff_claspRay c r ρ) u
  have h2 : r * -sin t = μ * (r * cos t) := by
    rw [← deriv_apply_of_contDiff hg 2 ((hasDerivAt_cos t).const_mul r), h]
    rfl
  have h3 : ρ * (2 * cos (2 * t)) = μ * (ρ * sin (2 * t)) := by
    rw [← deriv_apply_of_contDiff hg 3 ((hasDerivAt_sin_mul 2 t).const_mul ρ), h]
    rfl
  have h2' : -sin t = μ * cos t := mul_left_cancel₀ hr (by linarith)
  have h3' : 2 * cos (2 * t) = μ * sin (2 * t) := mul_left_cancel₀ hρ (by linarith)
  rw [cos_two_mul, sin_two_mul] at h3'
  have e := sin_sq_add_cos_sq t
  have h4 : μ * (2 * sin t * cos t) = -2 * sin t ^ 2 := by
    calc μ * (2 * sin t * cos t) = 2 * sin t * (μ * cos t) := by ring
      _ = 2 * sin t * -sin t := by rw [← h2']
      _ = -2 * sin t ^ 2 := by ring
  have hc0 : cos t ^ 2 = 0 := by linarith
  have hc1 : cos t = 0 := (pow_eq_zero_iff (two_ne_zero)).1 hc0
  rw [hc1, mul_zero] at h2'
  have hs1 : sin t = 0 := by linarith
  rw [hc1, hs1] at e
  norm_num at e

/-- Two points of a curve of the second step lie on a common ray from the origin only if their
parameters differ by a multiple of `2π`. -/
theorem claspRay_injective {c r ρ : ℝ} (hc : sin c < 0) (hr : r ≠ 0) (hρ : ρ ≠ 0) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) {s t μ : ℝ} (hμ : 0 < μ)
    (h : claspRay c r ρ u s = μ • claspRay c r ρ u t) : ∃ k : ℤ, s - t = k * (2 * π) := by
  have h1 : (1 - u) * sin (c * sin s) - u * sin s =
      μ * ((1 - u) * sin (c * sin t) - u * sin t) := by
    rw [← claspRay_apply_one c r ρ u s, h]; rfl
  have h2 : r * cos s = μ * (r * cos t) := by
    rw [← claspRay_apply_two c r ρ u s, h]; rfl
  have h3 : ρ * sin (2 * s) = μ * (ρ * sin (2 * t)) := by
    rw [← claspRay_apply_three c r ρ u s, h]; rfl
  have hcs : cos s = μ * cos t := mul_left_cancel₀ hr (by linarith)
  have hss : sin (2 * s) = μ * sin (2 * t) := mul_left_cancel₀ hρ (by linarith)
  rw [sin_two_mul, sin_two_mul] at hss
  have hprod : cos s * (sin s - sin t) = 0 := by
    have : 2 * sin s * cos s = 2 * sin t * cos s := by rw [hss, hcs]; ring
    linarith
  have es := sin_sq_add_cos_sq s
  have et := sin_sq_add_cos_sq t
  by_cases hc0 : cos s = 0
  · have hct : cos t = 0 := by
      rw [hc0] at hcs
      exact (mul_eq_zero.1 hcs.symm).resolve_left hμ.ne'
    have hsq : sin s ^ 2 = sin t ^ 2 := by
      rw [hc0] at es
      rw [hct] at et
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h4 | h4
    · exact exists_int_sub_eq_of_cos_eq_of_sin_eq (by rw [hc0, hct]) h4
    · exfalso
      have h5 : c * sin s = -(c * sin t) := by rw [h4]; ring
      rw [h5, sin_neg, h4] at h1
      have h6 : (1 + μ) * ((1 - u) * sin (c * sin t) - u * sin t) = 0 := by linarith
      rcases mul_eq_zero.1 h6 with h7 | h7
      · linarith
      · exact claspRay_one_ne_zero hc hu hct h7
  · have h4 : sin s = sin t := by
      have := (mul_eq_zero.1 hprod).resolve_left hc0
      linarith
    have hct : cos t ≠ 0 := by
      intro h5
      rw [h5, mul_zero] at hcs
      exact hc0 hcs
    have h5 : (μ ^ 2 - 1) * cos t ^ 2 = 0 := by
      rw [h4, hcs] at es
      nlinarith
    have h6 : μ ^ 2 = 1 := by
      have := (mul_eq_zero.1 h5).resolve_right (pow_ne_zero 2 hct)
      linarith
    have h7 : μ = 1 := by nlinarith
    rw [h7, one_mul] at hcs
    exact exists_int_sub_eq_of_cos_eq_of_sin_eq hcs h4

/-- The curves of the third step avoid the origin. -/
theorem claspRay'_ne_zero {r ρ : ℝ} (hr : 0 < r) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    claspRay' r ρ v t ≠ 0 := by
  intro h
  have h1 : -((1 - v) * sin t) = 0 := by rw [← claspRay'_apply_one r ρ v t, h]; rfl
  have h2 : ((1 - v) * r + v) * cos t = 0 := by rw [← claspRay'_apply_two r ρ v t, h]; rfl
  have h3 : (1 - v) * ρ * sin (2 * t) + v * sin t = 0 := by
    rw [← claspRay'_apply_three r ρ v t, h]; rfl
  have hrv : 0 < (1 - v) * r + v := by
    rcases hv.1.eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hv.2) hr.le]
  have hct : cos t = 0 := (mul_eq_zero.1 h2).resolve_left hrv.ne'
  rw [sin_two_mul, hct, mul_zero, mul_zero, zero_add] at h3
  have hst : sin t = 0 := by linarith
  have e := sin_sq_add_cos_sq t
  rw [hct, hst] at e
  norm_num at e

/-- The velocity of a curve of the third step is nowhere a multiple of the position. -/
theorem deriv_claspRay'_ne_smul {r : ℝ} (hr : 0 < r) (ρ : ℝ) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (t μ : ℝ) :
    deriv (claspRay' r ρ v) t ≠ μ • claspRay' r ρ v t := by
  intro h
  have hg := contDiff_curve_of_family (contDiff_claspRay' r ρ) v
  have hrv : 0 < (1 - v) * r + v := by
    rcases hv.1.eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hv.2) hr.le]
  have h1 : -((1 - v) * cos t) = μ * -((1 - v) * sin t) := by
    rw [← deriv_apply_of_contDiff hg 1 (((hasDerivAt_sin t).const_mul (1 - v)).neg), h]
    rfl
  have h2 : ((1 - v) * r + v) * -sin t = μ * (((1 - v) * r + v) * cos t) := by
    rw [← deriv_apply_of_contDiff hg 2 ((hasDerivAt_cos t).const_mul ((1 - v) * r + v)), h]
    rfl
  have h3 : (1 - v) * ρ * (2 * cos (2 * t)) + v * cos t =
      μ * ((1 - v) * ρ * sin (2 * t) + v * sin t) := by
    rw [← deriv_apply_of_contDiff hg 3
      (((hasDerivAt_sin_mul 2 t).const_mul ((1 - v) * ρ)).add
        ((hasDerivAt_sin t).const_mul v)), h]
    rfl
  have h2' : -sin t = μ * cos t := mul_left_cancel₀ hrv.ne' (by linarith)
  have e := sin_sq_add_cos_sq t
  have hcs : cos t = μ * sin t := by
    rcases hv.2.eq_or_lt with h0 | h0
    · rw [h0] at h3
      simpa using h3
    · have h4 : (1 - v) * cos t = (1 - v) * (μ * sin t) := by linarith
      exact mul_left_cancel₀ (sub_pos.2 h0).ne' h4
  have hc0 : cos t = 0 := by
    have : (1 + μ ^ 2) * cos t = 0 := by
      have : cos t = -(μ ^ 2 * cos t) := by
        calc cos t = μ * sin t := hcs
          _ = μ * -(μ * cos t) := by rw [← h2', neg_neg]
          _ = -(μ ^ 2 * cos t) := by ring
      linarith
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  rw [hc0, mul_zero] at h2'
  have hs0 : sin t = 0 := by linarith
  rw [hc0, hs0] at e
  norm_num at e

/-- Two points of a curve of the third step lie on a common ray from the origin only if their
parameters differ by a multiple of `2π`. -/
theorem claspRay'_injective {r : ℝ} (hr : 0 < r) (ρ : ℝ) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1)
    {s t μ : ℝ} (hμ : 0 < μ) (h : claspRay' r ρ v s = μ • claspRay' r ρ v t) :
    ∃ k : ℤ, s - t = k * (2 * π) := by
  have hrv : 0 < (1 - v) * r + v := by
    rcases hv.1.eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hv.2) hr.le]
  have h1 : -((1 - v) * sin s) = μ * -((1 - v) * sin t) := by
    rw [← claspRay'_apply_one r ρ v s, h]; rfl
  have h2 : ((1 - v) * r + v) * cos s = μ * (((1 - v) * r + v) * cos t) := by
    rw [← claspRay'_apply_two r ρ v s, h]; rfl
  have h3 : (1 - v) * ρ * sin (2 * s) + v * sin s =
      μ * ((1 - v) * ρ * sin (2 * t) + v * sin t) := by
    rw [← claspRay'_apply_three r ρ v s, h]; rfl
  have hcs : cos s = μ * cos t := mul_left_cancel₀ hrv.ne' (by linarith)
  have hss : sin s = μ * sin t := by
    rcases hv.2.eq_or_lt with h0 | h0
    · rw [h0] at h3
      simpa using h3
    · have h4 : (1 - v) * sin s = (1 - v) * (μ * sin t) := by linarith
      exact mul_left_cancel₀ (sub_pos.2 h0).ne' h4
  have es := sin_sq_add_cos_sq s
  have et := sin_sq_add_cos_sq t
  have hμ1 : μ = 1 := by
    rw [hss, hcs] at es
    have : μ ^ 2 = 1 := by nlinarith
    nlinarith
  rw [hμ1, one_mul] at hcs hss
  exact exists_int_sub_eq_of_cos_eq_of_sin_eq hcs hss

/-- A point of the standard tube is the radial projection of `(e^{iθ}, w)`. -/
theorem tubeFun_zero_eq_smul (p : ℝ × ℂ) :
    tubeFun 0 p = ‖(!₂[cos p.1, sin p.1, p.2.re, p.2.im] : EuclideanSpace ℝ (Fin 4))‖⁻¹ •
      !₂[cos p.1, sin p.1, p.2.re, p.2.im] := by
  have htw : twist 0 p = p.2 := by simp [twist]
  have hv : ‖(!₂[cos p.1, sin p.1, p.2.re, p.2.im] : EuclideanSpace ℝ (Fin 4))‖ = rho p := by
    have h := norm_tubeFun 0 p
    unfold tubeFun at h
    rw [htw, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (rho_pos p),
      inv_mul_eq_iff_eq_mul₀ (rho_pos p).ne', mul_one] at h
    exact h
  unfold tubeFun
  rw [htw, hv]

/-- The knot carried by the standard tube of the great circle of the 3-sphere from the clasp curve
`t ↦ (c sin t, a + r cos t + i ρ sin 2t)` with `π < c < 2π` is isotopic to the great circle: in
the 3-sphere the clasp comes undone. -/
theorem clasp_isotopic_greatCircle {c a r ρ : ℝ} (hc : π < c) (hc2 : c < 2 * π) (hr : 0 < r)
    (hρ : ρ ≠ 0) (D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hD : ∀ t, D 0 t = tube 0 0 (c * sin t, ⟨a + r * cos t, ρ * sin (2 * t)⟩)) :
    D.IsotopicB greatCircle := by
  have hc0 : 0 < c := pi_pos.trans hc
  have hsin : sin c < 0 := by
    have h1 : 0 < sin (c - π) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [sin_sub_pi] at h1
    linarith
  have e1 : D = (tube 0).claspKnot 0 c a r ρ hc0 hc2 hc.ne' hr.ne' hρ := by
    refine Link.ext fun i t => ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [hD, Tube.claspKnot_apply]
  have s1 : D.IsotopicB ((tube 0).claspKnot 0 c 0 r ρ hc0 hc2 hc.ne' hr.ne' hρ) := by
    rw [e1]
    exact (tube 0).claspKnot_isotopic 0 hc0 hc2 hc.ne' hr.ne' hρ hc0 hc2 hc.ne' hr.ne' hρ
      (mul_self_pos.2 (sub_ne_zero.2 hc.ne')) (mul_self_pos.2 hr.ne') (mul_self_pos.2 hρ)
  obtain ⟨L₁, L₂, h12, hL₁, hL₂⟩ := Link.exists_isotopic_of_rayFamily (claspRay c r ρ)
    (contDiff_claspRay c r ρ) (fun u hu t => claspRay_ne_zero hsin hr.ne' hu t)
    (fun u _ => claspRay_periodic c r ρ u)
    (fun u _ t μ => deriv_claspRay_ne_smul c hr.ne' hρ u t μ)
    (fun u hu s t μ hμ h => claspRay_injective hsin hr.ne' hρ hu hμ h)
  obtain ⟨L₃, L₄, h34, hL₃, hL₄⟩ := Link.exists_isotopic_of_rayFamily (claspRay' r ρ)
    (contDiff_claspRay' r ρ) (fun v hv t => claspRay'_ne_zero hr hv t)
    (fun v _ => claspRay'_periodic r ρ v)
    (fun v hv t μ => deriv_claspRay'_ne_smul hr ρ hv t μ)
    (fun v hv s t μ hμ h => claspRay'_injective hr ρ hv hμ h)
  have e2 : (tube 0).claspKnot 0 c 0 r ρ hc0 hc2 hc.ne' hr.ne' hρ = L₁ := by
    refine Link.ext fun i t => Subtype.ext ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [hL₁]
    have h1 : claspRay c r ρ 0 t =
        !₂[cos (c * sin t), sin (c * sin t), 0 + r * cos t, ρ * sin (2 * t)] := by
      simp [claspRay]
    rw [h1]
    exact tubeFun_zero_eq_smul (c * sin t, ⟨0 + r * cos t, ρ * sin (2 * t)⟩)
  have e3 : L₂ = L₃ := by
    refine Link.ext fun i t => Subtype.ext ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [hL₂, hL₃]
    have h1 : claspRay c r ρ 1 t = claspRay' r ρ 0 t := by simp [claspRay, claspRay']
    rw [h1]
  have e4 : L₄ = axisCircle := by
    refine Link.ext fun i t => Subtype.ext ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [hL₄, coe_axisCircle]
    have h1 : claspRay' r ρ 1 t = torusPoint 0 1 0 t := by simp [claspRay', torusPoint]
    have hn : ‖torusPoint 0 1 0 t‖ = 1 := by
      have h2 := torusPoint.mem_sphere (r₁ := 0) (r₂ := 1) 0 t (by norm_num)
      rwa [mem_sphere_zero_iff_norm] at h2
    rw [h1, hn, inv_one, one_smul]
  rw [e2] at s1
  rw [e3] at h12
  rw [e4] at h34
  exact ((s1.trans h12).trans h34).trans axisCircle_isotopic_greatCircle

end SphereTube

end Knot
