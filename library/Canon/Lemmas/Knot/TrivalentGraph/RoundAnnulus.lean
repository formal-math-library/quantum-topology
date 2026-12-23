/-
A round annulus in the 3-sphere.
-/
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Knot.TrivalentGraph.SphereCharts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Topology.ContinuousMap.Basic

/-!
# A round annulus in the 3-sphere

The annulus between the circles of radius `1` and `3` in the plane `z = 0` of space, seen in the
3-sphere through the inverse stereographic projection and parametrised by the strip
`ℝ × [-1, 1]`: `Knot.KTG.roundAnnulus`.  It repeats after one step of the strip and is injective
on one step.  It is the restriction of a smooth immersion,
`Knot.KTG.exists_immersion_roundAnnulus`.
-/

open Set Metric Real
open scoped ContDiff

namespace Knot.KTG

/-- The round annulus in the plane `z = 0` of space, seen in the 3-sphere: the point `(t, s)` of
the strip goes to the point at the angle `2πt` of the circle of radius `2 + s`. -/
noncomputable def roundAnnulus :
    C(ℝ × Icc (-1 : ℝ) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨fun q => stereoInv
    !₂[(2 + (q.2 : ℝ)) * cos (2 * π * q.1), (2 + (q.2 : ℝ)) * sin (2 * π * q.1), 0], by
    refine continuous_stereoInv.comp ?_
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop⟩

/-- The round annulus repeats after one step of the strip. -/
theorem roundAnnulus_add_one (t : ℝ) (s : Icc (-1 : ℝ) 1) :
    roundAnnulus (t + 1, s) = roundAnnulus (t, s) := by
  have h : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
  show stereoInv _ = stereoInv _
  simp only [h, cos_add_two_pi, sin_add_two_pi]

/-- The round annulus is injective on one step of the strip. -/
theorem injOn_roundAnnulus : InjOn roundAnnulus {q | q.1 ∈ Ico (0 : ℝ) 1} := by
  rintro ⟨t, s⟩ ht ⟨t', s'⟩ ht' h
  have h' := stereoInv_injective h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h'
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have p1 : 0 < 2 + (s : ℝ) := by linarith [s.2.1]
  have p2 : 0 < 2 + (s' : ℝ) := by linarith [s'.2.1]
  have e : (2 + (s : ℝ)) ^ 2 = (2 + (s' : ℝ)) ^ 2 := by
    have a := cos_sq_add_sin_sq (2 * π * t)
    have b := cos_sq_add_sin_sq (2 * π * t')
    calc (2 + (s : ℝ)) ^ 2
        = ((2 + (s : ℝ)) * cos (2 * π * t)) ^ 2 + ((2 + (s : ℝ)) * sin (2 * π * t)) ^ 2 := by
          rw [mul_pow, mul_pow, ← mul_add, a, mul_one]
      _ = ((2 + (s' : ℝ)) * cos (2 * π * t')) ^ 2 + ((2 + (s' : ℝ)) * sin (2 * π * t')) ^ 2 := by
          rw [h0, h1]
      _ = (2 + (s' : ℝ)) ^ 2 := by rw [mul_pow, mul_pow, ← mul_add, b, mul_one]
  have hs : 2 + (s : ℝ) = 2 + (s' : ℝ) := (sq_eq_sq₀ p1.le p2.le).1 e
  rw [hs] at h0 h1
  have hc : cos (2 * π * t) = cos (2 * π * t') := mul_left_cancel₀ p2.ne' h0
  have hsin : sin (2 * π * t) = sin (2 * π * t') := mul_left_cancel₀ p2.ne' h1
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hsin)
  have hk' : t - t' = k := by
    have hpi : (2 * π) ≠ 0 := by positivity
    have : 2 * π * (t - t') = 2 * π * k := by linarith
    exact mul_left_cancel₀ hpi this
  have hk0 : k = 0 := by
    have h1 : (k : ℝ) < 1 := by linarith [ht.2, ht'.1]
    have h2 : (-1 : ℝ) < k := by linarith [ht.1, ht'.2]
    have h3 : k < 1 := by exact_mod_cast h1
    have h4 : -1 < k := by exact_mod_cast h2
    omega
  rw [hk0, Int.cast_zero, sub_eq_zero] at hk'
  have hss : s = s' := Subtype.ext (by linarith)
  rw [hk', hss]

/-- The round annulus is the restriction of a map of the plane that is a smooth immersion on the
strip. -/
theorem exists_immersion_roundAnnulus :
    ∃ F : ℝ × ℝ → EuclideanSpace ℝ (Fin 4), ∀ q : ℝ × Icc (-1 : ℝ) 1,
      F (q.1, q.2) = roundAnnulus q ∧ ContDiffAt ℝ ∞ F (q.1, q.2) ∧
        Function.Injective (fderiv ℝ F (q.1, q.2)) := by
  let P : ℝ × ℝ → (ℝ × ℝ) × ℝ :=
    fun q => (((2 + q.2) * cos (2 * π * q.1), (2 + q.2) * sin (2 * π * q.1)), 0)
  have hP : ContDiff ℝ ∞ P := by
    have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 * π * q.1 := by fun_prop
    have hr : ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 + q.2 := by fun_prop
    exact ((hr.mul h.cos).prodMk (hr.mul h.sin)).prodMk contDiff_const
  refine ⟨fun q => (stereoInv !₂[(P q).1.1, (P q).1.2, (P q).2] : EuclideanSpace ℝ (Fin 4)),
    fun ⟨t, s⟩ => ⟨rfl, (contDiff_stereoInv_triple.comp hP).contDiffAt, ?_⟩⟩
  refine injective_fderiv_comp (g := fun p : (ℝ × ℝ) × ℝ =>
      (stereoInv !₂[p.1.1, p.1.2, p.2] : EuclideanSpace ℝ (Fin 4))) (h := P)
    (contDiff_stereoInv_triple.differentiable (by simp) _) (hP.differentiable (by simp) _)
    (injective_fderiv_stereoInv_triple _) ?_
  have hr : HasFDerivAt (fun q : ℝ × ℝ => 2 + q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (t, (s : ℝ)) :=
    hasFDerivAt_snd.const_add 2
  have ha : HasFDerivAt (fun q : ℝ × ℝ => 2 * π * q.1)
      ((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℝ) (t, (s : ℝ)) := hasFDerivAt_fst.const_mul (2 * π)
  have hd : HasFDerivAt P _ (t, (s : ℝ)) :=
    ((hr.fun_mul ha.cos).prodMk (hr.fun_mul ha.sin)).prodMk (hasFDerivAt_const (0 : ℝ) _)
  rw [hd.fderiv]
  rintro ⟨a, b⟩ ⟨a', b'⟩ e
  simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.mk.injEq, neg_mul] at e
  have hs : (2 + (s : ℝ)) * (2 * π) ≠ 0 :=
    mul_ne_zero (by linarith [s.2.1]) (by positivity)
  have hcs := cos_sq_add_sin_sq (2 * π * t)
  have hb : b = b' := by
    linear_combination cos (2 * π * t) * e.1.1 + sin (2 * π * t) * e.1.2 - (b - b') * hcs
  refine Prod.ext (mul_left_cancel₀ hs ?_) hb
  linear_combination cos (2 * π * t) * e.1.2 - sin (2 * π * t) * e.1.1 -
    (2 + (s : ℝ)) * (2 * π) * (a - a') * hcs

end Knot.KTG
