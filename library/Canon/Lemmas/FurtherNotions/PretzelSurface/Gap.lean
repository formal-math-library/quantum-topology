import Canon.Lemmas.Knot.AlexanderOne.Chain.Linking
import Canon.Lemmas.Knot.CrossingTwist.Meridian

/-!
# Circles around the gaps of a row of holes

The circle around the `k`-th of the gaps at `k + 1/2` on the first axis lies in the plane `y = 0`,
has the gap as its centre and meets the plane `z = 0` in the points `3/8` to both sides of it.

## Main definitions

* `FurtherNotions.PlanarSurface.gapKnot`: the circle around a gap.
* `FurtherNotions.PlanarSurface.holeCurve`: the circle around a hole.

## Main results

* `FurtherNotions.PlanarSurface.curveLinkingNumber_gapKnot_left` and
  `FurtherNotions.PlanarSurface.curveLinkingNumber_gapKnot_right`: their linking numbers.
-/

open scoped Manifold ContDiff Topology unitInterval
open Knot Knot.CrossingTwist Set

noncomputable section

namespace FurtherNotions.PlanarSurface

/-- Coordinates around the gap at `x + 1/2`. -/
def gapChart (x : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x + 1 / 2 + (p 0 + p 1) / 6, p 1 - p 0, p 2]

/-- The chart in axis coordinates. -/
theorem gapChart_axisPoint (x s : ℝ) (w : ℂ) :
    gapChart x (axisPoint s w) = !₂[x + 1 / 2 + w.re / 6, -s, w.im] := by
  ext i
  fin_cases i <;> simp [gapChart, axisPoint] <;> ring

/-- The chart is smooth. -/
theorem contDiff_gapChart (x : ℝ) : ContDiff ℝ ∞ (gapChart x) := by
  have h : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p k := fun k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_const.add (((h 0).add (h 1)).div_const 6)
  · exact (h 1).sub (h 0)
  · exact h 2

/-- The chart is injective. -/
theorem gapChart_injective (x : ℝ) : Function.Injective (gapChart x) := fun p q h => by
  have h0 : x + 1 / 2 + (p 0 + p 1) / 6 = x + 1 / 2 + (q 0 + q 1) / 6 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 : p 1 - p 0 = q 1 - q 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 : gapChart x p 2 = gapChart x q 2 := by rw [h]
  ext i
  fin_cases i
  · show p 0 = q 0
    linarith
  · show p 1 = q 1
    linarith
  · exact h2

/-- The chart preserves the orientation. -/
theorem det_fderiv_gapChart_pos (x : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    0 < (fderiv ℝ (gapChart x) p).det := by
  let A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    Matrix.toLpLin 2 2 !![1 / 6, 1 / 6, 0; -1, 1, 0; 0, 0, 1]
  have hA : gapChart x = fun p => A.toContinuousLinearMap p + !₂[x + 1 / 2, 0, 0] := by
    funext p
    ext i
    fin_cases i <;> simp [gapChart, A, Matrix.toLpLin_apply, dotProduct,
      Fin.sum_univ_three] <;> ring
  rw [hA, fderiv_add_const, ContinuousLinearMap.fderiv, ContinuousLinearMap.det]
  show 0 < LinearMap.det A
  rw [LinearMap.det_toLpLin, Matrix.det_fin_three]
  simp

/-- The circle around the gap at `x + 1/2`. -/
def gapKnot (x : ℝ) : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  coreKnot (contDiff_gapChart x) (gapChart_injective x).injOn (det_fderiv_gapChart_pos x)

/-- The points of the circle. -/
theorem gapKnot_apply (x t : ℝ) :
    gapKnot x 0 t = !₂[x + 1 / 2 + 3 / 8 * Real.cos t, 0, 9 / 4 * Real.sin t] := by
  rw [gapKnot, coreKnot_apply, tubeMap, gapChart_axisPoint]
  ext i
  fin_cases i <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

/-- The points with first coordinate between two bounds form a convex set. -/
theorem convex_slab (a b : ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 3) | a ≤ p 0 ∧ p 0 ≤ b} := by
  have h := (convex_Icc a b).linear_preimage
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap
  exact h

/-- The circle around a gap lies over the gap. -/
theorem gapKnot_mem_slab (x t : ℝ) :
    gapKnot x 0 t ∈ {p : EuclideanSpace ℝ (Fin 3) | x + 1 / 8 ≤ p 0 ∧ p 0 ≤ x + 7 / 8} := by
  have h : gapKnot x 0 t 0 = x + 1 / 2 + 3 / 8 * Real.cos t := by rw [gapKnot_apply]; rfl
  rw [mem_ofPred_eq, h]
  constructor <;> linarith [Real.neg_one_le_cos t, Real.cos_le_one t]

/-- **Wide meridians.**  A closed curve around one of the two points in which the circle meets a
plane through the axis links the circle once. -/
theorem linkingIntegral_gapKnot_wide (x a : ℝ) {β : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hβ : ContDiff ℝ ∞ β) (hp : Function.Periodic β (2 * Real.pi))
    (h : ∀ t, β t = gapChart x (axisPoint (1 / 2 * Real.cos t)
      (((3 + 3 * Real.sin t : ℝ) : ℂ) * Complex.exp (a * Complex.I)))) :
    linkingIntegral (gapKnot x 0) β = 4 * Real.pi := by
  have hφ := contDiff_gapChart x
  have hinj := (gapChart_injective x).injOn (s := Skein.standardBall)
  have hdet := det_fderiv_gapChart_pos x
  have hrange : range (gapKnot x 0) = gapChart x '' coreSet := range_coreKnot hφ hinj hdet
  have hP : ∀ s : ℝ, ∀ w : ℂ, gapChart x (axisPoint s w) ∈ range (gapKnot x 0) ↔
      s = 0 ∧ Complex.normSq w = 81 / 16 := fun s w => by
    rw [hrange, (gapChart_injective x).mem_set_image]
    simp [coreSet]
  -- the homotopy to the small meridian misses the circle
  have key : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t b : ℝ,
      gapChart x (axisPoint ((1 - u) * (1 / 2 * Real.cos t) + u * Real.cos t)
        ((((1 - u) * (3 + 3 * Real.sin t) + u * (9 / 4 + Real.sin t / 4) : ℝ) : ℂ) *
          Complex.exp (b * Complex.I))) ∉ range (gapKnot x 0) := by
    rintro u ⟨hu0, hu1⟩ t b hm
    rw [hP, map_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq (Complex.exp _),
      Complex.norm_exp_ofReal_mul_I, one_pow, mul_one] at hm
    obtain ⟨h1, h2⟩ := hm
    have hc : Real.cos t = 0 := by
      have : ((1 - u) / 2 + u) * Real.cos t = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (by linarith)
    have hs := Real.sin_sq_add_cos_sq t
    rw [hc] at hs
    rcases sq_eq_one_iff.1 (show Real.sin t ^ 2 = 1 by linarith) with h | h
    · rw [h] at h2
      nlinarith
    · rw [h] at h2
      nlinarith
  have hℓ : ∀ z, curveLoop β hβ.continuous hp z ∉ range (gapKnot x 0) := fun z => by
    obtain ⟨t, rfl⟩ := exists_exp_eq z
    have h0 := key 0 ⟨le_rfl, zero_le_one⟩ t a
    simp only [sub_zero, one_mul, zero_mul, add_zero] at h0
    rwa [curveLoop_exp, h]
  have hμ : ∀ z, meridianLoop hφ 1 z ∉ range (gapKnot x 0) := fun z => by
    rw [hrange]
    exact meridianLoop_notMem hφ hinj one_pos le_rfl z
  rw [← linkingWith_mul_eq (((gapKnot x).contDiff 0).of_le ENat.LEInfty.out)
    ((gapKnot x).periodic 0) (hβ.of_le ENat.LEInfty.out) _ hℓ fun t => curveLoop_exp _ _ _ t]
  refine mul_eq_right₀ (by positivity) |>.2 (Int.cast_eq_one.2 (Eq.trans ?_
    (linkingWith_meridianLoop hφ hinj hdet one_pos le_rfl hμ)))
  let P : C(I × Circle, ℝ × ℂ) :=
    ⟨fun y => ((1 - (y.1 : ℝ)) * (1 / 2 * (y.2 : ℂ).re) + y.1 * (y.2 : ℂ).re,
      (((1 - (y.1 : ℝ)) * (3 + 3 * (y.2 : ℂ).im) + y.1 * (9 / 4 + (y.2 : ℂ).im / 4) : ℝ) : ℂ) *
        Complex.exp (((1 - (y.1 : ℝ)) * a : ℝ) * Complex.I)), by fun_prop⟩
  refine linkingWith_eq_of_homotopy _ _ _ _ ⟨fun y => gapChart x (axisPoint (P y).1 (P y).2),
    hφ.continuous.comp (contDiff_axisPoint.continuous.comp P.continuous)⟩ (fun y => ?_)
    (fun z => ?_) fun z => ?_
  · obtain ⟨u, z⟩ := y
    obtain ⟨t, rfl⟩ := exists_exp_eq z
    simpa only [ContinuousMap.coe_mk, P, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im] using key u u.2 t ((1 - u) * a)
  · obtain ⟨t, rfl⟩ := exists_exp_eq z
    rw [curveLoop_exp, h]
    simp [P, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · obtain ⟨t, rfl⟩ := exists_exp_eq z
    rw [meridianLoop, curveLoop_exp]
    simp [P, meridianCurve, tubeMap, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]

/-- The circle of radius `1/2` around the hole at `x`. -/
def holeCurve (x t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x + 1 / 2 * Real.sin t, -(1 / 2 * Real.cos t), 0]

/-- The circle around a hole is smooth. -/
theorem contDiff_holeCurve (x : ℝ) : ContDiff ℝ ∞ (holeCurve x) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_const.add (contDiff_const.mul Real.contDiff_sin)
  · exact (contDiff_const.mul Real.contDiff_cos).neg
  · exact contDiff_const

/-- The circle around a hole has period `2π`. -/
theorem periodic_holeCurve (x : ℝ) : Function.Periodic (holeCurve x) (2 * Real.pi) := fun t => by
  simp [holeCurve]

/-- The circle around a hole and the one around the gap to its left. -/
theorem curveLinkingNumber_gapKnot_left (x : ℝ) :
    curveLinkingNumber (gapKnot x 0) (holeCurve (x + 1)) = 1 := by
  refine Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := 1) ?_
  rw [linkingIntegral_gapKnot_wide x 0 (contDiff_holeCurve _) (periodic_holeCurve _) fun t => ?_]
  · simp
  · rw [gapChart_axisPoint, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_zero, Real.sin_zero]
    ext i
    fin_cases i <;> simp [holeCurve]
    ring

/-- The circle around a hole and the one around the gap to its right. -/
theorem curveLinkingNumber_gapKnot_right (x : ℝ) :
    curveLinkingNumber (gapKnot x 0) (holeCurve x) = -1 := by
  refine Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := -1) ?_
  have h := linkingIntegral_gapKnot_wide x Real.pi (β := fun t => holeCurve x (-t))
    ((contDiff_holeCurve x).comp contDiff_neg)
    (fun t => by
      show holeCurve x (-(t + 2 * Real.pi)) = holeCurve x (-t)
      rw [neg_add, ← sub_eq_add_neg, (periodic_holeCurve x).sub_eq])
    fun t => by
      rw [gapChart_axisPoint, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_pi, Real.sin_pi]
      ext i
      fin_cases i <;> simp [holeCurve]
      ring
  rw [linkingIntegral_comp_neg_right _ (periodic_holeCurve x)] at h
  push_cast
  linarith

/-- The circle around a hole does not link those around other gaps. -/
theorem curveLinkingNumber_gapKnot_of_far {x y : ℝ} (h : y + 3 / 2 ≤ x + 1 ∨ x + 3 / 2 ≤ y) :
    curveLinkingNumber (gapKnot x 0) (holeCurve y) = 0 :=
  AlexanderOne.Chain.curveLinkingNumber_eq_zero_of_convex (convex_slab (x + 1 / 8) (x + 7 / 8))
    ((gapKnot x).contDiff 0) (contDiff_holeCurve y) ((gapKnot x).periodic 0) (periodic_holeCurve y)
    (gapKnot_mem_slab x) fun t => by
      have h1 := Real.neg_one_le_sin t
      have h2 := Real.sin_le_one t
      have h3 : holeCurve y t 0 = y + 1 / 2 * Real.sin t := rfl
      rw [mem_ofPred_eq, h3]
      rcases h with h | h
      · exact fun hm => by linarith [hm.1]
      · exact fun hm => by linarith [hm.2]

/-- The circles around different gaps are not linked. -/
theorem curveLinkingNumber_gapKnot {x y : ℝ} (h : x + 1 ≤ y ∨ y + 1 ≤ x) :
    curveLinkingNumber (gapKnot x 0) (gapKnot y 0) = 0 :=
  AlexanderOne.Chain.curveLinkingNumber_eq_zero_of_convex (convex_slab (x + 1 / 8) (x + 7 / 8))
    ((gapKnot x).contDiff 0) ((gapKnot y).contDiff 0) ((gapKnot x).periodic 0)
    ((gapKnot y).periodic 0) (gapKnot_mem_slab x) fun t => by
      have hy := gapKnot_mem_slab y t
      rw [mem_ofPred_eq] at hy ⊢
      rcases h with h | h
      · exact fun hm => by linarith [hm.2, hy.1]
      · exact fun hm => by linarith [hm.1, hy.2]

/-- The circle around a gap does not meet the support of the twist around another one. -/
theorem gapKnot_notMem_support {x y : ℝ} (h : x + 1 ≤ y ∨ y + 1 ≤ x) (t : ℝ) :
    gapKnot y 0 t ∉ gapChart x '' supportSet := by
  rintro ⟨p, ⟨-, hp⟩, he⟩
  have h1 := gapKnot_mem_slab y t
  rw [← he, ← axisPoint_coords p, gapChart_axisPoint] at h1
  obtain ⟨h1, h2⟩ : y + 1 / 8 ≤ x + 1 / 2 + (planeCoord p).re / 6 ∧
    x + 1 / 2 + (planeCoord p).re / 6 ≤ y + 7 / 8 := h1
  rw [Complex.normSq_apply] at hp
  have h3 : |(planeCoord p).re| ≤ 5 / 2 :=
    abs_le_of_sq_le_sq (by nlinarith [mul_self_nonneg (planeCoord p).im]) (by norm_num)
  rw [abs_le] at h3
  rcases h with h | h <;> linarith

end FurtherNotions.PlanarSurface
