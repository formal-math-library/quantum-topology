/-
Linking numbers of vertical translates of the plane unit circle with a vertical circle.
-/
import Canon.Lemmas.Knot.TwoSidedPushOff
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Knot.HalfTwistLinking

/-!
# Vertical translates of the plane unit circle

* `Knot.curveLinkingNumber_xzCircle_vertical`: a vertical translate of the plane unit circle by
  less than `1/2`, run `k` times, has linking number `-k` with the vertical circle of radius one
  around `(1, 0, 0)`.
-/

open scoped Manifold ContDiff Topology

namespace Knot

/-- A small vertical translate of the plane unit circle run `k` times links the vertical circle
`xzCircle 1` with number `-k`. -/
theorem curveLinkingNumber_xzCircle_vertical (k : ℤ) {δ : ℝ} (hδ : |δ| < 1 / 2) :
    curveLinkingNumber (xzCircle 1)
      (fun t => unknotCurve (k * t) + δ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = -k := by
  have hne : ∀ c : ℝ, |c| < 1 / 2 → ∀ s t,
      xzCircle 1 s ≠ unknotCurve t + c • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    intro c hc s t h
    have h0 : 1 + Real.cos s = Real.cos t := by
      simpa [xzCircle, unknotCurve] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 : 0 = Real.sin t := by
      simpa [xzCircle, unknotCurve] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have h2 : Real.sin s = c := by
      simpa [xzCircle, unknotCurve] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    have hs := Real.cos_sq_add_sin_sq s
    have ht := Real.cos_sq_add_sin_sq t
    rw [← h1] at ht
    rw [h2] at hs
    obtain ⟨hc0, hc1⟩ := abs_lt.1 hc
    rcases sq_eq_one_iff.1 (show Real.cos t ^ 2 = 1 by linarith) with e | e <;>
      nlinarith
  have hu : ContDiff ℝ 2 fun p : ℝ × ℝ => xzCircle 1 p.2 :=
    ((contDiff_xzCircle 1).comp contDiff_snd).of_le ENat.LEInfty.out
  have hv : ContDiff ℝ 2 fun p : ℝ × ℝ => unknotCurve p.2 +
      (Real.smoothTransition p.1 * δ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
    ((contDiff_unknotCurve.comp contDiff_snd).of_le ENat.LEInfty.out).add
      (((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).smul contDiff_const)
  have k1 := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => xzCircle 1 s)
    (g₂ := fun r t => unknotCurve t +
      (Real.smoothTransition r * δ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) hu hv
    (fun _ => periodic_xzCircle 1) (fun r t => by simp only [periodic_unknotCurve t])
    (fun r s t => hne _ (by
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg r)]
      nlinarith [Real.smoothTransition.le_one r, Real.smoothTransition.nonneg r, abs_nonneg δ])
      s t) 1 0
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, one_mul, zero_mul, zero_smul,
    add_zero] at k1
  have k3 := linkingIntegral_hopfCurve (show (1 : Fin 2) ≠ 0 by decide)
  rw [hopfCurve_one, hopfCurve_zero] at k3
  have hper : Function.Periodic
      (fun t => unknotCurve t + δ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (2 * Real.pi) :=
    fun t => by simp only [periodic_unknotCurve t]
  have k4 := GaussLinking.gaussLinking_comp_int_mul_right (T := 2 * Real.pi)
    (c₁ := fun s => coords3 (xzCircle 1 s))
    (c₂ := fun t => coords3 (unknotCurve t + δ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
    (coords3.contDiff.comp ((contDiff_xzCircle 1).of_le (by simp)))
    (coords3.contDiff.comp ((contDiff_unknotCurve.of_le (by simp)).add contDiff_const))
    (fun t => congrArg coords3 (hper t))
    (fun s t h => hne δ hδ s t (coords3_injective h)) k
  refine Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := -k) ?_
  have k5 : linkingIntegral (xzCircle 1)
      (fun t => unknotCurve (k * t) + δ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
      k * linkingIntegral (xzCircle 1)
        (fun t => unknotCurve t + δ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
    simpa [linkingIntegral] using k4
  rw [k5, k1, k3]
  push_cast
  ring

end Knot
