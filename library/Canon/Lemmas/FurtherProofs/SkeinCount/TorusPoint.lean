/-
The coordinates of the thickened annulus as a solid torus.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.KnotLagrangian
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The thickened annulus as a solid torus

## Main definitions and results

* `SkeinCount.torusCoord`: the coordinates of a point, with the angle in a given period.
* `SkeinCount.torusPoint_eq_iff`: the coordinates of a point are unique up to the period.
* `SkeinCount.contDiffAt_torusCoord`: they are smooth.
-/

open Real Homfly
open scoped ContDiff Topology

noncomputable section

namespace SkeinCount

/-- The coordinates `(t, v)` of the point `p` of the thickened annulus, with the angle `t` closest
to `a`. -/
def torusCoord (a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℂ :=
  (a + (shadow p * Complex.exp (-a * Complex.I)).arg, ⟨p 2, -log ((‖shadow p‖ - 1)⁻¹ - 1)⟩)

/-- The point of the annulus below a point of the solid torus. -/
theorem shadow_torusPoint (x : ℝ × ℂ) :
    shadow (torusPoint x : EuclideanSpace ℝ (Fin 3)) =
      (1 + sigmoid x.2.im : ℝ) * Complex.exp (x.1 * Complex.I) := by
  apply Complex.ext <;> simp [shadow, torusPoint, Braid.ClosedBraid.cyl,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The height of a point of the solid torus. -/
theorem torusPoint_apply_two (x : ℝ × ℂ) :
    (torusPoint x : EuclideanSpace ℝ (Fin 3)) 2 = x.2.re := by
  simp [torusPoint, Braid.ClosedBraid.cyl]

/-- The distance of a point of the solid torus from the axis. -/
theorem norm_shadow_torusPoint (x : ℝ × ℂ) :
    ‖shadow (torusPoint x : EuclideanSpace ℝ (Fin 3))‖ = 1 + sigmoid x.2.im := by
  rw [shadow_torusPoint, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    norm_of_nonneg (by linarith [sigmoid_pos x.2.im])]

/-- Turned back by its angle, the point of the annulus is a positive number. -/
theorem shadow_torusPoint_mul_exp (x : ℝ × ℂ) :
    shadow (torusPoint x : EuclideanSpace ℝ (Fin 3)) * Complex.exp (-x.1 * Complex.I) =
      (1 + sigmoid x.2.im : ℝ) := by
  rw [shadow_torusPoint, mul_assoc, ← Complex.exp_add]
  simp

/-- The coordinates of a point of the solid torus. -/
theorem torusCoord_torusPoint (x : ℝ × ℂ) : torusCoord x.1 (torusPoint x) = x := by
  refine Prod.ext ?_ (Complex.ext (torusPoint_apply_two x) ?_)
  · show x.1 + _ = x.1
    rw [shadow_torusPoint_mul_exp, Complex.arg_ofReal_of_nonneg (by linarith [sigmoid_pos x.2.im]),
      add_zero]
  · show -log _ = x.2.im
    rw [norm_shadow_torusPoint, add_sub_cancel_left, sigmoid_def, inv_inv, add_sub_cancel_left,
      log_exp, neg_neg]

/-- A point of the thickened annulus has its coordinates. -/
theorem torusPoint_torusCoord (a : ℝ) (m : thickening Annulus.region) :
    torusPoint (torusCoord a m) = m := by
  obtain ⟨h1, h2⟩ := Annulus.mem_thickening_region.1 m.2
  set s := shadow (m : EuclideanSpace ℝ (Fin 3)) with hs
  have hσ : sigmoid (torusCoord a m).2.im = ‖s‖ - 1 := by
    have h3 : 0 < (‖s‖ - 1)⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ (by linarith)).2 (by linarith))
    show sigmoid (-log ((‖s‖ - 1)⁻¹ - 1)) = _
    rw [sigmoid_def, neg_neg, exp_log h3, add_sub_cancel, inv_inv]
  have hsh : shadow (torusPoint (torusCoord a m) : EuclideanSpace ℝ (Fin 3)) = s := by
    rw [shadow_torusPoint, hσ, add_sub_cancel]
    have h4 : ((torusCoord a m).1 : ℂ) * Complex.I =
        a * Complex.I + (s * Complex.exp (-a * Complex.I)).arg * Complex.I := by
      simp [torusCoord, hs, add_mul]
    have h5 := Complex.norm_mul_exp_arg_mul_I (s * Complex.exp (-a * Complex.I))
    have h6 : ‖s * Complex.exp (-a * Complex.I)‖ = ‖s‖ := by
      rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [h4, Complex.exp_add, mul_left_comm, ← h6, h5, mul_left_comm, ← Complex.exp_add]
    simp
  refine Subtype.ext (PiLp.ext fun k => ?_)
  fin_cases k
  · exact congrArg Complex.re hsh
  · exact congrArg Complex.im hsh
  · exact torusPoint_apply_two _

/-- Every point of the thickened annulus has coordinates. -/
theorem torusPoint_surjective : Function.Surjective torusPoint := fun m =>
  ⟨torusCoord 0 m, torusPoint_torusCoord 0 m⟩

/-- Two points of `ℝ × ℂ` give the same point exactly when their angles differ by a multiple of
`2π`. -/
theorem torusPoint_eq_iff {x x' : ℝ × ℂ} :
    torusPoint x = torusPoint x' ↔ ∃ k : ℤ, x' = x + (k * (2 * π), 0) := by
  constructor
  · intro h
    have h1 := torusCoord_torusPoint x'
    rw [← h] at h1
    have h2 := torusCoord_torusPoint x
    have h3 : x.2 = x'.2 := (congrArg Prod.snd h2).symm.trans
      (show (torusCoord x.1 (torusPoint x)).2 = x'.2 from (congrArg Prod.snd h1 :))
    have h4 := shadow_torusPoint x
    rw [h, shadow_torusPoint, h3] at h4
    have h5 : ((1 + sigmoid x'.2.im : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (by linarith [sigmoid_pos x'.2.im])
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ h5 h4)
    refine ⟨k, Prod.ext ?_ (by simp [h3])⟩
    have h6 := congrArg Complex.im hk
    simpa using h6
  · rintro ⟨k, rfl⟩
    refine Subtype.ext (PiLp.ext fun j => ?_)
    fin_cases j <;> simp [torusPoint, Braid.ClosedBraid.cyl]

/-- The coordinates are smooth. -/
theorem contDiffAt_torusCoord (x : ℝ × ℂ) : ContDiffAt ℝ ∞ (torusCoord x.1) (torusPoint x) := by
  have hσ := sigmoid_pos x.2.im
  have hσ1 := sigmoid_lt_one x.2.im
  have hn := norm_shadow_torusPoint x
  have h0 : shadow (torusPoint x : EuclideanSpace ℝ (Fin 3)) ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [hn]; linarith)
  have ha : ContDiffAt ℝ ∞ Complex.arg
      (shadow (torusPoint x : EuclideanSpace ℝ (Fin 3)) * Complex.exp (-x.1 * Complex.I)) := by
    rw [shadow_torusPoint_mul_exp]
    refine ContDiffAt.congr_of_eventuallyEq (f := fun z => (Complex.log z).im)
      (Complex.imCLM.contDiff.contDiffAt.comp _
        ((Complex.contDiffAt_log (n := ∞) ?_).restrict_scalars ℝ))
      (.of_forall fun z => (Complex.log_im z).symm)
    exact Complex.ofReal_mem_slitPlane.2 (by linarith)
  have hs : ContDiffAt ℝ ∞ shadow (torusPoint x : EuclideanSpace ℝ (Fin 3)) :=
    (Complex.equivRealProdCLM.symm.contDiff.comp
      (show ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => (p 0, p 1) by fun_prop)).contDiffAt
  have hr : ContDiffAt ℝ ∞ (fun p => ‖shadow p‖ - 1) (torusPoint x) :=
    (hs.norm ℝ h0).sub contDiffAt_const
  have h1 : ContDiffAt ℝ ∞ (fun p => x.1 + (shadow p * Complex.exp (-x.1 * Complex.I)).arg)
      (torusPoint x) := contDiffAt_const.add (ContDiffAt.comp (g := Complex.arg)
    (f := fun p => shadow p * Complex.exp (-x.1 * Complex.I)) _ ha (hs.mul contDiffAt_const))
  have h2 : ContDiffAt ℝ ∞ (fun p => -log ((‖shadow p‖ - 1)⁻¹ - 1)) (torusPoint x) := by
    refine (((hr.inv ?_).sub contDiffAt_const).log ?_).neg
    · rw [hn]; linarith
    · show (‖shadow (torusPoint x : EuclideanSpace ℝ (Fin 3))‖ - 1)⁻¹ - 1 ≠ 0
      rw [hn, add_sub_cancel_left]
      exact (sub_pos.2 ((one_lt_inv₀ hσ).2 hσ1)).ne'
  exact h1.prodMk (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp _
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.prodMk h2))

/-- The point of three-space depends smoothly on the coordinates. -/
theorem contDiff_coe_torusPoint :
    ContDiff ℝ ∞ fun x => (torusPoint x : EuclideanSpace ℝ (Fin 3)) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.contDiff.comp
    (contDiff_pi.2 fun k => ?_)
  have h : ContDiff ℝ ∞ fun x : ℝ × ℂ => 1 + sigmoid x.2.im := contDiff_const.add
    ((contDiff_sigmoid.of_le le_top).comp (Complex.imCLM.contDiff.comp contDiff_snd))
  fin_cases k
  exacts [h.mul (contDiff_cos.comp contDiff_fst), h.mul (contDiff_sin.comp contDiff_fst),
    Complex.reCLM.contDiff.comp contDiff_snd]

/-- The real part of the second coordinate is the height. -/
theorem coe_torusPoint_add (x : ℝ × ℂ) (s : ℝ) :
    (torusPoint (x + s • (0, 1)) : EuclideanSpace ℝ (Fin 3)) =
      (torusPoint x : EuclideanSpace ℝ (Fin 3)) + s • EuclideanSpace.single 2 (1 : ℝ) :=
  PiLp.ext fun k => by fin_cases k <;> simp [torusPoint, Braid.ClosedBraid.cyl]

end SkeinCount
