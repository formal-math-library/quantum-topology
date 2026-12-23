/-
Functions, densities and tori that are differentiable finitely often belong to no cylinder datum.
-/
import Mathlib.Analysis.Calculus.Deriv.Abs
import Canon.Lemmas.GaugeAnalysis.CylinderDatumExamples

/-!
# Cylinder data are smooth of all orders

The function `r ^ m * |r|` is `m` times continuously differentiable and not smooth.  With it, for
each `m`, there are a conjugation invariant function of the holonomies, a density and an immersed
solid torus that are `m` times continuously differentiable and belong to no cylinder datum.

## Main results

* `GaugeAnalysis.CylinderExamples.h_ne_pow_mul_abs`, `GaugeAnalysis.CylinderExamples.μ_ne_bentDensity`,
  `GaugeAnalysis.CylinderExamples.q_ne_bentTorus`.
-/

noncomputable section

namespace GaugeAnalysis.CylinderExamples

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open InstantonWeb InstantonWeb.FlatModel

/-- The function `r ^ m * |r|` is not smooth. -/
theorem not_contDiff_pow_mul_abs : ∀ m : ℕ, ¬ ContDiff ℝ ∞ fun r : ℝ => r ^ m * |r|
  | 0, h => not_differentiableAt_abs_zero <| by
    simpa using h.differentiable (by simp) 0
  | m + 1, h => not_contDiff_pow_mul_abs m <| by
    have h' : ContDiff ℝ ∞ (deriv fun r : ℝ => r ^ (m + 1) * |r|) :=
      (contDiff_infty_iff_deriv.1 h).2
    have e : (deriv fun r : ℝ => r ^ (m + 1) * |r|) = fun r => (m + 2 : ℝ) * (r ^ m * |r|) := by
      refine h'.continuous.ext_on (dense_compl_singleton (0 : ℝ)) (by fun_prop) fun r hr => ?_
      have hd := (hasDerivAt_pow (m + 1) r).mul (hasDerivAt_abs hr)
      have := self_mul_sign r
      simp only [add_tsub_cancel_right, Nat.cast_add, Nat.cast_one] at hd
      refine hd.deriv.trans ?_
      linear_combination r ^ m * this
    have hm : (m + 2 : ℝ) ≠ 0 := by positivity
    have := (contDiff_const (c := (m + 2 : ℝ)⁻¹)).mul (e ▸ h')
    simpa only [inv_mul_cancel_left₀ hm] using this

/-- It is not smooth at `0`. -/
theorem not_contDiffAt_pow_mul_abs (m : ℕ) : ¬ ContDiffAt ℝ ∞ (fun r : ℝ => r ^ m * |r|) 0 :=
  fun h => not_contDiff_pow_mul_abs m <| contDiff_iff_contDiffAt.2 fun r => by
    rcases eq_or_ne r 0 with rfl | hr
    · exact h
    · exact (contDiff_id.pow m).contDiffAt.mul (contDiffAt_abs hr)

/-- **The function is smooth**: a function of the real part of a holonomy that is differentiable
finitely often is the function of no datum. -/
theorem h_ne_pow_mul_abs {U w : Set (Coord 3)} (D : CylinderDatum (smoothAtlas 3) U w)
    (k : Fin D.l) (m : ℕ) : D.h ≠ fun p => (p.1 k).re ^ m * |(p.1 k).re| := fun h =>
  not_contDiff_pow_mul_abs m <| by
    have hr : ContDiff ℝ ∞ fun r : ℝ => r • (1 : ℍ[ℝ]) := contDiff_id.smul contDiff_const
    have hc : ContDiff ℝ ∞ fun r : ℝ =>
        ((fun _ => r • 1, 0) : (Fin D.l → ℍ[ℝ]) × (Fin D.l → End3)) :=
      (contDiff_pi.2 fun _ => hr).prodMk contDiff_const
    simpa [h, Function.comp_def] using D.contDiff_h.comp hc

/-- The diameter of the disc along the first axis. -/
theorem contDiff_single : ContDiff ℝ ∞ fun r : ℝ => (EuclideanSpace.single 0 r : Disc) :=
  contDiff_euclidean.2 fun k => by
    fin_cases k
    · exact contDiff_id
    · exact contDiff_const

/-- A multiple of the bump, bent along a diameter. -/
def bentDensity (m : ℕ) (c : ℝ) (y : Disc) : ℝ := c * (densityBump y * (1 + y 0 ^ m * |y 0|))

/-- **The density is smooth**: no datum has a density that is bent along a diameter. -/
theorem μ_ne_bentDensity {U w : Set (Coord 3)} (D : CylinderDatum (smoothAtlas 3) U w) (m : ℕ)
    {c : ℝ} (hc : c ≠ 0) : D.μ ≠ bentDensity m c := fun h =>
  not_contDiffAt_pow_mul_abs m <| by
    have h0 : (EuclideanSpace.single 0 0 : Disc) = 0 := by simp
    have ht := h0 ▸ contDiff_single.continuous.tendsto 0
    refine (((contDiff_const (c := c⁻¹)).mul (D.contDiff_μ.comp contDiff_single)).sub
      (contDiff_const (c := (1 : ℝ)))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [ht.eventually densityBump.eventuallyEq_one] with r hr
    simp [h, bentDensity, hr, hc]

/-- The linking torus, bent along a diameter of the disc. -/
def bentTorus (m : ℕ) (t : ℝ) (y : Disc) : Coord 3 := linkingTorus t y + pt (y 0 ^ m * |y 0|) 0 0

/-- **The tori are smooth**: no datum has a torus that is bent along a diameter of the disc. -/
theorem q_ne_bentTorus {U w : Set (Coord 3)} (D : CylinderDatum (smoothAtlas 3) U w) (k : Fin D.l)
    (m : ℕ) : D.q k ≠ bentTorus m := fun h =>
  not_contDiff_pow_mul_abs m <| by
    have hq : ContDiff ℝ ∞ fun r : ℝ => D.q k 0 (EuclideanSpace.single 0 r) :=
      (contMDiff_iff_contDiff.1 (D.contMDiff_q k)).comp
        ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_single)
    simpa [h, bentTorus, linkingTorus] using contDiff_euclidean.1 hq 0

end GaugeAnalysis.CylinderExamples

end
