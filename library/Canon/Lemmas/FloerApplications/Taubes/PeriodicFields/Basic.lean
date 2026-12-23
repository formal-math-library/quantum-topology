/-
Definitions and first lemmas: Fourier modes on the cylinder.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries

/-!
# Fourier modes on the cylinder: definitions and first lemmas

## Main definitions

* `FarFloer.Taubes.mode f n`: the `n`-th mode.
-/

open scoped ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

namespace FarFloer.Taubes

/-- The character `exp (2π i n t)`. -/
def character (n : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * n * t : ℝ) * Complex.I)

/-- A smooth function on the cylinder. -/
structure IsPeriodicField (f : ℝ → ℝ → ℂ) : Prop where
  /-- It is smooth. -/
  smooth : ContDiff ℝ ∞ fun q : ℝ × ℝ => f q.1 q.2
  /-- It has period one in the second variable. -/
  periodic : ∀ s, Function.Periodic (f s) 1

/-- The derivative in the first variable. -/
def timeDerivative (f : ℝ → ℝ → ℂ) (s t : ℝ) : ℂ :=
  deriv (fun s' => f s' t) s

/-- The derivative in the second variable. -/
def circleDerivative (f : ℝ → ℝ → ℂ) (s t : ℝ) : ℂ :=
  deriv (f s) t

namespace IsPeriodicField

variable {f : ℝ → ℝ → ℂ} (hf : IsPeriodicField f)

include hf

theorem hasDerivAt_fst (s t : ℝ) :
    HasDerivAt (fun s' => f s' t) (fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) (s, t) (1, 0)) s :=
  (hf.smooth.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt (f := fun s' => (s', t)) s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))

theorem hasDerivAt_snd (s t : ℝ) :
    HasDerivAt (f s) (fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) (s, t) (0, 1)) t :=
  (hf.smooth.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt (f := fun t' => (s, t')) t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))

theorem timeDerivative : IsPeriodicField (timeDerivative f) := by
  refine ⟨?_, fun s t => ?_⟩
  · have e : (fun q : ℝ × ℝ => Taubes.timeDerivative f q.1 q.2) =
        fun q => fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) q (1, 0) :=
      funext fun q => (hf.hasDerivAt_fst q.1 q.2).deriv
    rw [e]
    exact (hf.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  · show deriv (fun s' => f s' (t + 1)) s = deriv (fun s' => f s' t) s
    exact congrArg (deriv · s) (funext fun s' => hf.periodic s' t)

theorem circleDerivative : IsPeriodicField (circleDerivative f) := by
  refine ⟨?_, fun s t => ?_⟩
  · have e : (fun q : ℝ × ℝ => Taubes.circleDerivative f q.1 q.2) =
        fun q => fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) q (0, 1) :=
      funext fun q => (hf.hasDerivAt_snd q.1 q.2).deriv
    rw [e]
    exact (hf.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  · show deriv (f s) (t + 1) = deriv (f s) t
    rw [← deriv_comp_add_const]
    exact congrArg (deriv · t) (funext fun t' => hf.periodic s t')

theorem continuous : Continuous fun q : ℝ × ℝ => f q.1 q.2 :=
  hf.smooth.continuous

theorem continuous_right (s : ℝ) : Continuous (f s) :=
  hf.continuous.comp (Continuous.prodMk_right s)

/-- A smooth function on the cylinder is bounded over a compact interval. -/
theorem exists_bound (R : ℝ) : ∃ C : ℝ, ∀ s t, |s| ≤ R → ‖f s t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (-R) R ×ˢ Icc (0 : ℝ) 1) hf.continuous.continuousOn
  refine ⟨C, fun s t hs => ?_⟩
  have h : f s t = f s (Int.fract t) := by
    rw [Int.fract, ← mul_one ((⌊t⌋ : ℤ) : ℝ)]
    exact ((hf.periodic s).sub_int_mul_eq ⌊t⌋).symm
  rw [h]
  exact hC (s, Int.fract t) ⟨abs_le.1 hs, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

end IsPeriodicField

/-- The `n`-th mode `∫ exp (-2π i n t) f s t dt` over a period. -/
def mode (f : ℝ → ℝ → ℂ) (n : ℤ) (s : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, character (-n) t * f s t

end FarFloer.Taubes

end
