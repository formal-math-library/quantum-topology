/-
Pluriharmonic functions and holomorphic maps.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

/-!
# Pluriharmonic functions

A function on a complex vector space is pluriharmonic at a point if the second derivatives along `v`
and `√-1 v` add up to zero for every `v`.  Composition with holomorphic maps preserves this, so the
restrictions to complex lines are harmonic.

## Main definitions and results

* `FurtherNotions.HitchinFormula.IsPluriharmonicAt`
* `FurtherNotions.HitchinFormula.IsPluriharmonicAt.comp`: composition with holomorphic maps.
* `FurtherNotions.HitchinFormula.harmonicAt_line`: the restrictions to complex lines.
-/

open InnerProductSpace Topology

noncomputable section

namespace FurtherNotions.HitchinFormula

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup V]
  [NormedSpace ℂ V]

/-- The second derivatives of `f` at `z` along `v` and `√-1 v` add up to zero. -/
def IsPluriharmonicAt (f : V → ℝ) (z : V) : Prop :=
  ContDiffAt ℝ 2 f z ∧ ∀ v, fderiv ℝ (fderiv ℝ f) z v v +
    fderiv ℝ (fderiv ℝ f) z (Complex.I • v) (Complex.I • v) = 0

/-- Being pluriharmonic at a point depends only on the function near the point. -/
theorem IsPluriharmonicAt.congr {f f' : V → ℝ} {z : V} (hf : IsPluriharmonicAt f z)
    (h : f' =ᶠ[𝓝 z] f) : IsPluriharmonicAt f' z :=
  ⟨hf.1.congr_of_eventuallyEq h, fun v => by rw [h.fderiv.fderiv_eq]; exact hf.2 v⟩

/-- **Composition with a holomorphic map** preserves pluriharmonic functions. -/
theorem IsPluriharmonicAt.comp {f : V → ℝ} {κ : X → V} {x : X} (hf : IsPluriharmonicAt f (κ x))
    (hκ : ContDiffAt ℂ 2 κ x) : IsPluriharmonicAt (fun y => f (κ y)) x := by
  refine ⟨hf.1.comp x (hκ.restrict_scalars ℝ), fun v => ?_⟩
  have h1 : fderiv ℝ (fun y => f (κ y)) =ᶠ[𝓝 x] fun y =>
      (fderiv ℝ f (κ y)).comp ((fderiv ℂ κ y).restrictScalars ℝ) := by
    filter_upwards [hκ.eventually (by simp), hκ.continuousAt.eventually (hf.1.eventually (by simp))]
      with y hy hy'
    exact ((hy'.differentiableAt two_ne_zero).hasFDerivAt.comp y
      ((hy.differentiableAt two_ne_zero).hasFDerivAt.restrictScalars ℝ)).fderiv
  have h2 : HasFDerivAt (fderiv ℂ κ) (fderiv ℂ (fderiv ℂ κ) x) x :=
    ((hκ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have h3 : HasFDerivAt (fun y => (fderiv ℂ κ y).restrictScalars ℝ)
      ((ContinuousLinearMap.restrictScalarsL ℂ X V ℝ ℝ).comp
        ((fderiv ℂ (fderiv ℂ κ) x).restrictScalars ℝ)) x :=
    (ContinuousLinearMap.restrictScalarsL ℂ X V ℝ ℝ).hasFDerivAt.comp x (h2.restrictScalars ℝ)
  have h4 := ((hf.1.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt.comp x
    ((hκ.differentiableAt two_ne_zero).hasFDerivAt.restrictScalars ℝ)
  have h5 := h4.clm_comp h3
  rw [(h5.congr_of_eventuallyEq h1).fderiv]
  have h6 := hf.2 (fderiv ℂ κ x v)
  have h7 : fderiv ℂ (fderiv ℂ κ) x (Complex.I • v) (Complex.I • v) =
      -fderiv ℂ (fderiv ℂ κ) x v v := by
    rw [map_smul, map_smul, smul_apply, smul_smul, Complex.I_mul_I, neg_one_smul]
  change fderiv ℝ f (κ x) (fderiv ℂ (fderiv ℂ κ) x v v) +
      fderiv ℝ (fderiv ℝ f) (κ x) (fderiv ℂ κ x v) (fderiv ℂ κ x v) +
    (fderiv ℝ f (κ x) (fderiv ℂ (fderiv ℂ κ) x (Complex.I • v) (Complex.I • v)) +
      fderiv ℝ (fderiv ℝ f) (κ x) (fderiv ℂ κ x (Complex.I • v)) (fderiv ℂ κ x (Complex.I • v))) = 0
  rw [h7, map_neg, map_smul]
  linarith

/-- **The restriction of a pluriharmonic function to a complex line** is harmonic. -/
theorem harmonicAt_line {f : V → ℝ} {z v : V} {w : ℂ}
    (hf : ∀ᶠ x in 𝓝 (z + w • v), IsPluriharmonicAt f x) :
    HarmonicAt (fun w : ℂ => f (z + w • v)) w := by
  have h1 : ∀ᶠ w in 𝓝 w, IsPluriharmonicAt (fun w : ℂ => f (z + w • v)) w := by
    have h2 : ContinuousAt (fun w : ℂ => z + w • v) w := by fun_prop
    filter_upwards [h2.eventually hf] with w' h3
    exact h3.comp (κ := fun w : ℂ => z + w • v) (by fun_prop)
  refine ⟨h1.self_of_nhds.1, h1.mono fun w' h2 => ?_⟩
  have h3 := h2.2 1
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simpa [iteratedFDeriv_two_apply] using h3

end FurtherNotions.HitchinFormula
