/-
Slit functions on a three-manifold and the angle off the slit.
-/
import Canon.Bridge.Proofs.Export.Manifold.MorseSplitting
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Basic
import Canon.Lemmas.CassonGordon.Section.Lift
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Slit functions

A smooth complex function on a three-manifold is a slit function when zero is a regular value of
it and of its imaginary part, and when off the slit, where it is not a real number `≤ 0`, its angle
has nondegenerate critical points, the low ones exactly where the imaginary part is negative.  The
points of negative imaginary part are the lower side of a Heegaard surface which contains the slit.

## Main definitions

* `FurtherProofs.ContactClass.IsSlitFunction W`.

## Main results

* `FurtherProofs.ContactClass.rateAlong_arg`: the rate of the angle.
* `FurtherProofs.ContactClass.IsSlitFunction.eventually_mfderiv_arg_ne_zero`: near the slit the
  angle has no critical points.
-/

noncomputable section

open Set Filter Function Complex
open scoped Manifold ContDiff Topology

namespace FurtherProofs.ContactClass

open Canon Canon.Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] {W : M → ℂ} {x : M} {X : M → E3}

/-- The rate of a complex function along a field. -/
def turnAlong (X : M → E3) (W : M → ℂ) (x : M) : ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) W x (X x)

/-- The rate of a real function of `W` is its derivative at the rate of `W`. -/
theorem rateAlong_comp {u : ℂ → ℝ} (hu : DifferentiableAt ℝ u (W x))
    (hW : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) W x) :
    rateAlong X (fun y => u (W y)) x = fderiv ℝ u (W x) (turnAlong X W x) := by
  refine (mfderiv_comp_apply (g := u) x hu.mdifferentiableAt hW (X x)).trans ?_
  rw [mfderiv_eq_fderiv]
  rfl

/-- The derivative of the angle off the slit. -/
theorem fderiv_arg {w : ℂ} (hw : w ∈ slitPlane) (v : ℂ) : fderiv ℝ arg w v = (v / w).im := by
  have h1 : HasFDerivAt log _ w := (hasStrictDerivAt_log hw).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h2 := (imCLM.hasFDerivAt (x := log w)).comp w h1
  have h3 : (imCLM ∘ log) = arg := funext fun z => log_im z
  rw [h3] at h2
  rw [h2.fderiv]
  simp [div_eq_mul_inv]

/-- The rate of the angle. -/
theorem rateAlong_arg (hW : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) W x) (hx : W x ∈ slitPlane) :
    rateAlong X (fun y => (W y).arg) x = (turnAlong X W x / W x).im := by
  rw [rateAlong_comp ((Manifold.contDiffAt_arg (n := ∞) hx).differentiableAt (by simp)) hW, fderiv_arg hx]

/-- A complex function is a slit function if zero is a regular value of it and of its imaginary
part and off the slit, where it is no real number `≤ 0`, the critical points of its angle are
nondegenerate, and low exactly where the imaginary part is negative. -/
structure IsSlitFunction [IsManifold (𝓡 3) ∞ M] (W : M → ℂ) : Prop where
  /-- It is smooth. -/
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ W
  /-- Zero is a regular value. -/
  surjective : ∀ x, W x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) W x)
  /-- Zero is a regular value of the imaginary part. -/
  regular : ∀ x, (W x).im = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (W y).im) x ≠ 0
  /-- Off the slit the critical points of the angle are nondegenerate. -/
  nondegenerate : ∀ x, W x ∈ slitPlane → IsCriticalPoint (𝓡 3) (fun y => (W y).arg) x →
    IsNondegenerateCriticalPoint (𝓡 3) (fun y => (W y).arg) x
  /-- They are low exactly where the imaginary part is negative. -/
  neg_iff : ∀ x, W x ∈ slitPlane → IsCriticalPoint (𝓡 3) (fun y => (W y).arg) x →
    ((W x).im < 0 ↔ IsLowCritical (fun y => (W y).arg) x)

namespace IsSlitFunction

variable [IsManifold (𝓡 3) ∞ M] (h : IsSlitFunction W)
include h

/-- Where the imaginary part vanishes it grows at some rate. -/
theorem exists_turn (hx : (W x).im = 0) :
    ∃ v : E3, (turnAlong (fun _ => v) W x).im ≠ 0 := by
  by_contra! h0
  refine h.regular x hx (ContinuousLinearMap.ext fun (v : E3) => ?_)
  refine (rateAlong_comp (X := fun _ => v) (u := im) imCLM.differentiableAt
    ((h.contMDiff x).mdifferentiableAt (by simp))).trans ?_
  rw [show (im : ℂ → ℝ) = imCLM from rfl, imCLM.fderiv]
  exact h0 v

/-- Near the slit the angle has no critical points. -/
theorem eventually_mfderiv_arg_ne_zero : ∀ᶠ x in 𝓝ˢ {x | W x ∉ slitPlane}, W x ∈ slitPlane →
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (W y).arg) x ≠ 0 := by
  have key : ∀ {X : M → E3} {y : M}, W y ∈ slitPlane → (turnAlong X W y / W y).im ≠ 0 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (W y).arg) y ≠ 0 := fun {X y} hy hne h0 => hne <| by
    rw [← rateAlong_arg ((h.contMDiff y).mdifferentiableAt (by simp)) hy, rateAlong, h0]
    rfl
  refine eventually_nhdsSet_iff_forall.2 fun x hx => ?_
  by_cases h0 : W x = 0
  · filter_upwards [(Manifold.isOpen_setOf_surjective_mfderiv_complex h.contMDiff).mem_nhds
      (h.surjective x h0)] with y hy hyW
    obtain ⟨v, hv⟩ := hy (I * W y)
    refine key (X := fun _ => v) hyW ?_
    rw [show turnAlong (fun _ => v) W y = I * W y from hv,
      mul_div_cancel_right₀ _ (slitPlane_ne_zero hyW)]
    simp
  · have hre : (W x).re ≤ 0 ∧ (W x).im = 0 := by
      simpa [mem_slitPlane_iff] using hx
    obtain ⟨v, hv⟩ := h.exists_turn hre.2
    obtain ⟨U, hU, V, hV, hVx⟩ := Manifold.exists_local_field_eq (I := 𝓡 3) x v
    have h1 := ((Manifold.contMDiffOn_mfderiv_complex_apply_field h.contMDiff hV).contMDiffAt
      hU).continuousAt
    have h2 : ContinuousAt (fun y => (turnAlong (fun z => V z) W y / W y).im) x :=
      continuous_im.continuousAt.comp (h1.div h.contMDiff.continuous.continuousAt h0)
    refine (h2.eventually_ne (y := 0) ?_).mono fun y hy hyW => key hyW hy
    have e : W x = ((W x).re : ℂ) := Complex.ext rfl (by simp [hre.2])
    have hne : (W x).re ≠ 0 := fun h' => h0 (by rw [e, h', ofReal_zero])
    rw [show turnAlong (fun z => V z) W x = turnAlong (fun _ => v) W x from
      congrArg (fun u : E3 => (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) W x u : ℂ)) hVx, e, div_ofReal_im]
    exact div_ne_zero hv hne

end IsSlitFunction

end FurtherProofs.ContactClass

end
