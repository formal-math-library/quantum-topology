/-
Trajectories that follow given curves.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.Basic

/-!
# Trajectories near curves

Trajectories are compared with curves by functions of their slices, such as integrals of the
curvature.  The means of such a function with smooth weights are conditions on the fields of the
cylinder, and so are their velocities, which are again means.

## Main definitions

* `FurtherProofs.MonopoleKnot.means a`: the means with weights of functions of time.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsObservable δ T`: conditions which have velocities.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsFollowed T s t c R V`: the trajectories from `s` to `t`
  of index one and two follow the curves `c q` with `q` in `R`.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The smooth functions of time with compact support. -/
def Weight : Type := {ρ : ℝ → ℝ // ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ}

/-- Minus the derivative of a weight. -/
def Weight.velocity (ρ : Weight) : Weight :=
  ⟨fun t => -deriv ρ.1 t, (contDiff_infty_iff_deriv.1 ρ.2.1).2.neg, ρ.2.2.deriv.neg⟩

/-- The means of the functions `a · g` of time with weights. -/
def means {G : Type*} (a : ℝ → G → ℝ) (k : Weight × G) : ℝ :=
  ∫ t, k.1.1 t * a t k.2

namespace SliceDatum

variable (D : SliceDatum) {κ Q : Type*} (δ : κ → κ) (T : (ℝ × D.Slice → PairSpace) → κ → ℝ)

/-- The functions `T · k` of the fields on the cylinder are conditions, and when a path of pairs is
moved in time, `T · (δ k)` is the velocity of `T · k`. -/
structure IsObservable : Prop where
  isCondition (k : κ) : D.spinc.theory.IsCondition fun _ : Unit => fun v => T v k
  hasDerivAt {w : ℝ → MonopoleFloer.Field D.Slice} (hw : IsSmoothFamily w) (k : κ) (τ : ℝ) :
    HasDerivAt (fun τ => T (D.pathEquiv (0, fun t => w (t + τ))) k)
      (T (D.pathEquiv (0, fun t => w (t + τ))) (δ k)) τ
  hasDerivAt_add {w : ℝ → MonopoleFloer.Field D.Slice} (hw : IsSmoothFamily w) (k : κ) :
    HasDerivAt (fun τ : ℝ => T (D.pathEquiv (0, w) + τ • D.pathEquiv (0, timeDeriv 1 w)) k)
      (T (D.pathEquiv (0, w)) (δ k)) 0

variable (s t : D.CriticalClass)

/-- After a translation in time, each trajectory from `s` to `t` of index at most two follows one of
the curves `c q` at all times, up to `V`, where `q` is in `R`. -/
def IsFollowed (c : Q → ℝ → κ → ℝ) (R : Set Q) (V : Set ((κ → ℝ) × (κ → ℝ))) : Prop :=
  ∀ {x y w}, s.IsRepresentedBy x → t.IsRepresentedBy y →
    IsFlowLine D.isLocalFrameOn D.field D.perturbation x y w → D.flow x y ≤ 2 →
      ∃ q ∈ R, ∃ σ, ∀ τ, (c q τ, T (D.pathEquiv (0, fun θ => w (θ + σ + τ)))) ∈ V

end SliceDatum

end FurtherProofs.MonopoleKnot
