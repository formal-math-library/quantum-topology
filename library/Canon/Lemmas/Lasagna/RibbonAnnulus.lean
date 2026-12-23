/-
Annuli in the shell on which the radius has no minimum.
-/
import Canon.Lasagna.Filling
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Basic

/-!
# Ribbon annuli in the shell

A diagram with one centred ball is a ribbon annulus when its surface is an embedded annulus from
the inner sphere to the outer one, the cone over its links near both, on which the squared radius
is Morse without minima: read from the outer sphere inwards, it has births and saddles only.  So
the annulus read outwards is the reverse of a ribbon concordance from the outer link to the inner
one.

## Main definitions

* `Lasagna.Diagram.IsRibbonAnnulus`: the property.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Lasagna

/-- The surface of the diagram is an annulus in the shell between its centred ball and the unit
sphere, conical at both ends, on which the squared radius is Morse without minima.  The annulus
is parametrised by the parameters with norm between `a` and `b`, the outer sphere at `a`. -/
def Diagram.IsRibbonAnnulus {K M : SphereLink} (E : Diagram (fun _ : Unit => K) M) : Prop :=
  ∃ r ∈ Set.Ioo (0 : ℝ) 1,
    (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (E.ball ()).toFun p = r • p) ∧
    (∃ δ > 0, ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ t ∈ Set.Icc r (r + δ),
        t • (p : EuclideanSpace ℝ (Fin 4)) ∈ E.surface.carrier ↔ p ∈ K.carrier) ∧
      ∀ t ∈ Set.Icc (1 - δ) 1,
        t • (p : EuclideanSpace ℝ (Fin 4)) ∈ E.surface.carrier ↔ p ∈ M.carrier) ∧
    ∃ (a b : ℝ) (Γ : ℂ → EuclideanSpace ℝ (Fin 4)), 0 < a ∧ a < b ∧
      E.surface.carrier = Γ '' {w | ‖w‖ ∈ Set.Icc a b} ∧
      Set.InjOn Γ {w | ‖w‖ ∈ Set.Icc a b} ∧
      (∀ w, ‖w‖ = a → ‖Γ w‖ = 1) ∧ (∀ w, ‖w‖ = b → ‖Γ w‖ = r) ∧
      ∀ w, ‖w‖ ∈ Set.Icc a b →
        ContDiffAt ℝ ∞ Γ w ∧ Function.Injective (fderiv ℝ Γ w) ∧
          (fderiv ℝ (fun z => ‖Γ z‖ ^ 2) w = 0 →
            Function.Injective (fderiv ℝ (fderiv ℝ fun z => ‖Γ z‖ ^ 2) w) ∧
              ∃ v, fderiv ℝ (fderiv ℝ fun z => ‖Γ z‖ ^ 2) w v v < 0)

end Lasagna

end
