/-
Two sheets of holes which cross in a collar of a surface.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Two sheets in a collar

Let two maps of a three-manifold to the circle be given in a collar of a surface, so that the first
turns quickly and the second slowly.  The holes along their fibres over `1` cross if they are at the
same time.  The holes are taken apart by moving them in time, or they are joined at the crossing.

## Main definitions

* `FurtherProofs.PropertyP.IsSheetPair ρ g J B E`: the maps `E` and `B` in the collar `J`.
* `FurtherProofs.PropertyP.joinHole`: functions of two holes which are joined at the crossing.
* `FurtherProofs.PropertyP.passHole`: functions of two holes which cross at different times.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- A function which vanishes at the time zero along the fibre over `1`. -/
def fibreHole (s z : ℂ) : ℂ := (1 - s) - (1 + s) * z

/-- The square of the tangent of half the angle of a number of norm one. -/
def tanSq (z : ℂ) : ℝ := (1 - z.re) / (1 + z.re)

/-- A function which is `1` near the crossing of two sheets and `0` elsewhere. -/
def pairBump (s : ℝ) (z w : ℂ) : ℝ :=
  if 0 < z.re ∧ 0 < w.re then Real.smoothTransition (2 - 100 * s ^ 2 - 50 * (tanSq z + tanSq w))
  else 0

/-- Two sheets which are cut along their crossing and joined: next to the crossing only for `θ = 0`,
and everywhere for `θ = 1`. -/
def joinHole (θ s : ℝ) (z w : ℂ) : ℂ := fibreHole s z * fibreHole s w +
  ((1 - θ) * (pairBump s z w / 200) + θ * (1 - s ^ 2) : ℝ) * ((1 + z) * (1 + w))

/-- Two sheets which cross at different times: they are apart next to the crossing for `θ = 0`, and
everywhere for `θ = 1`.  The sign `η` says which sheet is the first. -/
def passHole (η θ s : ℝ) (z w : ℂ) : ℂ :=
  fibreHole (s + η * ((1 - θ) * pairBump s z w + θ) / 10 : ℝ) z *
    fibreHole (s - η * ((1 - θ) * pairBump s z w) / 10 : ℝ) w

/-- An angle which turns quickly from `-π` at `-1` to `π` at `1`. -/
def quickAngle (t : ℝ) : ℝ :=
  Real.pi * (∫ u in 0..t, Real.smoothTransition (2 - 2 * u ^ 2)) /
    ∫ u in 0..1, Real.smoothTransition (2 - 2 * u ^ 2)

/-- **Two sheets in a collar of a surface**: the map `E` turns once in the middle of the collar, and
the map `B` turns slowly, relative to the map `g` of the surface. -/
structure IsSheetPair {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] (ρ : ℝ) (g : S → ℂ)
    (J : S × ℝ → N) (B E : N → ℂ) : Prop where
  one_lt : 1 < ρ
  contMDiff : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ J
  injOn : InjOn J (univ ×ˢ Ioo (-ρ) ρ)
  isLocalDiffeomorphAt (s : S) {t : ℝ} : t ∈ Ioo (-ρ) ρ →
    IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ J (s, t)
  left : IsCircleMap E
  right : IsCircleMap B
  left_apply (s : S) {t : ℝ} : t ∈ Ioo (-ρ) ρ →
    E (J (s, t)) = Complex.exp (quickAngle t * Complex.I)
  right_apply (s : S) {t : ℝ} : t ∈ Ioo (-ρ) ρ → B (J (s, t)) = -(g s * Complex.exp (t * Complex.I))
  left_eq (y : N) : E y = -1 ∨ ∃ s, ∃ t ∈ Ioo (-1 : ℝ) 1, J (s, t) = y

end FurtherProofs.PropertyP
