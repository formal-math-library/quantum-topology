/-
Targets with a long neck, and the rates of convergence at the ends of discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Setting
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Piece
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Stretched targets

Discs of two levels are glued in targets that depend on the length `R` of the neck: where the covectors
are not too small they are the target of the upper disc, and after multiplication of the covectors by
`exp R`, where these are not too large, that of the lower ones.

## Main definitions

* `KnotContact.Gluing.IsAbove T T₁ b`, `KnotContact.Gluing.IsBelow T T₀ b`: the ends of the targets `T R`.
* `KnotContact.Gluing.HasRate 𝒯 L R V δ`: curves tend to cylinders with the exponent `δ`.
-/

open Set Filter Topology Metric Bornology Asymptotics

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target punctured Cylinders IsBoundedCurve relDist)

/-- The targets `T R` agree with `T₁` where the covectors have at least the length `b * exp (-R)`. -/
def IsAbove (T : ℝ → Target) (T₁ : Target) (b : ℝ) : Prop :=
  ∀ R, ∀ x ∈ punctured, b * Real.exp (-R) ≤ ‖x.2‖ →
    (T R).acs x = T₁.acs x ∧ (T R).weight x = T₁.weight x

/-- The targets `T R`, seen after multiplication of the covectors by `exp R`, agree with `T₀` where `b`
times the length of the covectors is at most `exp R`. -/
def IsBelow (T : ℝ → Target) (T₀ : Target) (b : ℝ) : Prop :=
  ∀ R, ∀ x ∈ punctured, b * ‖x.2‖ ≤ Real.exp R →
    ((T R).scale (Real.exp (-R))).acs x = T₀.acs x ∧
      ((T R).scale (Real.exp (-R))).weight x = T₀.weight x

/-- Curves for targets in `𝒯` that tend to translates of the cylinders, at a puncture or at infinity, do
so with the exponent `δ`, and their derivatives too. -/
def HasRate (𝒯 : Set Target) (L : Set Phase) (R : ℝ) {ι : Type*} (V : Cylinders ι) (δ : ℝ) : Prop :=
  ∀ T ∈ 𝒯, ∀ (i : ι) (u : ℂ → Phase) (r s : ℝ), 0 < r → 0 < s →
    (∀ a : ℝ, IsBoundedCurve T L R upperHalf (ball (a : ℂ) r \ {(a : ℂ)}) u →
      Tendsto (fun z => relDist (u z) (scaleFibre s (V.map i (z - a)))) (𝓝[upperHalf \ {(a : ℂ)}] a)
        (𝓝 0) →
      (fun z => jetDist ‖z - a‖ (fun y => scaleFibre s (V.map i (y - a))) u z)
        =O[𝓝[upperHalf \ {(a : ℂ)}] (a : ℂ)] fun z => ‖z - a‖ ^ δ) ∧
    (IsBoundedCurve T L R upperHalf (closedBall 0 r)ᶜ u →
      Tendsto (fun z => relDist (u z) (scaleFibre s (V.map i z))) (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0) →
      (fun z => jetDist ‖z‖ (fun y => scaleFibre s (V.map i y)) u z)
        =O[cobounded ℂ ⊓ 𝓟 upperHalf] fun z => ‖z‖ ^ (-δ))

end KnotContact.Gluing

end
