/-
Functions of pairs that are gauge invariant up to a common phase.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Gauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Phases

/-!
# Phase atlases

On the sets of a finite cover of a closed three-manifold a gauge transformation `g` is `exp (i A b)`
for the one-form `b = g⁻¹ dg / i`, up to one constant, with smoothing operators `A`.  So for a pair
`(a, Φ)` the form `a - d (A a)` and the quotients of the functions `exp (i A a / 2)` for two sets of
the cover are gauge invariant, and `g` multiplies the spinor `exp (i A a / 2) Φ` by a constant.

## Main definitions

* `FurtherProofs.MonopoleKnot.PhaseAtlas e`: the cover with its operators.
* `FurtherProofs.MonopoleKnot.PhaseAtlas.form`, `FurtherProofs.MonopoleKnot.PhaseAtlas.spinor`,
  `FurtherProofs.MonopoleKnot.PhaseAtlas.transition`: the integrals of the three expressions
  against functions.
* `FurtherProofs.MonopoleKnot.PhaseAtlas.total`: their sum over the cover.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open MeasureTheory Set Manifold MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The map `g` is `c * exp (i A b)` for `b = g⁻¹ dg / i` where `ζ` does not vanish. -/
def HasConstant (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) (ζ : Y → ℝ)
    (A : (Y → Fin 3 → ℝ) → Y → ℝ) (g : Y → ℂ) (c : ℂ) : Prop :=
  ∀ y, ζ y ≠ 0 → g y =
    c * Complex.exp (A (fun x i => ((g x)⁻¹ * frameDeriv e i g x).im) y * Complex.I)

/-- Smoothing operators on one-forms, the exponentials of which give all maps to the circle up to one
constant, on the sets of a finite cover where the weights do not vanish. -/
structure PhaseAtlas (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) where
  /-- The number of sets of the cover. -/
  card : ℕ
  /-- The functions whose supports give the cover. -/
  weight : Fin card → Y → ℝ
  /-- The smoothing operators. -/
  phase : Fin card → (Y → Fin 3 → ℝ) → Y → ℝ
  contMDiff_weight : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (weight k)
  isSmoothing_phase : ∀ k, IsSmoothing e (phase k)
  exists_weight_ne_zero : ∀ y, ∃ k, weight k y ≠ 0
  exists_constant : ∀ g ∈ gaugeGroup Y, ∃ c, ∀ k, HasConstant e (weight k) (phase k) g c

/-- Phase atlases exist. -/
theorem nonempty_phaseAtlas [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) : Nonempty (PhaseAtlas e) := by
  obtain ⟨n, ζ, A, hζ, hA, h0, h⟩ := exists_phases he
  exact ⟨⟨n, ζ, A, hζ, hA, h0, h⟩⟩

namespace PhaseAtlas

variable (P : PhaseAtlas e) (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The factor `exp (i A a / 2)` of the set `k`. -/
def factor (k : Fin P.card) (a : Y → Fin 3 → ℝ) (y : Y) : ℂ :=
  Complex.exp ((P.phase k a y / 2 : ℝ) * Complex.I)

/-- The integral of `a - d (A a)` against `η` on the set `k`. -/
def form (k : Fin P.card) (η : Y → Fin 3 → ℝ) (x : MonopoleFloer.Field Y) : ℝ :=
  ∫ y, P.weight k y * ∑ i, η y i * (x.1 y i - frameDeriv e i (P.phase k x.1) y) ∂frameVolume e

/-- The integral of the spinor `exp (i A a / 2) Φ` against `U` on the set `k`. -/
def spinor (k : Fin P.card) (U : Y → ℍ[ℝ]) (x : MonopoleFloer.Field Y) : ℝ :=
  ∫ y, P.weight k y *
    ⟪U y, spinorSMul (direction he u y) (P.factor k x.1 y) (x.2 y)⟫ ∂frameVolume e

/-- The integral against `b` of the quotient of the factors of two sets. -/
def transition (k l : Fin P.card) (b : Y → ℂ) (x : MonopoleFloer.Field Y) : ℝ :=
  ∫ y, P.weight k y * P.weight l y *
    (b y * (P.factor k x.1 y * (P.factor l x.1 y)⁻¹)).re ∂frameVolume e

/-- The values of the functions against which the expressions are integrated. -/
abbrev Test : Type :=
  (Fin P.card → Fin 3 → ℝ) × (Fin P.card → ℍ[ℝ]) × (Fin P.card → Fin P.card → ℂ)

/-- The sum of all integrals, with the test functions of the spinors multiplied by the number `w`. -/
def total (v : Y → P.Test) (w : ℂ) (x : MonopoleFloer.Field Y) : ℝ :=
  ∑ k, (P.form k (fun y => (v y).1 k) x +
    P.spinor he u k (fun y => spinorSMul (direction he u y) w ((v y).2.1 k)) x +
    ∑ l, P.transition k l (fun y => (v y).2.2 k l) x)

end PhaseAtlas

end FurtherProofs.MonopoleKnot
