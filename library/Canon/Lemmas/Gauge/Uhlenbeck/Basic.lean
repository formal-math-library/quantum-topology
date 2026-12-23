/-
Connection forms on `ℝ⁴` in coordinates and their integral norms over the unit cube.
-/
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Connection forms on `ℝ⁴` in coordinates

The vocabulary of the proof of gauge fixing for connections with small curvature on the four-ball.
A connection form on `ℝ⁴` with values in a C⋆-algebra `𝔹` is given by its four components, and a
gauge transformation is a unitary valued function, so that its inverse is its adjoint.  Forms
with periods `ℤ⁴` are measured by integrals over the unit cube.

## Main definitions

* `Gauge.Uhlenbeck.pd`, `Gauge.Uhlenbeck.div`, `Gauge.Uhlenbeck.curv`: partial derivatives, the
  divergence and the curvature.
* `Gauge.Uhlenbeck.covD`, `Gauge.Uhlenbeck.CovBound`: the covariant derivative in the adjoint
  representation and bounds on the iterated covariant derivatives.
* `Gauge.Uhlenbeck.gaugeAct`: the action `u⋆ A u + u⋆ du` of a gauge transformation.
* `Gauge.Uhlenbeck.energy`, `Gauge.Uhlenbeck.quartic`, `Gauge.Uhlenbeck.pdEnergy`,
  `Gauge.Uhlenbeck.sobolev`: the integrals of squares and of fourth powers over the unit cube,
  and the squared Sobolev norms.
* `Gauge.Uhlenbeck.GaugeGroup`: a group of unitaries together with its Lie algebra.
-/

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace Gauge.Uhlenbeck

variable {𝔹 : Type*} [CStarAlgebra 𝔹]

/-- The function `f` has periods `ℤ⁴`. -/
def Periodic {V : Type*} (f : (Fin 4 → ℝ) → V) : Prop :=
  ∀ (x : Fin 4 → ℝ) (m : Fin 4 → ℤ), f (x + fun j => (m j : ℝ)) = f x

/-- The function `f` is smooth with periods `ℤ⁴`. -/
def SmoothPeriodic {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : (Fin 4 → ℝ) → V) : Prop :=
  ContDiff ℝ ∞ f ∧ Periodic f

/-- The `i`-th partial derivative. -/
def pd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (i : Fin 4)
    (f : (Fin 4 → ℝ) → V) (x : Fin 4 → ℝ) : V :=
  fderiv ℝ f x (Pi.single i 1)

/-- The divergence of a form given by its components. -/
def div (a : Fin 4 → (Fin 4 → ℝ) → 𝔹) (x : Fin 4 → ℝ) : 𝔹 :=
  ∑ i, pd i (a i) x

/-- The component `(i, j)` of the curvature `da + a ∧ a`. -/
def curv (a : Fin 4 → (Fin 4 → ℝ) → 𝔹) (i j : Fin 4) (x : Fin 4 → ℝ) : 𝔹 :=
  pd i (a j) x - pd j (a i) x + (a i x * a j x - a j x * a i x)

/-- The covariant derivative `∂ᵢ X + [A i, X]`. -/
def covD (A : Fin 4 → (Fin 4 → ℝ) → 𝔹) (i : Fin 4) (X : (Fin 4 → ℝ) → 𝔹) (x : Fin 4 → ℝ) : 𝔹 :=
  pd i X x + (A i x * X x - X x * A i x)

/-- The covariant derivatives of `X` of all orders up to `k` are bounded by `M`. -/
def CovBound (A : Fin 4 → (Fin 4 → ℝ) → 𝔹) : ℕ → ((Fin 4 → ℝ) → 𝔹) → ℝ → Prop
  | 0, X, M => ∀ x, ‖X x‖ ≤ M
  | k + 1, X, M => (∀ x, ‖X x‖ ≤ M) ∧ ∀ i, CovBound A k (covD A i X) M

/-- The form `u⋆ A u + u⋆ du`, the transform of `A` by the unitary valued function `u`. -/
def gaugeAct (u : (Fin 4 → ℝ) → 𝔹) (A : Fin 4 → (Fin 4 → ℝ) → 𝔹) (i : Fin 4)
    (x : Fin 4 → ℝ) : 𝔹 :=
  star (u x) * A i x * u x + star (u x) * pd i u x

/-- The unit cube `[0, 1]⁴`. -/
def cube : Set (Fin 4 → ℝ) :=
  Set.Icc 0 1

/-- The closed Euclidean unit ball in coordinates. -/
def unitBall : Set (Fin 4 → ℝ) :=
  {x | ∑ i, x i ^ 2 ≤ 1}

/-- The part of `ℝ⁴` near the sides of the unit cube in which the forms under study are pure
gauge. -/
def slab : Set (Fin 4 → ℝ) :=
  {x | ∃ i, x i ∈ Set.Icc (0 : ℝ) (1 / 8)}

/-- The integral of `‖f‖²` over the unit cube. -/
def energy {V : Type*} [NormedAddCommGroup V] (f : (Fin 4 → ℝ) → V) : ℝ :=
  ∫ x in cube, ‖f x‖ ^ 2

/-- The integral of `‖f‖⁴` over the unit cube. -/
def quartic {V : Type*} [NormedAddCommGroup V] (f : (Fin 4 → ℝ) → V) : ℝ :=
  ∫ x in cube, ‖f x‖ ^ 4

/-- The sum of the energies of all partial derivatives of order `k`. -/
def pdEnergy {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ℕ → ((Fin 4 → ℝ) → V) → ℝ
  | 0, f => energy f
  | k + 1, f => ∑ i, pdEnergy k (pd i f)

/-- The square of the Sobolev norm `L²_k` over the unit cube. -/
def sobolev {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ)
    (f : (Fin 4 → ℝ) → V) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), pdEnergy j f

/-- A group `G` of unitaries of `𝔹` with a space `𝔤` of skew-adjoint elements which serves as its
Lie algebra: `𝔤` is stable under conjugation and contains the logarithmic derivatives of curves
in `G`, and the solutions of `u' = u X` from `1` with `X` in `𝔤` stay in `G`. -/
structure GaugeGroup (G : Submonoid 𝔹) (𝔤 : Submodule ℝ 𝔹) : Prop where
  /-- The elements of `G` are unitary. -/
  mem_unitary : ∀ g ∈ G, g ∈ unitary 𝔹
  /-- The adjoint of an element of `G` is in `G`. -/
  star_mem : ∀ g ∈ G, star g ∈ G
  /-- The elements of `𝔤` are skew-adjoint. -/
  star_eq_neg : ∀ X ∈ 𝔤, star X = -X
  /-- `𝔤` is stable under conjugation by `G`. -/
  conj_mem : ∀ g ∈ G, ∀ X ∈ 𝔤, star g * X * g ∈ 𝔤
  /-- The logarithmic derivative of a curve in `G` lies in `𝔤`. -/
  logDeriv_mem : ∀ (u : ℝ → 𝔹) (t : ℝ) (v : 𝔹),
    (∀ s, u s ∈ G) → HasDerivAt u v t → star (u t) * v ∈ 𝔤
  /-- A solution of `u' = u X` which starts at `1` stays in `G`. -/
  transport_mem : ∀ (u X : ℝ → 𝔹), u 0 = 1 → Continuous X → (∀ s, X s ∈ 𝔤) →
    (∀ s, HasDerivAt u (u s * X s) s) → ∀ s, u s ∈ G

end Gauge.Uhlenbeck
