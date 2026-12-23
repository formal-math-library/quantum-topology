/-
The volume of a space of solutions, and integrals of forms over it.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Number
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.SmoothJets
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.SolutionSpace

/-!
# Integrals over spaces of solutions

## Main definitions

* `FurtherProofs.Orbifold.Problem.tangentSpace P z`: the tangent space.
* `FurtherProofs.Orbifold.Problem.frameAt P z k`: an orthonormal basis.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (toForm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

/-- The product in `L²` of two one-forms for another metric. -/
def MetricFrame.Stretch.product {n : ℕ} {T : MetricFrame I M n} (G : T.Stretch) {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a b : M → PiLp 2 fun _ : Fin n => V) : ℝ :=
  ∫ x, ⟪G.components a x, G.components b x⟫ ∂(T.stretch G).volume

namespace Problem

open FurtherProofs.InstantonKnot (toForm)

variable {T : MetricFrame I M 4} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- The tangent space at `z`: the smooth solutions of the linearised problem, with gauge fixing. -/
def tangentSpace {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
    [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D} (P : Problem 𝒯 Λ Φ)
    (z : Λ × (M → V)) : Submodule ℝ (Λ × 𝒯.bundle.smoothSections) :=
  LinearMap.ker ((P.linearization z).toLinearMap ∘ₗ LinearMap.id.prodMap 𝒯.bundle.smoothJet)

variable {F : QuaternionBundle T}

/-- The directions in which a parameter and a connection can be varied. -/
def direction : Λ × F.imaginaryForms.smoothSections →ₗ[ℝ] Λ × (M → FormSpace) :=
  LinearMap.id.prodMap (toForm.toLinearMap.compLeft M ∘ₗ F.imaginaryForms.smoothSections.subtype)

variable [FiniteDimensional ℝ Λ] (P : Problem F.theory Λ Φ)

/-- The product of two directions, for the metric of the parameter `l`. -/
def product (l : Λ) (y y' : Λ × (M → FormSpace)) : ℝ :=
  ⟪toEuclidean y.1, toEuclidean y'.1⟫ + (P.metric l).product y.2 y'.2

/-- The directions `b` are an orthonormal basis of the tangent space at `z`. -/
structure IsFrameAt (z : Λ × (M → FormSpace)) {k : ℕ}
    (b : Fin k → Λ × F.imaginaryForms.smoothSections) : Prop where
  span_eq : Submodule.span ℝ (range b) = P.tangentSpace z
  product_eq (i j : Fin k) :
    P.product z.1 (direction (b i)) (direction (b j)) = if i = j then 1 else 0

open Classical in
/-- An orthonormal basis of the tangent space at `z`, if this has `k` dimensions. -/
def frameAt (z : Λ × (M → FormSpace)) (k : ℕ) : Fin k → Λ × F.imaginaryForms.smoothSections :=
  if h : ∃ b : Fin k → Λ × F.imaginaryForms.smoothSections, P.IsFrameAt z b then h.choose else 0

variable {P} {K : Set (Λ × (M → FormSpace))} {k : ℕ}

/-- To first order at the solution `z`, coordinates of solutions up to gauge equivalence. -/
def coordinates (k : ℕ) (z w : P.SolutionSpace K) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i => P.product z.parameter (direction (P.frameAt (z.parameter, z.field) k i))
    (w.parameter - z.parameter, w.field - z.field)

end Problem

end FurtherProofs.Orbifold
