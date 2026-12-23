/-
The volume of a space of solutions, and integrals of forms over it.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Number
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.SmoothJets
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.GaugeAction
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.OrbitChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.ConnectionForm

/-!
# Integrals over spaces of solutions

Where a problem is regular, its solutions form a manifold up to gauge equivalence.  The tangent
space at a solution consists of the solutions of the linearised problem with gauge fixing.  It has
the inner product of `L²` for the metric of the solution, so the manifold has a volume, and forms
can be integrated over it.

## Main definitions

* `FurtherProofs.InstantonKnot.PairForm Λ M V k`: forms on pairs of a parameter and a section.
* `FurtherProofs.InstantonKnot.Problem.tangentSpace P z`: the tangent space.
* `FurtherProofs.InstantonKnot.Problem.frameAt P z k`: an orthonormal basis.
* `FurtherProofs.InstantonKnot.Problem.volume P K k`: the volume of the space of solutions in `K`,
  which has `k` dimensions.
* `FurtherProofs.InstantonKnot.Problem.integral P K sgn Ω`: the integral of the form `Ω`.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The forms of degree `k` on pairs of a parameter and a section of a bundle. -/
abbrev PairForm (Λ M V : Type*) [AddCommGroup Λ] [Module ℝ Λ] [AddCommGroup V] [Module ℝ V]
    (k : ℕ) : Type _ := Λ × (M → V) → (Λ × (M → V)) [⋀^Fin k]→ₗ[ℝ] ℝ

/-- The form on pairs that sees only the section. -/
def SectionForm.onPairs {M V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ} (Ω : SectionForm M V k)
    (Λ : Type*) [AddCommGroup Λ] [Module ℝ Λ] : PairForm Λ M V k :=
  fun z => (Ω z.2).compLinearMap (.snd ℝ Λ (M → V))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

/-- The product in `L²` of two one-forms for another metric. -/
def MetricFrame.Stretch.product {n : ℕ} {T : MetricFrame I M n} (G : T.Stretch) {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a b : M → PiLp 2 fun _ : Fin n => V) : ℝ :=
  ∫ x, ⟪G.components a x, G.components b x⟫ ∂(T.stretch G).volume

namespace Problem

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

/-- The linearised problem at `z` with the coordinates in this basis as further conditions. -/
def framedLinearization (z : Λ × (M → FormSpace)) (k : ℕ) :
    Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume ×
      (Φ × EuclideanSpace ℝ (Fin k)) :=
  (ContinuousLinearEquiv.prodAssoc ℝ _ Φ _).toContinuousLinearMap ∘L (P.linearization z).prod
    ((EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearMap ∘L ContinuousLinearMap.pi fun i =>
      (innerSL ℝ (toEuclidean (P.frameAt z k i).1) ∘L toEuclidean.toContinuousLinearMap).coprod
        (innerSL ℝ (F.imaginaryForms.jetValue (F.imaginaryForms.smoothJet (P.frameAt z k i).2)) ∘L
          F.imaginaryForms.jetValue))

/-- The value of the form `Ω` on an orthonormal basis of the tangent space at `z` which is positive
for the signs `sgn`. -/
def value {k : ℕ} (sgn : Λ × (M → FormSpace) → (Λ × F.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 T.volume × (Φ × EuclideanSpace ℝ (Fin k))) → ℤ)
    (Ω : PairForm Λ M FormSpace k) (z : Λ × (M → FormSpace)) : ℝ :=
  sgn z (P.framedLinearization z k) * Ω z fun i => direction (P.frameAt z k i)

variable {P} {K : Set (Λ × (M → FormSpace))} {k : ℕ}

/-- To first order at the solution `z`, coordinates of solutions up to gauge equivalence. -/
def coordinates (k : ℕ) (z w : P.SolutionSpace K) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i => P.product z.parameter (direction (P.frameAt (z.parameter, z.field) k i))
    (w.parameter - z.parameter, w.field - z.field)

variable [BoundarylessManifold I M] [T2Space M] [P.IsInvariant K]

/-- The measure `μ` on the space of orbits is the volume. -/
def IsVolume (k : ℕ) (μ : Measure (OrbitSpace F.boundedGaugeGroup (P.SolutionSpace K))) : Prop :=
  ∀ (V : Set (EuclideanSpace ℝ (Fin k))) (γ : EuclideanSpace ℝ (Fin k) → P.SolutionSpace K),
    IsOrbitChart F.boundedGaugeGroup edist (coordinates k) V γ →
      IsDensityChart μ volume V (fun s => OrbitSpace.mk (γ s)) (orbitDensity (coordinates k) γ)

variable (P K k)

open Classical in
/-- **The volume** of the space of the solutions in `K` up to gauge equivalence, which has `k`
dimensions. -/
def volume : Measure (OrbitSpace F.boundedGaugeGroup (P.SolutionSpace K)) :=
  if h : ∃ μ : Measure (OrbitSpace F.boundedGaugeGroup (P.SolutionSpace K)),
    SFinite μ ∧ IsVolume k μ then h.choose else 0

variable {k}

/-- **The integral** of the form `Ω` over the space of the solutions in `K` up to gauge equivalence,
with the orientation given by the signs `sgn`. -/
def integral (sgn : Λ × (M → FormSpace) → (Λ × F.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 T.volume × (Φ × EuclideanSpace ℝ (Fin k))) → ℤ)
    (Ω : PairForm Λ M FormSpace k) : ℝ :=
  ∫ q, P.value sgn Ω (q.exists_mk_eq.choose.parameter, q.exists_mk_eq.choose.field) ∂P.volume K k

end Problem

end FurtherProofs.InstantonKnot
