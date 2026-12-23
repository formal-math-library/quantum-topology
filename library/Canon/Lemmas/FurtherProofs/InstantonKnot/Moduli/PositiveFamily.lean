/-
Oriented parametrisations of the solutions of a family of equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.SliceSpaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.OrbitChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Ends

/-!
# Oriented parametrisations of solutions

In a family of metrics and perturbations of the equation of anti-self-duality, pairs of a parameter
and a solution are parametrised by an open subset of a vector space.  The linearised equation at a
solution, with the inner products with the derivatives of the parametrisation as further conditions,
is an isomorphism.  Its sign is that of the parametrisation.

## Main definitions

* `FurtherProofs.InstantonKnot.withVectors L q b`: the operator `L` with further conditions.
* `FurtherProofs.InstantonKnot.Problem.SolutionSpace.velocity γ s`: the derivative of a family of
  solutions.
* `FurtherProofs.InstantonKnot.Family.product`: the inner products of the metrics of a family.
* `FurtherProofs.InstantonKnot.Family.Signs.IsPositiveFamily`: parametrisations with the sign `1`.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Module Topology
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The operator `L`, with the products `q` with the vectors `b` as further conditions. -/
def withVectors {X Y Z Φ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] {k : ℕ} (L : X →L[ℝ] Y × Φ) (q : X →L[ℝ] Z →L[ℝ] ℝ) (b : Fin k → Z) :
    X →L[ℝ] Y × (Φ × EuclideanSpace ℝ (Fin k)) :=
  (ContinuousLinearEquiv.prodAssoc ℝ Y Φ _).toContinuousLinearMap ∘L L.prod
    ((EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun i => q.flip (b i))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The derivative at `s` of a family of pairs of a parameter and a solution. -/
def Problem.SolutionSpace.velocity {Φ : Type*} [Zero Φ] {P : Problem F.theory Λ Φ}
    {K : Set (Λ × (M → FormSpace))} (γ : U → P.SolutionSpace K) (s : U) :
    U →L[ℝ] Λ × Lp (ImaginaryForm 4) 2 T.volume :=
  fderiv ℝ (fun u => ((γ u).parameter, F.theory.difference (γ s).field (γ u).field)) s

namespace Family

variable [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- The function spaces for the metrics of the family. -/
def spaces (P : Family F Λ) :
    SliceSpaces F.theory Λ F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume) :=
  F.sliceSpaces P.isSmoothFamily_metric P.isCompact_core fun l _ hx => P.metric_eq_one l hx

variable [FiniteDimensional ℝ Λ]

/-- The inner product of pairs of a parameter and a one-form, for the metric with the parameter
`l`. -/
def product (P : Family F Λ) (l : Λ) : Λ × Lp (ImaginaryForm 4) 2 T.volume →L[ℝ]
    Λ × Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (toEuclidean.toContinuousLinearMap ∘L .fst ℝ Λ _)
      (toEuclidean.toContinuousLinearMap ∘L .fst ℝ Λ _) +
    (innerSL ℝ).bilinearComp (P.spaces.embedding l ∘L .snd ℝ Λ _)
      (P.spaces.embedding l ∘L .snd ℝ Λ _)

/-- The linearised equation at the pair `z`, with the inner products with the vectors `b` as further
conditions. -/
def framedOperator (P : Family F Λ) (z : Λ × (M → FormSpace)) {k : ℕ}
    (b : Fin k → Λ × Lp (ImaginaryForm 4) 2 T.volume) : Λ × F.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Unit × EuclideanSpace ℝ (Fin k)) :=
  withVectors ((P.problem fun _ _ => ()).linearization z)
    (P.product z.1 ∘L (ContinuousLinearMap.id ℝ Λ).prodMap F.imaginaryForms.jetValue) b

variable [T2Space M] {P : Family F Λ} {S : Set (M → FormSpace)} {K : Set (Λ × (M → FormSpace))}
  [(P.problem fun _ _ => ()).IsInvariant K]

/-- **Positive families of solutions**: smooth families which parametrise an open part of the
solutions in `K` up to gauge equivalence.  For the signs `o` the basis `e` is positive. -/
structure Signs.IsPositiveFamily (o : P.Signs S) {k : ℕ} (e : Basis (Fin k) ℝ U) (V : Set U)
    (γ : U → (P.problem fun _ _ => ()).SolutionSpace K) : Prop where
  isOpen : IsOpen V
  isOpenEmbedding : IsOpenEmbedding (V.domRestrict fun s =>
    (OrbitSpace.mk (γ s) : OrbitSpace F.boundedGaugeGroup _))
  isSmoothFamily : F.forms.IsSmoothFamily V fun s => (γ s).field
  contDiffOn_parameter : ContDiffOn ℝ ∞ (fun s => (γ s).parameter) V
  isInvertible : ∀ s ∈ V, (P.framedOperator ((γ s).parameter, (γ s).field) fun i =>
    Problem.SolutionSpace.velocity γ s (e i)).IsInvertible
  sgn_eq_one : ∀ s ∈ V, o.sgn ((γ s).parameter, (γ s).field)
    (P.framedOperator ((γ s).parameter, (γ s).field) fun i =>
      Problem.SolutionSpace.velocity γ s (e i)) = 1

end Family

end FurtherProofs.InstantonKnot
