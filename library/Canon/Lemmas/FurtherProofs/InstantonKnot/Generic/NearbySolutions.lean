/-
Solutions near a solution with irreducible limits, for families of equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.TermBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.NearbySolutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.LimitGap

/-!
# Solutions near a solution with irreducible limits

The solutions of a family of equations near a solution with irreducible limits are, up to gauge
transformations, its sums with the small zeros of the equation with gauge fixing.  This also holds
if the perturbations from a Banach space are further parameters.

## Main results

* `FurtherProofs.InstantonKnot.Family.eventually_exists_isTranslate`: the equations of a family.
* `FurtherProofs.InstantonKnot.Family.eventually_exists_isTranslate_universal`: the equations with
  variable perturbations.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] {P : Family F Λ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {x : ∀ k, (N k).CriticalClass}
  (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
  (hx : ∀ k B, (⟦B⟧ : (N k).CriticalClass) = x k → (N k).bundle.IsIrreducible B.1)
  {c : Λ → (M → FormSpace) → Φ}
include hM hx

/-- **Solutions near a solution** of a family of equations. -/
theorem eventually_exists_isTranslate {K : Set (Λ × (M → FormSpace))}
    [(P.problem c).IsInvariant K] (z : (P.problem c).SolutionSpace K)
    (hz : z.field ∈ W.withLimits x)
    {Ψ : Λ × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hΨ : (P.problem c).IsSliceMap (z.parameter, z.field) Ψ)
    {U : Set (Λ × F.imaginaryForms.jets)} (hU : U ∈ 𝓝 0) :
    ∀ᶠ y in 𝓝 z, ∃ x ∈ U, Ψ x = 0 ∧ ∃ g : F.boundedGaugeGroup,
      F.theory.IsTranslate (z.parameter, z.field) x ((g • y).parameter, (g • y).field) := by
  obtain ⟨Q, hQ, hD, -⟩ := P.exists_perturbation_bound
  obtain ⟨D, hD⟩ := hD z.parameter
  obtain ⟨C, hC⟩ := W.exists_hasGap hM hx z.isSolution.isField.1 hz
  have h1 : MetricFrame.IsSmoothFamily (P.problem c).metric := P.isSmoothFamily_metric
  exact Problem.SolutionSpace.eventually_exists_isTranslate hQ h1 P.isCompact_core
    (fun l _ => P.metric_eq_one l) W z hC hD hΨ hU

/-- **Solutions near a solution** with variable perturbations. -/
theorem eventually_exists_isTranslate_universal {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {ι : Type} [Fintype ι] {D : PerturbationSpace F X} {b : ι → Λ → ℝ}
    (hb : ∀ i, Continuous (b i)) {K : Set ((Λ × (ι → X)) × (M → FormSpace))}
    [(P.universal D b c).IsInvariant K] (z : (P.universal D b c).SolutionSpace K)
    (hz : z.field ∈ W.withLimits x)
    {Ψ : (Λ × (ι → X)) × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hΨ : (P.universal D b c).IsSliceMap (z.parameter, z.field) Ψ)
    {U : Set ((Λ × (ι → X)) × F.imaginaryForms.jets)} (hU : U ∈ 𝓝 0) :
    ∀ᶠ y in 𝓝 z, ∃ x ∈ U, Ψ x = 0 ∧ ∃ g : F.boundedGaugeGroup,
      F.theory.IsTranslate (z.parameter, z.field) x ((g • y).parameter, (g • y).field) := by
  obtain ⟨Q, hQ, hD⟩ := P.exists_universal_bound D hb c
  obtain ⟨B, hB⟩ := hD z.parameter
  obtain ⟨C, hC⟩ := W.exists_hasGap hM hx z.isSolution.isField.1 hz
  have h1 : MetricFrame.IsSmoothFamily (P.universal D b c).metric :=
    P.isSmoothFamily_metric.comp contDiff_fst
  exact Problem.SolutionSpace.eventually_exists_isTranslate hQ h1 P.isCompact_core
    (fun l _ => P.metric_eq_one l.1) W z hC hB hΨ hU

end FurtherProofs.InstantonKnot.Family
