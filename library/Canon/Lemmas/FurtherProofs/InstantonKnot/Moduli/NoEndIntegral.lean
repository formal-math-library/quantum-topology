/-
Integrals over the solutions on a closed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.RegularDimensions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ClosedStokes
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ExistsVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FunctionIntegrand
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.OrbitVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularVolume

/-!
# Integrals over the solutions on a closed four-manifold

A closed four-manifold is one without ends.  Then all connections have the same limits.  So the
integral over the solutions with given limits is the integral over all solutions, if these are
regular and have the same dimension.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.solutions_ofDimension_eq`: the solutions.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.integral_eq_of_isEmpty`: the integrals.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.isIntegrable_of_isEmpty`: they converge.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} [IsEmpty κ] {N : κ → SliceDatum J} {ε : κ → ℝ}
  (W : F.Ends N ε) {P : Perturbation F} {k : ℕ}

/-- Without ends all solutions have the same limits. -/
theorem solutions_ofDimension_eq (hP : ∀ A, F.IsSolution P.toFun A → P.IsRegularPoint k A)
    (x : ∀ k, (N k).CriticalClass) :
    P.problem.solutions (W.ofDimension P.problem x k) = P.problem.solutions univ := by
  refine Subset.antisymm (fun z hz => ⟨hz.1, _root_.trivial⟩) fun z hz => ⟨hz.1, ?_, ?_⟩
  · exact ⟨z.2, 0, hz.1.isField.1, .of_isNear (.refl _ _), isEmptyElim⟩
  · obtain ⟨L, hL, hF, hi, -⟩ := hP z.2 (Perturbation.isSolution_of_problem hz.1)
    exact ⟨L, hL, hF, hi⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

variable {o : (P.family Unit).Signs univ} (ho : o.IsInvariant)
  (hP : ∀ A, F.IsSolution P.toFun A → P.IsRegularPoint k A)
  (hcov : ∀ z : P.problem.SolutionSpace univ, ∃ V γ,
    o.IsPositiveFamily (EuclideanSpace.basisFun (Fin k) ℝ).toBasis V γ ∧ ∃ s ∈ V, γ s = z)
  (hgap : ∀ z : P.problem.SolutionSpace univ, ∃ D, F.HasGap z.field D) {𝒟 : Set (M → FormSpace)}
  (h𝒟 : ∀ z : P.problem.SolutionSpace univ, z.field ∈ 𝒟) {Ω : SectionForm M FormSpace k}
  (hΩ : F.IsBasic 𝒟 Ω) (x : ∀ k, (N k).CriticalClass)
include ho hP hcov hgap h𝒟 hΩ

/-- The values at equivalent solutions. -/
private theorem value_eq_of_isEmpty {z w : P.problem.SolutionSpace univ}
    (hzw : (OrbitSpace.mk z : OrbitSpace F.boundedGaugeGroup _) = OrbitSpace.mk w) :
    P.problem.value (o.mono (K' := {z | z.2 ∈ W.withLimits x}) fun _ _ => _root_.trivial).sgn
      (Ω.onPairs Unit) (w.parameter, w.field) =
        P.problem.value o.sgn (Ω.onPairs Unit) (z.parameter, z.field) := by
  have hw : (w.parameter, w.field) ∈ P.problem.solutions (W.ofDimension P.problem x k) :=
    W.solutions_ofDimension_eq hP x ▸ w.2
  refine Eq.trans (congrArg (fun n : ℤ => (n : ℝ) * _) ?_) (Family.value_eq (P := P.family Unit)
    hcov hgap (fun _ => _root_.trivial) ho hΩ (h𝒟 z) (h𝒟 w) hzw).symm
  exact o.sgn_mono _ hw.2.1 _

/-- **Integrals over the solutions on a closed four-manifold**, as integrals over the solutions
with given limits. -/
theorem integral_eq_of_isEmpty : W.integral (P := P) (x := x) (o.mono fun _ _ => _root_.trivial) Ω =
    (P.problem.integral univ o.sgn (Ω.onPairs Unit) : ℝ) := by
  have := Family.lindelofSpace_orbitSpace (P := P.family Unit) (K := univ)
  exact congrArg Complex.ofReal (Problem.integral_eq_of_solutions_eq
    (W.solutions_ofDimension_eq hP x).symm (fun z => let ⟨V, γ, hγ, h⟩ := hcov z
      ⟨V, γ, hγ.isOrbitChart, h⟩) fun _ _ => W.value_eq_of_isEmpty ho hP hcov hgap h𝒟 hΩ x)

/-- **Integrals over the solutions on a closed four-manifold converge.** -/
theorem isIntegrable_of_isEmpty (hp : (P.family Unit).IsProperAt ())
    {Ω' : SectionForm M FormSpace (k + 1)} (hd : F.forms.IsExtDeriv 𝒟 Ω Ω') :
    W.IsIntegrable (P := P) (x := x) (o.mono fun _ _ => _root_.trivial) Ω := by
  have := Family.lindelofSpace_orbitSpace (P := P.family Unit) (K := univ)
  exact Problem.integrable_value_of_solutions_eq (W.solutions_ofDimension_eq hP x).symm
    (fun z => let ⟨V, γ, hγ, h⟩ := hcov z
      ⟨V, γ, hγ.isOrbitChart, h⟩) (fun _ _ => W.value_eq_of_isEmpty ho hP hcov hgap h𝒟 hΩ x)
        (Family.integrable_value (P := P.family Unit) ho hcov hgap (fun _ => _root_.trivial)
          hp h𝒟 hΩ hd)

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
