/-
Integrals over compact spaces of solutions on a closed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.NoEndIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularGap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularPositive

/-!
# Integrals over compact spaces of solutions

Let the solutions of a perturbed equation on a closed four-manifold be regular, and compact up to
gauge equivalence.  Then the integrals of forms over them converge, and they depend on the forms
only up to derivatives.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.isSolution_problem_iff`: the solutions.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.integral_eq_of_isProperAt`: forms with the
  same integral.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.isIntegrable_of_isProperAt`: the integrals
  converge.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [CompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {P : Perturbation F}

/-- The solutions over a closed manifold. -/
theorem Perturbation.isSolution_problem_iff {A : M → FormSpace} :
    P.problem.IsSolution ((), A) ↔ F.IsSolution P.toFun A := by
  refine ⟨isSolution_of_problem, fun h => ⟨⟨h.1, ?_⟩, funext fun x => ?_, rfl⟩⟩
  · exact (isCompact_range h.1.1.continuous_norm).bddAbove.imp fun _ h x => h ⟨x, rfl⟩
  · show F.theory.equation 1 A x + (P.family Unit).term () A x = 0
    rw [equation_of_eq_one (fun _ => rfl) (h.1.1.isSmoothAt x), P.family_term]
    exact congrFun (isSolution_iff.1 h).2 x

variable [I.Boundaryless] [T2Space M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} [IsEmpty κ] {N : κ → SliceDatum J} {ε : κ → ℝ}
  (W : F.Ends N ε) (x : ∀ k, (N k).CriticalClass) {k : ℕ} (hP : P.IsSmoothTerm)
  (hreg : ∀ A, F.IsSolution P.toFun A → P.IsRegularPoint (k + 1) A)
include hreg

/-- Regular solutions have a gap. -/
private theorem exists_gap (z : P.problem.SolutionSpace univ) : ∃ D, F.HasGap z.field D := by
  obtain ⟨C, hC⟩ := F.imaginaryForms.exists_isEmbedded
  exact (hreg _ (Perturbation.isSolution_of_problem z.isSolution)).exists_hasGap
    z.isSolution.isField hC

include hP

/-- Regular solutions belong to positive families. -/
private theorem exists_isPositiveFamily (o : (P.family Unit).Signs univ)
    (z : P.problem.SolutionSpace univ) : ∃ V γ,
      o.IsPositiveFamily (EuclideanSpace.basisFun (Fin (k + 1)) ℝ).toBasis V γ ∧
        ∃ s ∈ V, γ s = z := by
  obtain ⟨D, hD⟩ := exists_gap hreg z
  obtain ⟨L, hL, -, hi, hs⟩ := hreg _ (Perturbation.isSolution_of_problem z.isSolution)
  exact Family.exists_isPositiveFamily o (fun _ _ => trivial) z hD hL hs _
    (mod_cast (LinearMap.index_of_surjective hs).symm.trans hi) hP Empty.rec

variable (hp : (P.family Unit).IsProperAt ()) {o : (P.family Unit).Signs univ} (ho : o.IsInvariant)
  {𝒟 : Set (M → FormSpace)} (h𝒟 : ∀ A, F.IsSolution P.toFun A → A ∈ 𝒟)
include hp ho h𝒟

/-- **Forms which differ by a derivative** have the same integral over compact spaces of
solutions. -/
theorem QuaternionBundle.Ends.integral_eq_of_isProperAt {β : SectionForm M FormSpace k}
    {Ω Ω₁ : SectionForm M FormSpace (k + 1)} {Ω' : SectionForm M FormSpace (k + 2)}
    (hβ : F.IsBasic 𝒟 β) (hΩ : F.IsBasic 𝒟 Ω) (hΩ₁ : F.IsBasic 𝒟 Ω₁)
    (hd : F.forms.IsExtDeriv 𝒟 β (Ω₁ - Ω)) (hd' : F.forms.IsExtDeriv 𝒟 Ω Ω') :
    W.integral (P := P) (x := x) (o.mono fun _ _ => _root_.trivial) Ω₁ =
      (P.problem.integral univ o.sgn (Ω.onPairs Unit) : ℝ) := by
  have h (z : P.problem.SolutionSpace univ) : z.field ∈ 𝒟 :=
    h𝒟 _ (Perturbation.isSolution_of_problem z.isSolution)
  rw [W.integral_eq_of_isEmpty ho hreg (exists_isPositiveFamily hP hreg o) (exists_gap hreg) h
    hΩ₁]
  exact congrArg Complex.ofReal (Family.integral_eq_of_isExtDeriv ho
    (exists_isPositiveFamily hP hreg o) (exists_gap hreg) (fun _ => _root_.trivial) hp h hβ hΩ
      hΩ₁ hd hd')

omit hreg in
/-- **Integrals over compact spaces of solutions converge.** -/
theorem QuaternionBundle.Ends.isIntegrable_of_isProperAt {k : ℕ} (hk : k ≠ 0)
    (hreg : ∀ A, F.IsSolution P.toFun A → P.IsRegularPoint k A) {Ω : SectionForm M FormSpace k}
    {Ω' : SectionForm M FormSpace (k + 1)} (hΩ : F.IsBasic 𝒟 Ω) (hd : F.forms.IsExtDeriv 𝒟 Ω Ω') :
    W.IsIntegrable (P := P) (x := x) (o.mono fun _ _ => _root_.trivial) Ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  exact W.isIntegrable_of_isEmpty ho hreg (exists_isPositiveFamily hP hreg o) (exists_gap hreg)
    (fun z => h𝒟 _ (Perturbation.isSolution_of_problem z.isSolution)) hΩ x hp hd

end FurtherProofs.InstantonKnot
