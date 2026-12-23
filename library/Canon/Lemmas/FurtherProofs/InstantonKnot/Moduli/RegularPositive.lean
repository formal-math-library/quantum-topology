/-
Positive families of solutions through regular solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ChartFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.PerturbedChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.PositiveNear
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OtherParameters

/-!
# Positive families through regular solutions

In a family of metrics and smooth perturbations on a closed four-manifold there is a positive family
of solutions through each irreducible regular solution.

## Main results

* `FurtherProofs.InstantonKnot.Family.exists_isPositiveFamily_of_isZeroChart`: from a
  parametrisation of the small solutions.
* `FurtherProofs.InstantonKnot.Family.exists_isPositiveFamily`: smooth perturbations.
-/

open scoped Manifold ContDiff NNReal
open Set Manifold MeasureTheory Module Function Metric
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {P : Family F Λ} {S : Set (M → FormSpace)}
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {k : ℕ} (o : P.Signs S)
  (hS : ∀ A, F.theory.IsField A → A ∈ S) (z : (P.problem fun _ _ => ()).SolutionSpace univ)
  {C : ℝ≥0} (hC : F.HasGap z.field C)
  {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
  (hL : (P.problem fun _ _ => ()).IsLinearization (z.parameter, z.field) L) (hs : Surjective L)
  (e : Basis (Fin (k + 1)) ℝ U) (hk : finrank ℝ L.ker = k + 1)
include hS hC hL hs hk

/-- **Positive families through a regular solution**, from a parametrisation of the small
solutions. -/
theorem exists_isPositiveFamily_of_isZeroChart {r : ℝ} (hr : 0 < r)
    {j : EuclideanSpace ℝ (Fin (k + 1)) → Λ × F.imaginaryForms.jets}
    (hj : IsZeroChart (fun x => ∃ w, P.IsSmallSolution (z.parameter, z.field) x w) univ r j) :
    ∃ (V : Set U) (γ : U → (P.problem fun _ _ => ()).SolutionSpace univ),
      o.IsPositiveFamily e V γ ∧ ∃ s ∈ V, γ s = z := by
  obtain ⟨ρ, hρ, γ, rfl, hf, hp, hmk, hv⟩ := exists_family_of_isZeroChart hC hr hj
  exact exists_isPositiveFamily_of_injective o (fun z => hS _ z.isSolution.isField) isOpen_ball hmk
    hf hp (mem_ball_self hρ) (e.equivFunL.trans (EuclideanSpace.equiv _ ℝ).symm) e hL hs hk
    k.succ_ne_zero (hj.injective_fderiv (mem_ball_self hr)) (linearization_fderiv_eq_zero hr hj hL)
    hv

/-- **Positive families through a regular solution** of a family of metrics and smooth
perturbations. -/
theorem exists_isPositiveFamily (hP : P.fixedTerm.IsSmoothTerm)
    (hP' : ∀ m, (P.localTerm m).IsSmoothTerm) :
    ∃ (V : Set U) (γ : U → (P.problem fun _ _ => ()).SolutionSpace univ),
      o.IsPositiveFamily e V γ ∧ ∃ s ∈ V, γ s = z := by
  have : FiniteDimensional ℝ L.ker := .of_finrank_pos (hk ▸ k.succ_pos)
  obtain ⟨r, hr, j, hj⟩ := exists_isZeroChart hP hP' z.isSolution hL hs hk
  exact exists_isPositiveFamily_of_isZeroChart o hS z hC hL hs e hk hr hj

end FurtherProofs.InstantonKnot.Family
