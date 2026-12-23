/-
The numbers of a closed four-manifold from one family of solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ProperIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.WholeFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.ClosedTransfer
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.ClosedSums

/-!
# Numbers from one family of solutions

On a closed four-manifold let almost all anti-self-dual connections belong to one positive family.
Then the numbers of a point and of a surface are integrals over the parameters of this family.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isPositiveFamily_of_isRegularPoint`:
  regular solutions belong to positive families.
* `FurtherProofs.InstantonKnot.QuaternionBundle.hasNumbers_of_isPositiveFamily`: the numbers.
-/

open scoped Manifold ContDiff Real
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}

/-- **Regular solutions belong to positive families.** -/
theorem exists_isPositiveFamily_of_isRegularPoint {k : ℕ} (hreg : ∀ A, F.IsSolution 0 A →
      (∃ C, F.HasGap A C) ∧ (0 : Perturbation F).IsRegularPoint (k + 1) A)
    (o : ((0 : Perturbation F).family Unit).Signs univ)
    (z : (0 : Perturbation F).problem.SolutionSpace univ) : ∃ V γ,
      o.IsPositiveFamily (EuclideanSpace.basisFun (Fin (k + 1)) ℝ).toBasis V γ ∧
        ∃ s ∈ V, γ s = z := by
  obtain ⟨⟨C, hC⟩, L, hL, -, hi, hs⟩ := hreg _ (Perturbation.isSolution_of_problem z.isSolution)
  exact Family.exists_isPositiveFamily o (fun _ _ => _root_.trivial) z hC hL hs _
    (mod_cast (LinearMap.index_of_surjective hs).symm.trans hi)
      Perturbation.hasSmoothBounds_zero.isSmoothTerm Empty.rec

/-- **The numbers from one family.**  Let a positive family miss only a null set of solutions.  Then
the numbers of the manifold are the integrals of the forms over its parameters. -/
theorem hasNumbers_of_isPositiveFamily [ConnectedSpace M] (hreg : ∀ A, F.IsSolution 0 A →
      (∃ C, F.HasGap A C) ∧ (0 : Perturbation F).IsRegularPoint 4 A)
    (hp : ((0 : Perturbation F).family Unit).IsProperAt ())
    {o : ((0 : Perturbation F).family Unit).Signs univ} (ho : o.IsInvariant)
    {V : Set (EuclideanSpace ℝ (Fin 4))}
    {γ : EuclideanSpace ℝ (Fin 4) → (0 : Perturbation F).problem.SolutionSpace univ}
    (h : o.IsPositiveFamily (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis V γ)
    (h0 : (0 : Perturbation F).problem.volume univ 4 ((fun s =>
      (OrbitSpace.mk (γ s) : OrbitSpace F.boundedGaugeGroup _)) '' V)ᶜ = 0)
    {β : M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ} (hβ : IsClosedBivector T β)
    (x : M) :
    F.HasNumbers β
      (-(1 / (2 * π ^ 2)) * ∫ s in V, (F.horizontalConnection x).fourForm.pullback
        (fun s => (γ s).field) s (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis)
      ((1 / (4 * π ^ 2)) ^ 2 * ∫ s in V, ((F.surfaceForm β).wedge (F.surfaceForm β)).pullback
        (fun s => (γ s).field) s (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis) where
  isRegularPoint hA := (hreg _ hA).2
  exists_signs := by
    have hcov := exists_isPositiveFamily_of_isRegularPoint hreg o
    have h1 (z : (0 : Perturbation F).problem.SolutionSpace univ) :=
      hreg _ (Perturbation.isSolution_of_problem z.isSolution)
    have h𝒟 (z : (0 : Perturbation F).problem.SolutionSpace univ) : z.field ∈ F.irreducibles :=
      (h1 z).2.mem_irreducibles z.isSolution.isField.1
    obtain ⟨Ω, hΩ, hΩ'⟩ := F.exists_isExtDeriv_pointClassForm_sub x
    refine ⟨o, ho, ?_, ?_⟩
    · rw [Family.integral_eq_of_isExtDeriv ho hcov (fun z => (h1 z).1) (fun _ => _root_.trivial)
        hp h𝒟 hΩ' ((F.horizontalConnection x).isBasic_fourForm.const_smul _) isBasic_pointClassForm
        hΩ ((F.horizontalConnection x).isExtDeriv_fourForm.const_smul _),
        h.integral_eq hcov (fun z => (h1 z).1) ho (fun _ => _root_.trivial) h0
          ((F.horizontalConnection x).isBasic_fourForm.const_smul _) h𝒟, mul_right_comm, mul_assoc]
      exact congrArg _ (integral_const_mul _ _)
    · exact congrArg _ (h.integral_eq hcov (fun z => (h1 z).1) ho (fun _ => _root_.trivial) h0
        ((isBasic_surfaceForm hβ).wedge (isBasic_surfaceForm hβ)) h𝒟)

end FurtherProofs.InstantonKnot.QuaternionBundle
