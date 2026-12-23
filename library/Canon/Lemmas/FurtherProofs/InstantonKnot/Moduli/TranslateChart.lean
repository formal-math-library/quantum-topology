/-
Parametrisations of solutions by sums of a connection and of forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.CompactChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ExistsSmoothChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FamilyOrientation

/-!
# Parametrisations by sums of a connection and of forms

The solutions in a family are sums of one connection and of forms.  The connection need not be a
solution.  If the family meets each orbit at most once, all orbits near its points, and if the
derivatives are independent up to gauge, then it is a parametrisation of orbits.

## Main result

* `FurtherProofs.InstantonKnot.Perturbation.isOrbitChart_of_isTranslate`.
-/

open scoped Manifold ContDiff NNReal ENNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F} {k : ℕ} {C : ℝ≥0}
  {K : Set (Unit × (M → FormSpace))} [P.problem.IsInvariant K] {z : Unit × (M → FormSpace)}
  {Θ V : Set (EuclideanSpace ℝ (Fin k))} {γ : EuclideanSpace ℝ (Fin k) → P.problem.SolutionSpace K}
  {j : EuclideanSpace ℝ (Fin k) → F.imaginaryForms.jets}

/-- **Parametrisations of orbits** by sums of a connection and of forms. -/
theorem Perturbation.isOrbitChart_of_isTranslate
    (hreg : ∀ z : P.problem.SolutionSpace K, P.IsRegularPoint k z.field)
    (hC : F.imaginaryForms.IsEmbedded C) (hΘ : IsCompact Θ) (hV : IsOpen V) (hVΘ : V ⊆ Θ)
    (hγ : ∀ s ∈ Θ, F.theory.IsTranslate z ((), j s) ((γ s).parameter, (γ s).field))
    (hj : ∀ s ∈ Θ, ContDiffAt ℝ 1 j s)
    (hinj : ∀ s ∈ Θ, ∀ t ∈ Θ, (∃ g : F.boundedGaugeGroup, g • γ s = γ t) → s = t)
    (hnear : ∀ s ∈ V, ∀ᶠ y in 𝓝 (γ s), ∃ u ∈ Θ, ∃ g : F.boundedGaugeGroup, g • γ u = y)
    (hd : ∀ s ∈ V, (innerCoordinates (P.frameValue k (γ s).field) ∘L F.imaginaryForms.jetValue ∘L
      fderiv ℝ j s).det ≠ 0) :
    IsOrbitChart F.boundedGaugeGroup edist (Problem.coordinates k) V γ := by
  have hlip := Perturbation.locallyLipschitzOn hC hγ hj
  have h1 (s) (hs : s ∈ V) := Perturbation.hasFDerivAt_coordinates hV hC
    (fun s hs => hγ s (hVΘ hs)) hs ((hj s (hVΘ hs)).differentiableAt one_ne_zero)
  refine ⟨hV, hlip.continuousOn.mono hVΘ, fun s hs t ht => hinj s (hVΘ hs) t (hVΘ ht),
    fun s hs N hN => eventually_exists_smul_eq hΘ hlip.continuousOn hinj (hVΘ hs) (hnear s hs) hN,
    fun s hs => ?_, fun s hs => ?_, ?_⟩
  · obtain ⟨B, S, hS, hB⟩ := hlip.mono hVΘ hs
    rw [hV.nhdsWithin_eq hs] at hS
    exact ⟨B, Filter.mem_of_superset hS fun u hu => hB hu (mem_of_mem_nhds hS)⟩
  · exact ⟨_, by
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ (hd s hs)]
      exact h1 s hs⟩
  · refine Perturbation.continuousOn_orbitDensity hreg hC (hlip.continuousOn.mono hVΘ)
      (d := fun s => F.imaginaryForms.jetValue ∘L fderiv ℝ j s) (fun s hs => ?_) fun s hs v =>
        DFunLike.congr_fun (h1 s hs).fderiv v
    exact (continuousAt_const.clm_comp
      ((hj s (hVΘ hs)).continuousAt_fderiv one_ne_zero)).continuousWithinAt

end FurtherProofs.InstantonKnot
