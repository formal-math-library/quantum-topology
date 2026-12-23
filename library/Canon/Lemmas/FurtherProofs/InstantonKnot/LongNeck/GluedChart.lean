/-
Parametrisations of the solutions on long necks near pairs of solutions on the halves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.RegularEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NearPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Volume

/-!
# Parametrisations of solutions on long necks

The solutions on both halves of a long neck have parameters.  On longer and longer necks the
solutions near the pairs of these have the pairs of parameters.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.IsGluedChart`: parametrisations of this kind.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.IsGluedChart.eventually_mem_nearPair`: the solutions near
  a pair with small parameters have parameters.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Filter MeasureTheory Metric
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {P' : Perturbation F'} {P'' : Perturbation F''} {P : ∀ i, Perturbation (F i)}
  {K' : Set (Unit × (L → FormSpace))} {K'' : Set (Unit × (R → FormSpace))}
  {K : ∀ i, Set (Unit × (M i → FormSpace))} [∀ i, (P i).problem.IsInvariant (K i)] {k' k'' : ℕ}

/-- On longer and longer necks the solutions `γ i` parametrise, by a closed ball of radius `ρ`,
those near the pairs of the solutions `γ' s` and `γ'' t` on the halves.  The densities `g i` of the
volume tend to the products of those on the halves. -/
structure IsGluedChart (l : Filter ι) (X : ∀ i, LongNeck T' s T'' s' (T i) (r i))
    (γ' : EuclideanSpace ℝ (Fin k') → P'.problem.SolutionSpace K')
    (γ'' : EuclideanSpace ℝ (Fin k'') → P''.problem.SolutionSpace K'') (ρ : ℝ)
    (γ : ∀ i, EuclideanSpace ℝ (Fin k') × EuclideanSpace ℝ (Fin k'') →
      (P i).problem.SolutionSpace (K i))
    (g : ι → EuclideanSpace ℝ (Fin k') × EuclideanSpace ℝ (Fin k'') → ℝ) : Prop where
  isDensityChart : ∀ᶠ i in l, IsDensityChart ((P i).problem.volume (K i) (k' + k'')) volume
    (closedBall 0 ρ) (fun p => OrbitSpace.mk (γ i p)) (g i)
  tendsto_density : ∀ p ∈ closedBall 0 ρ, Tendsto (fun q => g q.1 q.2) (l ×ˢ 𝓝 p)
    (𝓝 (orbitDensity (Problem.coordinates k') γ' p.1 *
      orbitDensity (Problem.coordinates k'') γ'' p.2))
  tendsto : ∀ p ∈ closedBall 0 ρ, Tendsto
    (fun q => (⟨q.1, (γ q.1 q.2).field⟩ : Σ i, M i → FormSpace)) (l ×ˢ 𝓝 p)
      (nearPair l F X ((γ' p.1).field, (γ'' p.2).field))
  eventually_exists : ∀ᶠ A in nearPair l F X ((γ' 0).field, (γ'' 0).field),
    ((), A.2) ∈ (P A.1).problem.solutions (K A.1) →
      ∃ p ∈ closedBall 0 ρ, (F A.1).IsGaugeEquivalent (γ A.1 p).field A.2

variable [∀ i, SigmaCompactSpace (M i)] {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {γ' : EuclideanSpace ℝ (Fin k') → P'.problem.SolutionSpace K'}
  {γ'' : EuclideanSpace ℝ (Fin k'') → P''.problem.SolutionSpace K''} {ρ : ℝ}
  {γ : ∀ i, EuclideanSpace ℝ (Fin k') × EuclideanSpace ℝ (Fin k'') →
    (P i).problem.SolutionSpace (K i)}
  {g : ι → EuclideanSpace ℝ (Fin k') × EuclideanSpace ℝ (Fin k'') → ℝ}

/-- **The solutions near a pair** with small parameters have parameters. -/
theorem IsGluedChart.eventually_mem_nearPair (h : IsGluedChart l X γ' γ'' ρ γ g) (hρ : 0 < ρ)
    (hF' : ∀ i, F'.IsIdentification (F i).toMetricBundle (X i).left)
    (hF'' : ∀ i, F''.IsIdentification (F i).toMetricBundle (X i).right) :
    ∀ᶠ p : EuclideanSpace ℝ (Fin k') × EuclideanSpace ℝ (Fin k'') in 𝓝 0,
      ∀ᶠ A in nearPair l F X ((γ' p.1).field, (γ'' p.2).field),
        ((), A.2) ∈ (P A.1).problem.solutions (K A.1) →
          ∃ q ∈ closedBall 0 ρ, (F A.1).IsGaugeEquivalent (γ A.1 q).field A.2 := by
  refine LongNeck.eventually_mem_nearPair (φ := fun i p => (γ i p).field)
    (ψ := fun p => ((γ' p.1).field, (γ'' p.2).field)) (fun p i => (X i).isConnection_glue (hF' i)
      (hF'' i) (γ' p.1).isSolution.isField.1 (γ'' p.2).isSolution.isField.1)
    (h.tendsto 0 (mem_closedBall_self hρ.le)) ?_ h.eventually_exists
  filter_upwards [closedBall_mem_nhds 0 hρ] with p hp
  exact (h.tendsto p hp).comp (tendsto_id.prodMk tendsto_const_nhds)

end FurtherProofs.InstantonKnot.LongNeck
