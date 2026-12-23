/-
The order and the symbols of the parts of the corrected series.
-/
import Canon.Lemmas.Jacobi.Invariance.Isotopy
import Canon.Lemmas.Jacobi.Universality.ChordDiagram
import Canon.Lemmas.Jacobi.Universality.Model
import Canon.Lemmas.Jacobi.Universality.Namings
import Canon.Lemmas.Jacobi.Universality.Resolution
import Canon.Lemmas.Jacobi.Universality.Series
import Canon.Lemmas.Jacobi.Universality.Triangular

/-!
# The order and the symbols of the parts of the corrected series

Every singular knot has positive resolutions by pushed curves with bounds that are uniform in
their radius.  With the uniform bounds on the integrals, the alternating sums of the part of degree
`n` tend to zero beyond `n` double points; with the limits for chord diagrams, the limit at `n`
double points is the class of the chord diagram modulo the one-term relation.

## Main results

* `Jacobi.Universality.isVassilievOfOrderLE_component`
* `Jacobi.Universality.isSymbol_oneTermPart`
-/

open Knot Filter Set
open scoped Manifold Topology

noncomputable section

namespace Jacobi.Universality

variable {k : ℕ}

/-- A singular knot has positive resolutions isotopic to curves with uniform bounds. -/
theorem exists_resolutions
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k) :
    ∃ (g : ℝ → (Fin k → Bool) → ℝ → Space) (η C r₀ : ℝ) (P : Finset ℝ) (a : Fin k → ℝ)
      (p : Fin k → Space), 0 < r₀ ∧
      (∀ r ∈ Ioo 0 r₀, ResolutionBounds (g r) P a p r η C) ∧
      ∀ r ∈ Ioo 0 r₀, ∃ T : (Fin k → Bool) →
        Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
          K.IsPositiveResolution T ∧ ∀ ε, ∃ L, (T ε).IsotopicB L ∧ L 0 = g r ε := by
  obtain ⟨e, μ, η, C, r₀, -, hr₀, -, -, h⟩ := exists_model K
  refine ⟨fun r ε => pushCurve (K 0) e (fun j => (K.branch j true).2) μ r fun j =>
      decide (ε j = decide (0 < tripleProduct (deriv (K 0) (K.branch j true).2)
        (deriv (K 0) (K.branch j false).2) e)), η, C, r₀,
    centres (fun j => (K.branch j true).2) fun j => (K.branch j false).2,
    fun j => (K.branch j true).2, fun j => K 0 (K.branch j true).2, hr₀, fun r hr => ?_,
    fun r hr => (h r hr).2.2.2⟩
  have h' : ResolutionBounds (pushCurve (K 0) e (fun j => (K.branch j true).2) μ r)
      (centres (fun j => (K.branch j true).2) fun j => (K.branch j false).2)
      (fun j => (K.branch j true).2) (fun j => K 0 (K.branch j true).2) r η C :=
    ⟨isLocal_pushCurve _ _ _ _ hr.1, fun σ => ((h r hr).1 σ).1, fun σ => ((h r hr).1 σ).2.1,
      fun σ => ((h r hr).1 σ).2.2⟩
  exact h'.comp_flip _

/-- The corrected series takes one value on isotopic knots. -/
theorem anomalyCorrectedSeries_congr
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : L.IsotopicB L') : anomalyCorrectedSeries ℝ L = anomalyCorrectedSeries ℝ L' :=
  Invariance.correctByAnomaly_eq_of_flow (Invariance.knotConfigurationSeries_eq_exp_mul h)

/-- **The part of degree `n` of the corrected series has order at most `n`.** -/
theorem isVassilievOfOrderLE_component
    (hUB : ∀ {t s : ℕ} (D : Diagram (Fin t) (Fin s)), D.IsLoopFree → D.IsLegLinked →
      UniformBounds D) (n : ℕ) :
    Link.IsVassilievOfOrderLE n
      fun K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 =>
        GradedCompletion.component circleDegree n (anomalyCorrectedSeries ℝ K) := by
  refine isVassilievOfOrderLE_of_tendsto
    (F := fun γ => GradedCompletion.component circleDegree n (correctedCurveSeries γ))
    (fun L L' h => by simp only [anomalyCorrectedSeries_congr h]) (fun L => rfl)
    fun m K hm => ?_
  obtain ⟨g, η, C, r₀, P, a, p, hr₀, hg, hT⟩ := exists_resolutions K
  exact ⟨g, r₀, hr₀, hT, fun φ => tendsto_altSum_component hm hUB hr₀ le_rfl hg φ⟩

/-- **At `n` double points the part of degree `n` modulo the one-term relation is the class of
the chord diagram**, given the limits of the integrals of chord diagrams. -/
theorem isSymbol_oneTermPart
    (hUB : ∀ {t s : ℕ} (D : Diagram (Fin t) (Fin s)), D.IsLoopFree → D.IsLegLinked →
      UniformBounds D)
    (hchord : ∀ (n : ℕ)
      (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 n),
      ∃ (g : ℝ → (Fin n → Bool) → ℝ → Space) (η C r₀ : ℝ) (P : Finset ℝ) (a : Fin n → ℝ)
        (p : Fin n → Space), 0 < r₀ ∧
        (∀ r ∈ Ioo 0 r₀, ResolutionBounds (g r) P a p r η C) ∧
        (∀ r ∈ Ioo 0 r₀, ∃ T : (Fin n → Bool) →
          Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
            K.IsPositiveResolution T ∧ ∀ ε, ∃ L, (T ε).IsotopicB L ∧ L 0 = g r ε) ∧
        ∀ D : Diagram (Fin 0) (Fin (2 * n)), D.IsLoopFree →
          Tendsto (fun r => altSum fun ε => D.knotConfigurationIntegral (g r ε)) (𝓝[>] 0)
            (𝓝 (namingCount (branchParam K) D : ℝ)))
    (n : ℕ) :
    Vassiliev.IsSymbol n (fun K => oneTermPart ℝ n (anomalyCorrectedSeries ℝ K))
      (oneTermChordClass ℝ n) := by
  refine isSymbol_of_tendsto (F := fun γ => oneTermPart ℝ n (correctedCurveSeries γ))
    (isVassilievOfOrderLE_oneTermPart (isVassilievOfOrderLE_component hUB n)) (fun L => rfl)
    fun K hK => ?_
  obtain ⟨g, η, C, r₀, P, a, p, hr₀, hg, hT, hN⟩ := hchord n K
  refine ⟨g, r₀, hr₀, hT, fun ψ => ?_⟩
  have hmem : ∀ D : Diagram (Fin 0) (Fin (2 * n)), D.closedClass ℝ ∈ circleDegree n :=
    fun D => D.closedClass_mem_degreePart ℝ (by omega)
  have hsum := mk_sum_namingCount_smul_closedClass K hK
    (Submodule.sum_mem _ fun D _ => Submodule.smul_mem _ _ (hmem D))
  refine (tendsto_altSum_oneTermPart hUB hr₀ le_rfl hg hN ψ).trans (le_of_eq (congrArg 𝓝 ?_))
  rw [← hsum]
  calc _ = ψ (ClosedSpace.FIQuotient.mk ℝ n (∑ D ∈ Invariance.loopFree 0 (2 * n),
        (((Diagram.circleNamingCount 0 (2 * n) : ℕ) : ℝ)⁻¹ * (namingCount (branchParam K) D : ℝ)) •
          (⟨D.closedClass ℝ, hmem D⟩ : circleDegree n))) := by
        simp only [map_sum, map_smul, smul_eq_mul]
    _ = _ := by
        congr 2
        exact Subtype.ext (by simp)

end Jacobi.Universality
