/-
A subsequence of instantons with a limit off finitely many points.
-/
import Canon.Lemmas.Gauge.ChartBridge.DensityConvergence
import Canon.Lemmas.Gauge.Compactness.ConvergentGauges
import Canon.Lemmas.Gauge.Compactness.LimitBundle
import Canon.Lemmas.Gauge.MatrixBundle.EnergyDensity
import Canon.Lemmas.Manifold.DifferentialOperator.FiniteVolume
import Canon.Lemmas.MeasureTheory.DefectMeasure
import Canon.Lemmas.Riemannian.VolumeMeasureNoAtoms
import Mathlib.Geometry.Manifold.Metrizable

/-!
# The limit of a sequence of instantons

Anti-self-dual connections of bounded energy on an `SU(2)`-bundle over a closed four-manifold have
a subsequence whose energy measures converge, with finitely many points of positive mass off which
the connections converge, under isomorphisms of bundles, to an anti-self-dual connection on a
bundle over the whole manifold.

## Main results

* `Gauge.Compactness.exists_limit`: the subsequence, the points, the limit.
-/

open Set Filter Module MeasureTheory
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

noncomputable section

namespace Gauge.Compactness

open Gauge.MatrixBundle Gauge.ChartBridge

universe u w

/-- **The limit of a subsequence.**  The energy measures converge to a measure, charging each of
finitely many points, off which the connections converge under isomorphisms to an anti-self-dual
connection on a bundle over the manifold. -/
theorem exists_limit {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : M => TangentSpace (𝓡 4) x))
    (o : Manifold.Orientation (𝓡 4) M)
    {P : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)} (A : ℕ → P.Connection)
    (hA : ∀ n, (A n).IsAntiSelfDual g o) {C : ℝ}
    (hE : ∀ n, ∫ x, (A n).curvatureDensity g x ∂(Riemannian.volumeMeasure g) ≤ C) :
    ∃ (φ : ℕ → ℕ) (S : Finset M) (μs : ℕ → FiniteMeasure M) (μ : FiniteMeasure M)
      (P' : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (A' : P'.Connection)
      (Φ : ℕ → IsomorphismOn P' P (S : Set M)ᶜ),
      StrictMono φ ∧ (∀ n, (μs n : Measure M) = (Riemannian.volumeMeasure g).withDensity
        fun x => ENNReal.ofReal ((A (φ n)).curvatureDensity g x)) ∧
      Tendsto μs atTop (𝓝 μ) ∧ (∀ s ∈ S, 0 < (μ : Measure M) {s}) ∧ A'.IsAntiSelfDual g o ∧
      IsomorphismOn.ConvergesSmoothly Φ (fun n => A (φ n)) A' := by
  classical
  have := Manifold.metrizableSpace (𝓡 4) M
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  have := Riemannian.volumeMeasure_isFiniteMeasure (M := M) g
  have hcont : ∀ n, Continuous ((A n).curvatureDensity g) :=
    fun n => (A n).continuous_curvatureDensity g
  obtain ⟨φ, S, μs, μ, κ, hκ, U, c, σ, α, hφ, hμs, hμ, hpos, hU, hUc, hcov, hσ, hα, -⟩ :=
    exists_convergent_gauges g o hA (fun n => (hcont n).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hE
  -- the index type in the lowest universe
  let _ := Encodable.ofCountable κ
  let j : Set.range (Encodable.encode (α := κ)) → κ := fun i => i.2.choose
  have hj : ∀ a, ∃ i, j i = a := fun a =>
    ⟨⟨Encodable.encode a, a, rfl⟩, Encodable.encode_injective
      (Exists.choose_spec (p := fun b => Encodable.encode b = Encodable.encode a) ⟨a, rfl⟩)⟩
  have hmem : ∀ {x}, x ∈ (S : Set M)ᶜ → ∃ i, x ∈ U (j i) := fun {x} hx => by
    rw [← hcov] at hx
    obtain ⟨a, ha⟩ := mem_iUnion.1 hx
    obtain ⟨i, rfl⟩ := hj a
    exact ⟨i, ha⟩
  have hUS : ∀ i, ∀ x ∈ U (j i), x ∉ S := fun i x hx h =>
    (hcov ▸ mem_iUnion.2 ⟨j i, hx⟩ : x ∈ (S : Set M)ᶜ) h
  -- the limit density
  let F : ∀ i : Set.range (Encodable.encode (α := κ)), (x : M) →
      TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ := fun i =>
    Manifold.extDeriv (𝓡 4) (limitForm (𝓡 4) (c (j i)) (α (j i))) + Manifold.wedgeOne (𝓡 4)
      (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)) (limitForm (𝓡 4) (c (j i)) (α (j i)))
      (limitForm (𝓡 4) (c (j i)) (α (j i)))
  have hlim : ∀ i, TendstoLocallyUniformlyOn (fun n => (A (φ n)).curvatureDensity g)
      (fun x => formDensity g x (F i x)) atTop (U (j i)) := fun i =>
    tendstoLocallyUniformlyOn_curvatureDensity (hU _) (hUc _) (hσ _) (hα _)
  let d : M → ℝ := fun x =>
    if h : ∃ i, x ∈ U (j i) then formDensity g x (F h.choose x) else 0
  have hd : ∀ i, ∀ x ∈ U (j i), d x = formDensity g x (F i x) := fun i x hx => by
    have h : ∃ i, x ∈ U (j i) := ⟨i, hx⟩
    simp only [d, dif_pos h]
    exact tendsto_nhds_unique ((hlim _).tendsto_at h.choose_spec) ((hlim i).tendsto_at hx)
  have hdlim : TendstoLocallyUniformlyOn (fun n => (A (φ n)).curvatureDensity g) d atTop
      (S : Set M)ᶜ := by
    refine (tendstoLocallyUniformlyOn_iUnion (fun i => hU (j i)) fun i =>
      (hlim i).congr_right fun x hx => (hd i x hx).symm).mono fun x hx => ?_
    exact mem_iUnion.2 (hmem hx)
  have hdint : Integrable d (Riemannian.volumeMeasure g) :=
    FiniteMeasure.integrable_of_tendsto_locallyUniformlyOn (fun n => hcont (φ n))
      (fun n x => (A (φ n)).curvatureDensity_nonneg g x) hμs hμ hdlim
      fun s _ => Riemannian.volumeMeasure_singleton (n := 3) s
  obtain ⟨ψ, P', A', Φ, hψ, hA', hconv⟩ := exists_limit_bundle g o (fun i => hU (j i))
    (fun i => hUc (j i)) hUS (fun x hx => hmem hx) (fun i => hσ (j i)) (fun i => hα (j i))
    (fun i x hx => hodgeStar_limitForm_eq_neg (hU _) (hUc _) (hσ _) (hα _)
      (fun n => hA (φ n)) hx)
    hdint hd
  exact ⟨φ ∘ ψ, S, μs ∘ ψ, μ, P', A', Φ, hφ.comp hψ, fun n => hμs (ψ n),
    hμ.comp hψ.tendsto_atTop, hpos, hA', hconv⟩

end Gauge.Compactness

end
