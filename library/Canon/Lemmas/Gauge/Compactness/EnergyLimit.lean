/-
The energy lost at the bubble points of a sequence of instantons.
-/
import Canon.Lemmas.Manifold.DifferentialOperator.FiniteVolume
import Canon.Lemmas.MeasureTheory.QuantisedDefect
import Canon.Lemmas.Riemannian.VolumeMeasureNoAtoms
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.Metrizable

/-!
# The bubble points and their energy

Let energy densities on a closed Riemannian four-manifold, of total `8π² k`, converge locally
uniformly off a finite set, where their measures keep positive mass at each point of the set and
lose only integral multiples of `8π²` there.  Then they tend to the limit density plus `8π²` at
each of `l ≤ k` points, repetitions allowed, and the limit density has total `8π² (k - l)`.

## Main results

* `Gauge.Compactness.exists_bubble_points`: the points and the energies.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace Gauge.Compactness

/-- **The bubble points.**  Densities of total `8π² k` which lose integral multiples of `8π²` at a
finite set tend to their limit plus `8π²` at `l ≤ k` points with range the set, and the limit has
total `8π² (k - l)`. -/
theorem exists_bubble_points {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] [CompactSpace M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : M => TangentSpace (𝓡 4) x))
    {fn : ℕ → M → ℝ} {f : M → ℝ} {S : Finset M} {μs : ℕ → FiniteMeasure M} {μ : FiniteMeasure M}
    (hfn : ∀ n, Continuous (fn n)) (hfn₀ : ∀ n x, 0 ≤ fn n x) (hf₀ : ∀ x, 0 ≤ f x)
    (hμs : ∀ n, (μs n : Measure M) =
      (Riemannian.volumeMeasure g).withDensity fun x => ENNReal.ofReal (fn n x))
    (hμ : Tendsto μs atTop (𝓝 μ)) (hlim : TendstoLocallyUniformlyOn fn f atTop (S : Set M)ᶜ)
    (hpos : ∀ s ∈ S, 0 < (μ : Measure M) {s}) {k : ℤ}
    (hE : ∀ n, ∫ x, fn n x ∂Riemannian.volumeMeasure g = 8 * Real.pi ^ 2 * k)
    (hquant : ∀ s ∈ S, ∃ W ∈ 𝓝 s, ∀ χ : M → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ) ∞ χ → tsupport χ ⊆ W →
      χ =ᶠ[𝓝 s] 1 → ∀ L, Tendsto (fun n => ∫ x, χ x * (fn n x - f x) ∂Riemannian.volumeMeasure g)
        atTop (𝓝 L) → ∃ m : ℤ, L = 8 * Real.pi ^ 2 * m) :
    ∃ (l : ℕ) (p : Fin l → M), range p = S ∧ (l : ℤ) ≤ k ∧
      ∫ x, f x ∂Riemannian.volumeMeasure g = 8 * Real.pi ^ 2 * ((k - l : ℤ) : ℝ) ∧
      ∀ g₀ : M → ℝ, Continuous g₀ →
        Tendsto (fun n => ∫ x, g₀ x * fn n x ∂Riemannian.volumeMeasure g) atTop
          (𝓝 ((∫ x, g₀ x * f x ∂Riemannian.volumeMeasure g) +
            8 * Real.pi ^ 2 * ∑ i, g₀ (p i))) := by
  classical
  have := Manifold.metrizableSpace (𝓡 4) M
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  have := Riemannian.volumeMeasure_isFiniteMeasure (M := M) g
  have h8 : (0 : ℝ) < 8 * Real.pi ^ 2 := by positivity
  obtain ⟨l, p, hp, hlimit⟩ := FiniteMeasure.exists_tuple_tendsto_integral_mul hfn hfn₀ hμs hμ
    hlim (fun s _ => Riemannian.volumeMeasure_singleton (n := 3) s) hpos h8 fun s hs => by
      obtain ⟨W, hW, hq⟩ := hquant s hs
      have hO : interior W ∩ ((S.erase s : Finset M) : Set M)ᶜ ∈ 𝓝 s :=
        (isOpen_interior.inter (Finset.finite_toSet _).isClosed.isOpen_compl).mem_nhds
          ⟨mem_interior_iff_mem_nhds.2 hW, by simp⟩
      obtain ⟨φ, -, hφ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) s).mem_iff.1 hO
      refine ⟨φ, φ.continuous, φ.eq_one, fun t ht hts => ?_, hq φ φ.contMDiff
        (fun x hx => interior_subset (hφ hx).1) φ.eventuallyEq_one⟩
      exact image_eq_zero_of_notMem_tsupport fun h =>
        (hφ h).2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hts, ht⟩))
  have h1 := hlimit (fun _ => 1) continuous_const
  simp only [one_mul, hE, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_one] at h1
  have heq := tendsto_nhds_unique h1 tendsto_const_nhds
  refine ⟨l, p, hp, ?_, ?_, hlimit⟩
  · have h0 : (0 : ℝ) ≤ ∫ x, f x ∂Riemannian.volumeMeasure g := integral_nonneg hf₀
    have : 8 * Real.pi ^ 2 * (l : ℝ) ≤ 8 * Real.pi ^ 2 * (k : ℝ) := by linarith
    exact_mod_cast le_of_mul_le_mul_left this h8
  · push_cast
    linarith

end Gauge.Compactness
