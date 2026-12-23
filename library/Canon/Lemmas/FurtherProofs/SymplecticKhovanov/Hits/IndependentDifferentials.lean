/-
Independent differentials of holomorphic functions are an open condition.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeBasic
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.DerivComparison
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Residues

/-!
# Independent differentials

The points at which the differentials of finitely many functions are independent on a field of
directions are an open subset, if the charts preserve the directions.

## Main results

* `SeidelSmith.isOpen_setOf_forall_exists_derivAt`
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis.Orientation

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- **Independent differentials are an open condition.**  The points at which the functions `f i`
have all possible derivatives along the directions `W` are an open subset. -/
theorem isOpen_setOf_forall_exists_derivAt {κ : Type*} [Finite κ] {f : κ → X → ℂ} {N : Set X}
    (hN : IsOpen N) (hf : ∀ i, IsHolomorphicFunction (complexStructurePath (d := d) X) N (f i))
    {W : Submodule ℂ (Fin d → ℂ)}
    (hW : ∀ x₀ x : X, x ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).source → ∀ v,
      chartDeriv (d := d) x₀ x v ∈ W ↔ v ∈ W) :
    IsOpen {x ∈ N | ∀ b : κ → ℂ, ∃ e ∈ W, ∀ i, derivAt (E := Fin d → ℂ) (f i) x e = b i} := by
  cases nonempty_fintype κ
  refine isOpen_iff_mem_nhds.2 fun x₀ hx₀ => ?_
  set φ := chartAt (Fin d → ℂ) x₀
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ X := IsManifold.chart_mem_maximalAtlas x₀
  have hx₀' : x₀ ∈ φ.source := mem_chart_source _ x₀
  -- the derivatives in the chart
  let L : X → (Fin d → ℂ) →L[ℝ] (κ → ℂ) := fun x =>
    ContinuousLinearMap.pi fun i => fderiv ℝ (f i ∘ φ.symm) (φ x)
  have hL : ContinuousAt L x₀ :=
    (ContinuousLinearMap.piEquivL ℝ (Fin d → ℂ) fun _ : κ => ℂ).continuous.continuousAt.comp
      (continuousAt_pi.2 fun i => continuousAt_fderiv_chart hN (hf i).contMDiffOn hφ hx₀' hx₀.1)
  have h1 {x : X} (hx : x ∈ φ.source) (hxN : x ∈ N) (v : Fin d → ℂ) (i : κ) :
      derivAt (E := Fin d → ℂ) (f i) x v = L x (chartDeriv (d := d) x₀ x v) i :=
    derivAt_eq_chart hN (hf i).contMDiffOn hφ hx hxN v
  -- a right inverse
  let ℓ := (L x₀).toLinearMap ∘ₗ (W.restrictScalars ℝ).subtype
  have hℓ : Function.Surjective ℓ := fun b => by
    obtain ⟨e, he, hb⟩ := hx₀.2 b
    have hx : x₀ ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).source := mem_extChartAt_source x₀
    exact ⟨⟨chartDeriv (d := d) x₀ x₀ e, (hW x₀ x₀ hx e).2 he⟩,
      funext fun i => (h1 hx₀' hx₀.1 e i).symm.trans (hb i)⟩
  obtain ⟨r, hr⟩ := ℓ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hℓ)
  let R : (κ → ℂ) →L[ℝ] (Fin d → ℂ) :=
    ((W.restrictScalars ℝ).subtype ∘ₗ r).toContinuousLinearMap
  have hR : (L x₀).comp R = 1 := ContinuousLinearMap.ext fun b => LinearMap.congr_fun hr b
  have h2 : ∀ᶠ x in 𝓝 x₀, IsUnit ((L x).comp R) :=
    (hL.clm_comp continuousAt_const).eventually_mem (Units.isOpen.mem_nhds (by
      change IsUnit ((L x₀).comp R)
      rw [hR]
      exact isUnit_one))
  filter_upwards [h2, φ.open_source.mem_nhds hx₀', hN.mem_nhds hx₀.1] with x hxR hx hxN
  refine ⟨hxN, fun b => ?_⟩
  have hx' : x ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).source := by rwa [extChartAt_source]
  obtain ⟨c, hc⟩ := (ContinuousLinearMap.isUnit_iff_bijective.1 hxR).2 b
  obtain ⟨e, he⟩ := (ContinuousLinearMap.isUnit_iff_bijective.1 (isUnit_chartDeriv hx')).2 (R c)
  refine ⟨e, (hW x₀ x hx' e).1 (he ▸ (r c).2), fun i => ?_⟩
  rw [h1 hx hxN, he, ← hc]
  rfl

end SeidelSmith
