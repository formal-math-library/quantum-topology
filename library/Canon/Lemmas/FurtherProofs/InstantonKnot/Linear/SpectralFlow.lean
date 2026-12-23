/-
The spectral flow over a closed slice in terms of operators on smooth sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SliceFlow
import Canon.Lemmas.SpectralFlow.EigenspaceMap
import Canon.Lemmas.SpectralFlow.RegularFamily
import Canon.Lemmas.SpectralFlow.RegularScale.Solve

/-!
# The spectral flow of operators on smooth sections

The flow over a closed slice is that of operators on spaces of square-integrable sections.  These
have the eigenvectors of the operators on smooth sections, so the flow is the spectral flow of
the operators on smooth sections.

## Main results

* `SpectralFlow.SolvableOperator.eigenspace_toPMap_eq_map`: the eigenvectors of an extension.
* `FurtherProofs.InstantonKnot.IsSliceFlow.isSpectralFlow`: the flow over a closed slice.
-/

open Module Filter Topology Set
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

variable {X 𝓗 S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup 𝓗]
  [InnerProductSpace ℝ 𝓗] [NormedAddCommGroup S] [InnerProductSpace ℝ S] {j T : X →L[ℝ] 𝓗}
  {t : S →ₗᵢ[ℝ] 𝓗} {c : S → X} {D : End ℝ S}

/-- **The eigenvectors** of an operator which is a solvable operator on a dense subspace lie in this
subspace. -/
theorem SolvableOperator.eigenspace_toPMap_eq_map (hD : SolvableOperator D)
    (hT : CompactResolvent j T) (ht : DenseRange t) (hc : ∀ u, j (c u) = t u)
    (hTD : ∀ u, T (c u) = t (D u)) (μ : ℝ) :
    eigenspace (CompactResolvent.toPMap j T) μ =
      (eigenspace (D.toPMap ⊤) μ).map t.toLinearMap := by
  rw [CompactResolvent.eigenspace_toPMap hT.injective]
  ext h
  constructor
  · rintro ⟨a, ha, rfl⟩
    have ha : T a = μ • j a := sub_eq_zero.1 ha
    have hfin := hD.finiteDimensional_ker_sub μ
    set N := LinearMap.ker (D - μ • LinearMap.id)
    set N' := N.map t.toLinearMap
    obtain ⟨p, ⟨u, hu, rfl⟩, q, hq, hpq⟩ := N'.exists_add_mem_mem_orthogonal (j a)
    refine ⟨u, mem_eigenspace_toPMap_iff.2 (mem_ker_sub_smul_iff.1 hu), ?_⟩
    suffices q = 0 by
      rw [ContinuousLinearMap.coe_coe, hpq, this, add_zero]
    refine ht.eq_zero_of_inner_left ℝ fun f => ?_
    obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := N.exists_add_mem_mem_orthogonal f
    obtain ⟨v, hv, -⟩ := hD.exists_apply_sub_eq μ fun z hz =>
      (real_inner_comm _ _).trans (hf₂ z (mem_ker_sub_smul_iff.2 hz))
    have h1 : ⟪q, t f₁⟫ = 0 := (real_inner_comm _ _).trans (hq _ ⟨f₁, hf₁, rfl⟩)
    have h2 : ⟪t u, t f₂⟫ = 0 := (t.inner_map_map _ _).trans (hf₂ u hu)
    have h3 : t f₂ = T (c v) - μ • j (c v) := by rw [← hv, map_sub, map_smul, hTD, hc]
    have h4 : ⟪j a, t f₂⟫ = 0 := by
      rw [h3, inner_sub_right, ← hT.symm, ha, real_inner_smul_left, real_inner_smul_right, sub_self]
    rw [map_add, inner_add_right, h1, zero_add, ← h4, hpq, inner_add_left]
    exact (congrArg (· + _) h2).trans (zero_add _) |>.symm
  · rintro ⟨u, hu, rfl⟩
    refine ⟨c u, sub_eq_zero.2 ?_, hc u⟩
    show T (c u) = μ • j (c u)
    rw [hTD, hc, mem_eigenspace_toPMap_iff.1 hu, map_smul]

end SpectralFlow

namespace FurtherProofs.InstantonKnot

open scoped Manifold ContDiff
open Manifold MeasureTheory AffineMap SpectralFlow
open SpectralFlow.CompactResolvent
open FarTopology.InstantonClosed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V} {D D' : End ℝ (SmoothSection F)} {m : ℤ}

/-- **The flow over a closed slice** is the spectral flow of the operators between its ends. -/
theorem IsSliceFlow.isSpectralFlow (hβ : IsParallelSymbol F F β) (hβ' : PropertyP.IsDiracSymbol β)
    (hβs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫) (hD : D.IsSymmetric) (hD' : D'.IsSymmetric)
    (hs : ∀ s : ℝ, SolvableOperator ((1 - s) • D + s • D')) (h : IsSliceFlow β D D' m) :
    IsSpectralFlow (fun s : ℝ => ((1 - s) • D + s • D').toPMap ⊤) 0 1 m := by
  obtain ⟨K, K', hK, hK', rfl⟩ := h
  have hF := hβ.compactResolvent hβ' hβs (B := 0) fun f g => by simp
  have hK₀ := hK.mem_symmOps hF hD
  have hK₁ := hK'.mem_symmOps hF hD'
  have hline (s : ℝ) : lineMap K K' s ∈ symmOps (Lp V 2 T.volume) := fun v w => by
    simp only [lineMap_apply_module', _root_.add_apply, _root_.smul_apply, _root_.sub_apply,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      inner_sub_right, hK₀ v w, hK₁ v w]
  have hjet (s : ℝ) (u : SmoothSection F) :
      perturbed F.jetValue (F.diracOperator β 0) (lineMap K K' s) u.jet =
        SmoothSection.toLp F (((1 - s) • D + s • D') u) := by
    have h1 := hK.perturbed_jet u
    have h2 := hK'.perturbed_jet u
    rw [perturbed_apply] at h1 h2 ⊢
    simp only [lineMap_apply_module', _root_.add_apply, _root_.smul_apply, _root_.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, ← h1, ← h2]
    module
  have heig (s μ : ℝ) := (hs s).eigenspace_toPMap_eq_map (compactResolvent_perturbed hF (hline s))
    (SmoothSection.denseRange_toLp (F := F)) SmoothSection.jetValue_jet (hjet s) μ
  have hbound (v : SmoothSection F) : ‖(D' - D) v‖ ≤ ‖K' - K‖ * ‖v‖ := by
    have h1 := hK.perturbed_jet v
    have h2 := hK'.perturbed_jet v
    rw [perturbed_apply, SmoothSection.jetValue_jet] at h1 h2
    have h3 : SmoothSection.toLp F ((D' - D) v) = (K' - K) (SmoothSection.toLp F v) := by
      rw [LinearMap.sub_apply, map_sub, ← h1, ← h2, _root_.sub_apply, add_sub_add_left_eq_sub]
    rw [← (SmoothSection.toLp F).norm_map, h3, ← (SmoothSection.toLp F).norm_map v]
    exact (K' - K).le_opNorm _
  have hcont (t : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in 𝓝[Icc 0 1] t, ∀ v : SmoothSection F,
      ‖((1 - s) • D + s • D') v - ((1 - t) • D + t • D') v‖ ≤
        ε * (‖v‖ + ‖((1 - t) • D + t • D') v‖) := by
    have h1 : Tendsto (fun s => |s - t| * ‖K' - K‖) (𝓝[Icc 0 1] t) (𝓝 0) := by
      have h2 : ContinuousAt (fun s => |s - t| * ‖K' - K‖) t := by fun_prop
      simpa using h2.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [h1.eventually_lt_const hε] with s hs v
    have h2 : ((1 - s) • D + s • D') v - ((1 - t) • D + t • D') v = (s - t) • (D' - D) v := by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply]
      module
    rw [h2, norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hbound v) (abs_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul hs.le (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _) hε.le
  obtain ⟨n, hn⟩ := exists_isSpectralFlow_of_regularOperator
    (T := fun s : ℝ => (1 - s) • D + s • D')
    (D := fun s : ℝ => ((1 - s) • D + s • D').toPMap ⊤) zero_le_one LinearMap.id
    Function.injective_id (fun _ _ _ => (Submodule.map_id _).symm)
    (fun s _ => (hs s).toRegularOperator) fun t _ ε hε => hcont t hε
  have h1 := hn.of_eigenspace_eq_map_injective _ (SmoothSection.toLp F).injective heig
  have h2 := isSpectralFlow_segmentFlow (S := perturbed F.jetValue (F.diracOperator β 0))
    convex_symmOps (continuous_perturbed _ _).continuousOn
    (fun p hp => compactResolvent_perturbed hF hp) hK₀ hK₁
  rwa [h1.unique h2] at hn

end FurtherProofs.InstantonKnot
