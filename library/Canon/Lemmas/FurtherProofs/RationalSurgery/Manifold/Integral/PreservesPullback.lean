/-
The integral of a form under an orientation-preserving diffeomorphism.
-/
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.PartitionParametrization
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.DifferentialForm.Pullback
import Canon.Manifold.Integral

/-!
# The integral under orientation-preserving diffeomorphisms

An orientation-preserving diffeomorphism `Φ : N → M` of manifolds, the first without boundary,
may change the model: the integral of a smooth form of compact support over `M` is that of its
pull-back over `N`.

## Main results

* `Manifold.integral_pullback_of_preserves_of_isCompact`: forms of compact support.
* `Manifold.integral_pullback_of_preserves`: compact manifolds.
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold

open _root_.Manifold
open FurtherProofs.RationalSurgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [SigmaCompactSpace N]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The integral under an orientation-preserving diffeomorphism, for compact support.**  For a
diffeomorphism `Φ` from a manifold without boundary that preserves the orientations, the integral
of a smooth form of compact support is the integral of its pull-back. -/
theorem integral_pullback_of_preserves_of_isCompact (hI : range I = univ) (Φ : N ≃ₘ^∞⟮I, I'⟯ M)
    {o : Manifold.Orientation I N} {o' : Manifold.Orientation I' M} (hΦ : o.Preserves o' Φ) {k : ℕ}
    {α : (x : M) → TangentSpace I' x [⋀^Fin k]→L[ℝ] F} (hα : IsSmoothForm I' α)
    (hc : IsCompact (closure {x | α x ≠ 0})) :
    Manifold.integral I o (pullback I I' Φ α) = Manifold.integral I' o' α := by
  classical
  by_cases hk : k = finrank ℝ E
  swap
  · rw [Manifold.integral, Manifold.integral, dif_neg hk, dif_neg hk]
  set b := finBasis ℝ E
  set ρ := (chartPartition I N).1.toPartitionOfUnity with hρdef
  have hsub : ρ.IsSubordinate fun c => (extChartAt I c).source := chartPartition_isSubordinate I
  set K : Set M := closure {x | α x ≠ 0}
  have hK : IsCompact (Φ ⁻¹' K) := Φ.toHomeomorph.isCompact_preimage.2 hc
  have hcN : IsCompact (closure {x | pullback I I' Φ α x ≠ 0}) :=
    hK.of_isClosed_subset isClosed_closure
      ((closure_mono (t := Φ ⁻¹' {x | α x ≠ 0}) fun x (hx : pullback I I' Φ α x ≠ 0)
          (h0 : α (Φ x) = 0) => hx (ContinuousAlternatingMap.ext fun v => by
            rw [pullback_apply, h0]; rfl)).trans (Φ.continuous.closure_preimage_subset _))
  have hfin : {c | (support (ρ c) ∩ Φ ⁻¹' K).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact hK
  set S := hfin.toFinset
  have hsum : ∀ x, Φ x ∈ K → ∑ c : S, ρ c x = 1 := fun x hx => by
    rw [Finset.sum_coe_sort S (fun c => ρ c x), ← ρ.sum_eq_one (mem_univ x)]
    exact (finsum_eq_sum_of_support_subset _ fun c hc' =>
      hfin.mem_toFinset.2 ⟨x, hc', hx⟩).symm
  have hd : ∀ c : N, ∀ z ∈ (extChartAt I c).target,
      MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I c).symm z := fun c z hz => by
    have := mdifferentiableWithinAt_extChartAt_symm (I := I) hz
    rwa [hI, mdifferentiableWithinAt_univ] at this
  have hΦd : ∀ x, MDifferentiableAt I I' Φ x := fun x => Φ.mdifferentiable (by simp) x
  have hfΦ : ∀ c : N, ∀ x : M, ρ c (Φ.symm x) ≠ 0 →
      x ∈ (Φ ∘ (extChartAt I c).symm) '' (extChartAt I c).target := fun c x hx => by
    have hs : Φ.symm x ∈ (extChartAt I c).source := hsub c (subset_tsupport _ hx)
    exact ⟨_, (extChartAt I c).map_source hs,
      by rw [comp_apply, (extChartAt I c).left_inv hs, Φ.apply_symm_apply]⟩
  have hfN : ∀ c : N, ∀ x : N, ρ c x ≠ 0 →
      x ∈ (extChartAt I c).symm '' (extChartAt I c).target := fun c x hx => by
    have hs : x ∈ (extChartAt I c).source := hsub c (subset_tsupport _ hx)
    exact ⟨_, (extChartAt I c).map_source hs, (extChartAt I c).left_inv hs⟩
  have hαN : ContinuousInCharts I (pullback I I' Φ α) :=
    (hα.pullback Φ.contMDiff).continuousInCharts I
  rw [Manifold.integral, Manifold.integral, dif_pos hk, dif_pos hk]
  show chartSum I o (pullback I I' Φ α) hk b b.addHaar (fun c => ⇑(ρ c)) id =
    chartSum I' o' α hk b b.addHaar
      (fun c => ⇑((chartPartition I' M).1.toPartitionOfUnity c)) id
  rw [chartSum_eq_finsum_chartIntegral, chartSum_eq_finsum_chartIntegral,
    finsum_chartIntegral_eq_sum_setIntegral_of_support I b.addHaar
      (hasCompactSupport_formDensity I o hcN hk b)
      (isContinuousDensity_formDensity I o hαN hk b) ρ id hsub
      (f := fun (c : S) x => ρ c x) (fun c => (ρ c).continuous)
      (fun x hx => hsum x (subset_closure fun h0 => hx (formDensity_eq_zero I o _ hk b
        (ContinuousAlternatingMap.ext fun v => by rw [pullback_apply, h0]; rfl))))
      (fun c => measurableSet_extChartAt_target I (c : N)) (fun c => hd c)
      (fun c => (extChartAt I (c : N)).symm.injOn) (fun c => hfN c),
    finsum_chartIntegral_eq_sum_setIntegral_of_support I' b.addHaar
      (hasCompactSupport_formDensity I' o' hc hk b)
      (isContinuousDensity_formDensity I' o' (hα.continuousInCharts I') hk b)
      (chartPartition I' M).1.toPartitionOfUnity id (chartPartition_isSubordinate I')
      (f := fun (c : S) x => ρ c (Φ.symm x))
      (fun c => (ρ c).continuous.comp Φ.symm.continuous)
      (fun x hx => hsum _ (by
        rw [Φ.apply_symm_apply]
        exact subset_closure fun h0 => hx (formDensity_eq_zero I' o' α hk b h0)))
      (fun c => measurableSet_extChartAt_target I (c : N))
      (fun c z hz => (hΦd _).comp z (hd c z hz))
      (fun c => Φ.injective.comp_injOn (extChartAt I (c : N)).symm.injOn) (fun c => hfΦ c)]
  refine Finset.sum_congr rfl fun c _ =>
    setIntegral_congr_fun (measurableSet_extChartAt_target I _) fun z hz => ?_
  simp only [comp_apply, Φ.symm_apply_apply, mul_smul]
  congr 1
  set y := (extChartAt I (c : N)).symm z
  set L : E →ₗ[ℝ] E :=
    ((show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) I (extChartAt I (c : N)).symm z) : E →ₗ[ℝ] E)
  set L' : E →ₗ[ℝ] E :=
    ((show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) I' (Φ ∘ (extChartAt I (c : N)).symm) z) : E →ₗ[ℝ] E)
  show |LinearMap.det L| • formDensity I o (pullback I I' Φ α) hk b y =
    |LinearMap.det L'| • formDensity I' o' α hk b (Φ y)
  rw [← frameSign_smul_apply_comp, ← frameSign_smul_apply_comp]
  have hL : ∀ v, L' v = mfderiv I I' Φ y (L v) := fun v => by
    have := mfderiv_comp z (hΦd y) (hd c z hz)
    exact congrArg (fun T => T v) this
  obtain ⟨A, hA, hAo⟩ := hΦ y
  congr 1
  · refine (frameSign_map A (o.toFun y) fun i => L (b i)).symm.trans ?_
    refine congrArg₂ frameSign ?_ (funext fun i => (hA _).trans (hL _).symm)
    have key : ∀ {m : ℕ} (hm : m = m) (e : _root_.Orientation ℝ (TangentSpace I' (Φ y)) (Fin m)),
        _root_.Orientation.reindex ℝ _ (finCongr hm) e = e := fun hm e => by simp
    exact (key _ _).symm.trans hAo
  · exact congrArg (α (Φ y)) (funext fun i => (hL _).symm)

/-- **The integral under an orientation-preserving diffeomorphism.**  For a diffeomorphism `Φ`
from a compact manifold without boundary that preserves the orientations, the integral of a
smooth form is the integral of its pull-back. -/
theorem integral_pullback_of_preserves {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [T2Space N] [CompactSpace N] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M] [CompactSpace M] (hI : range I = univ)
    (Φ : N ≃ₘ^∞⟮I, I'⟯ M) {o : Manifold.Orientation I N} {o' : Manifold.Orientation I' M} (hΦ :
        o.Preserves o' Φ)
    {k : ℕ} {α : (x : M) → TangentSpace I' x [⋀^Fin k]→L[ℝ] F} (hα : IsSmoothForm I' α) :
    Manifold.integral I o (pullback I I' Φ α) = Manifold.integral I' o' α :=
  integral_pullback_of_preserves_of_isCompact hI Φ hΦ hα isClosed_closure.isCompact

end FurtherProofs.RationalSurgery.Manifold

end
