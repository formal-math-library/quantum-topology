/-
Unique continuation from slices for the cokernels of operators of Dirac type.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Cokernel

/-!
# Unique continuation from slices

Consider an operator of Dirac type with terms on the slices of some products.  A square integrable
section orthogonal to its range is zero on each connected set which meets a product where it
vanishes on some slices.  Indeed the terms may be removed from these slices.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.IsSliced.ae_eq_zero_of_mem`.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (IsDiracSymbol IsExhaustion coeFn_lpSmul inner_lpSmul lpSmul)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {n : ℕ}
  {T : MetricFrame I M n} {κ : Type*}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W} {Y : M → V →L[ℝ] W}
  {S : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume} {Ω : Set M} {t : κ → M → ℝ} {N : κ → Set M}
  {J : κ → Set ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- The open set may be enlarged by slices. -/
private theorem MetricFrame.IsProductSystem.union (hP : T.IsProductSystem Ω t N J) (k : κ)
    {O : Set ℝ} (hO : IsOpen O) : T.IsProductSystem (Ω ∪ N k ∩ t k ⁻¹' O) t N J where
  isOpen := hP.isOpen.union ((hP.isProduct k).contMDiffOn.continuousOn.isOpen_inter_preimage
    (hP.isProduct k).isOpen hO)
  isProduct := hP.isProduct
  mem_or_exists_mem x := (hP.mem_or_exists_mem x).imp_left .inl
  eq_of_mem := hP.eq_of_mem
  exists_inter_eq l := by
    obtain ⟨O', hO', h⟩ := hP.exists_inter_eq l
    rw [inter_union_distrib_left, h]
    by_cases hl : l = k
    · subst hl
      exact ⟨O' ∪ O, hO'.union hO, by rw [← inter_assoc, inter_self, preimage_union,
        inter_union_distrib_left]⟩
    · refine ⟨O', hO', union_eq_left.2 fun x hx => absurd (hP.eq_of_mem _ _ x hx.1 hx.2.1) hl⟩
  isPreconnected := hP.isPreconnected

/-- **Unique continuation from some slices** for sections orthogonal to the range. -/
theorem MetricBundle.IsSliced.ae_eq_zero_of_mem [NeZero n] (hS : F.IsSliced Ω t N S)
    (hP : T.IsProductSystem Ω t N J) (h : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ)
    {τ : M → ℝ} (hτ : IsExhaustion T.frame τ) {R : ℝ} (hR : F'.IsCurvatureBound R)
    (hY : MemLp Y ∞ T.volume) {p : Lp W 2 T.volume}
    (hp : ∀ K, ⟪p, F.diracOperator γ (fieldMulL T.volume Y hY + S) K⟫ = 0)
    (hY' : ∀ u, F.IsSmooth u → F'.IsSmooth fun x => Y x (u x)) {C : Set M} (hC : IsPreconnected C)
    {k : κ} (hk : (C ∩ N k).Nonempty) {O : Set ℝ} (hO : IsOpen O) {x₀ : M} (hx₀ : x₀ ∈ N k)
    (hx₀O : t k x₀ ∈ O) (h0 : ∀ᵐ x ∂T.volume, x ∈ N k → t k x ∈ O → p x = 0) :
    ∀ᵐ x ∂T.volume, x ∈ C → p x = 0 := by
  have hPk := hP.isProduct k
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hPk.isOpen_times.inter hO).mem_nhds ⟨hPk.mapsTo hx₀, hx₀O⟩)
  let χ : ContDiffBump (t k x₀) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  obtain ⟨h1, h2, h3⟩ := hPk.contMDiff_indicator χ.contDiff χ.hasCompactSupport
    (χ.tsupport_eq.trans_subset (hrO.trans inter_subset_left))
  have hθ := isBoundedCutoff_of_hasCompactSupport T h1 h2
  set θ := (N k).indicator fun x => χ (t k x)
  set U := N k ∩ t k ⁻¹' Metric.ball (t k x₀) (r / 2)
  have hU : IsOpen U :=
    hPk.contMDiffOn.continuousOn.isOpen_inter_preimage hPk.isOpen Metric.isOpen_ball
  have hθU (x : M) (hx : x ∈ U) : θ x = 1 :=
    (indicator_of_mem hx.1 _).trans (χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx.2))
  have hS' : F.IsSliced (Ω ∪ U) t N (S - lpSmul W hθ ∘L S) := by
    refine ⟨fun {K u} hK hu hu' => ?_, fun l ψ hψ f => Lp.ext ?_⟩
    · obtain ⟨K', hK'⟩ := (hK.isSmooth.smul (contMDiff_const.sub h1)).exists_isJet
        (hu.smul_left (f := fun x => 1 - θ x))
      have h4 : F.jetValue K' = F.jetValue K - lpSmul V hθ (F.jetValue K) := by
        refine Lp.ext ?_
        filter_upwards [hK'.fst_ae_eq, hK.fst_ae_eq, coeFn_lpSmul hθ (F.jetValue K),
          Lp.coeFn_sub (F.jetValue K) (lpSmul V hθ (F.jetValue K))] with x h4 h5 h6 h7
        rw [h7, Pi.sub_apply, h6]
        exact h4.trans ((sub_smul _ _ _).trans (by rw [one_smul, ← h5]; rfl))
      have h5 : S (F.jetValue K') = 0 := hS.eq_zero_of_tsupport hK' hu.smul_left fun x hx =>
        (hu' (tsupport_smul_subset_right _ _ hx)).resolve_right fun hxU =>
          notMem_tsupport_iff_eventuallyEq.2 (by
            filter_upwards [hU.mem_nhds hxU] with y hy
            rw [hθU y hy, sub_self, zero_smul, Pi.zero_apply]) hx
      rw [← h5, h4, map_sub, hS.lpSmul_comm]
      rfl
    · have h4 : lpSmul W hθ (S (lpSmul V hψ f)) = lpSmul W hψ (lpSmul W hθ (S f)) := by
        rw [hS.lpSmul_comm]
        exact T.fieldMulL_lpSmul hψ _ _
      rw [sub_apply, sub_apply, ContinuousLinearMap.comp_apply, h4, hS.lpSmul_comm, map_sub]
      rfl
  have hp0 : lpSmul W hθ p = 0 := by
    refine Lp.ext ?_
    filter_upwards [coeFn_lpSmul hθ p, h0, Lp.coeFn_zero W 2 T.volume] with x h4 h5 h6
    rw [h4, h6, Pi.zero_apply]
    by_cases hx : x ∈ N k ∩ t k ⁻¹' O
    · rw [h5 hx.1 hx.2, smul_zero]
    · have h7 : θ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx ⟨(h3 h).1,
        (hrO (χ.tsupport_eq.subset (h3 h).2)).2⟩
      rw [h7, zero_smul]
  have hp' (K : F.jets) : ⟪p, F.diracOperator γ (fieldMulL T.volume Y hY +
      (S - lpSmul W hθ ∘L S)) K⟫ = 0 := by
    have h4 := hp K
    rw [diracOperator_eq_add, add_apply, inner_add_right, inner_add_right] at h4 ⊢
    rw [sub_apply, inner_sub_right, ContinuousLinearMap.comp_apply, ← inner_lpSmul, hp0,
      inner_zero_left, sub_zero, h4]
  have hNk : IsPreconnected (N k) := by
    have h4 := hP.isPreconnected k (J k) hPk.isOpen_times hPk.ordConnected subset_rfl
    exact (inter_eq_left.2 hPk.mapsTo : N k ∩ t k ⁻¹' J k = N k) ▸ h4
  obtain ⟨x₁, hx₁C, hx₁⟩ := hk
  have hx₀U : x₀ ∈ U := ⟨hx₀, Metric.mem_ball_self (half_pos hr)⟩
  filter_upwards [hS'.ae_eq_zero (hP.union k Metric.isOpen_ball) h hγ hτ hR hY hp' hY'
    (hC.union x₁ hx₁C hx₁ hNk) hU ⟨x₀, .inr hx₀, .inr hx₀U, hx₀U⟩ (h0.mono fun x hx hxU =>
      hx hxU.1 (hrO (Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_le_self hr.le)
        hxU.2))).2)] with x hx hxC using hx (.inl hxC)

end FurtherProofs.InstantonKnot
