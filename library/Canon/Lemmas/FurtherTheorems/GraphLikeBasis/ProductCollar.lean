/-
Products of short intervals with the height, as collars read in a chart.
-/
import Canon.Lemmas.Manifold.StrictlyInward
import Canon.Lemmas.Skein.Relative.CollaredEnds
import Canon.Lemmas.Skein.Relative.EndNormal.Chart

/-!
# Products as collars read in a chart

Let `c : [0, ∞) × N → W` be a collar of a part of the boundary of a manifold, and let `γ` be an
interval of `N` which, at height zero, lies in the domain of a chart of `W`.  The product of `γ`
with the height, run through slowly, is then a collar of the interval read in the chart
(`Skein.IsChartCollar`).

## Main results

* `FurtherTheorems.GraphLikeBasis.isCollarMap_comp`: collars followed by a diffeomorphism.
* `FurtherTheorems.GraphLikeBasis.exists_forall_productEnd_mem`: slow products stay in an open set.
* `FurtherTheorems.GraphLikeBasis.isChartCollar_productEnd`: the product is a collar.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Skein

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {c : EuclideanHalfSpace 1 × N → W} {γ : ℝ → N} {κ : ℝ}

/-- A collar followed by a diffeomorphism is a collar. -/
theorem isCollarMap_comp (hc : IsCollarMap I J c) (Θ : W ≃ₘ⟮I, I⟯ W) : IsCollarMap I J (Θ ∘ c) := by
  refine ⟨Θ.contMDiff.comp hc.contMDiff, Θ.injective.comp hc.injective,
    Θ.toHomeomorph.isOpenMap.comp hc.isOpenMap, fun q => ?_, fun q => ?_⟩
  · have h := mfderiv_comp q (Θ.contMDiff.mdifferentiableAt (by simp))
      (hc.contMDiff.mdifferentiableAt (x := q) (by simp))
    rw [h]
    exact (Θ.isLocalDiffeomorph (c q)).mfderivToContinuousLinearEquiv (by simp) |>.injective.comp
      (hc.injective_mfderiv q)
  · rw [← hc.mem_boundary_iff]
    exact Set.ext_iff.1 (Θ.preimage_boundary (by simp)) (c q)

/-- Disjoint embedded intervals, seen at height zero in a collar, are framed points. -/
theorem isFramedPoints_collar [T2Space W] [IsManifold I ∞ W] (hc : IsCollarMap I J c) {k : ℕ}
    {η : Fin k → ℝ → N} (hη : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) J ∞ (η i) (Icc (-1) 1))
    (hηd : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) J (η i) (Icc (-1) 1) t ≠ 0)
    (hηi : ∀ i i', ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      η i t = η i' t' → i = i' ∧ t = t') :
    IsFramedPoints I univ fun i t => c (halfLineMk 0, η i t) := by
  have hF : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod J) ∞
      (fun t => ((halfLineMk 0, η i t) : EuclideanHalfSpace 1 × N)) (Icc (-1) 1) := fun i =>
    contMDiffOn_const.prodMk (hη i)
  refine ⟨fun i => hc.contMDiff.comp_contMDiffOn (hF i), fun i t ht h0 => hηd i t ht ?_,
    fun i i' t ht t' ht' h => hηi i i' t ht t' ht' (Prod.ext_iff.1 (hc.injective h)).2,
    fun i t _ => ?_⟩
  · have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) t :=
      (uniqueDiffOn_Icc (by norm_num) t ht).uniqueMDiffWithinAt
    have h1 := mfderiv_comp_mfderivWithin t (hc.contMDiff.mdifferentiableAt (by simp))
      ((hF i t ht).mdifferentiableWithinAt (by simp)) hu
    have h2 := mfderivWithin_prodMk
      (mdifferentiableWithinAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 1) (c := halfLineMk 0))
      ((hη i t ht).mdifferentiableWithinAt (by simp)) hu
    have h3 : mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod J)
        (fun t => ((halfLineMk 0, η i t) : EuclideanHalfSpace 1 × N)) (Icc (-1) 1) t = 0 := by
      refine ContinuousLinearMap.ext fun v => hc.injective_mfderiv _ ?_
      exact (DFunLike.congr_fun (h1.symm.trans h0) v).trans (map_zero _).symm
    refine ContinuousLinearMap.ext fun v => ?_
    exact (Prod.ext_iff.1 (DFunLike.congr_fun (h2.symm.trans h3) v)).2
  · rw [regionBoundary_univ_eq_boundary]
    exact (hc.mem_boundary_iff _).2 (by simp)

/-- The product of an interval with the height, run through slowly, stays in an open set which
holds the interval at height zero. -/
theorem exists_forall_productEnd_mem (hc : Continuous c) (hγ : ContinuousOn γ (Icc (-1) 1))
    {U : Set W} (hU : IsOpen U) (h : ∀ t ∈ Icc (-1 : ℝ) 1, c (halfLineMk 0, γ t) ∈ U) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ ∈ Ioc (0 : ℝ) κ₀, ∀ p ∈ bandRect, productEnd c γ κ p ∈ U := by
  have hcont : Continuous fun z : ℝ × Icc (-1 : ℝ) 1 => c (halfLineMk z.1, γ z.2) :=
    hc.comp ((continuous_halfLineMk.comp continuous_fst).prodMk
      ((continuousOn_iff_continuous_domRestrict.1 hγ).comp continuous_snd))
  have hev : ∀ᶠ r : ℝ in 𝓝 0, ∀ t : Icc (-1 : ℝ) 1, t ∈ univ → c (halfLineMk r, γ t) ∈ U :=
    isCompact_univ.eventually_forall_of_forall_eventually fun t _ =>
      hcont.continuousAt.eventually_mem (hU.mem_nhds (h t t.2))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ / 2, half_pos hδ, fun κ hκ p hp => ?_⟩
  refine hball (y := κ * p.1) ?_ ⟨p.2, hp.2⟩ (mem_univ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hκ.1.le hp.1.1)]
  calc κ * p.1 ≤ κ := mul_le_of_le_one_right hκ.1.le hp.1.2
    _ < δ := hκ.2.trans_lt (half_lt_self hδ)

variable [IsManifold I ∞ W] [IsManifold J ∞ N] [J.Boundaryless] {x₀ : W}

/-- The product of an interval with the height, read in a chart of the manifold, leaves the boundary
strictly inward. -/
theorem exists_inward_productEnd (hcl : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) J ∞ γ (Icc (-1) 1)) (hκ : 0 < κ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hx : c (halfLineMk 0, γ t) ∈ (chartAt H x₀).source) :
    ∃ τ : ℝ, 0 < τ ∧ extChartAt I x₀ (productEnd c γ κ (0, t)) +
      τ • fderivWithin ℝ (fun p => extChartAt I x₀ (productEnd c γ κ p)) bandRect (0, t) (1, 0) ∈
        interior (range I) := by
  have h0R : ((0 : ℝ), t) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, ht⟩
  set m₀ : EuclideanHalfSpace 1 × N := (halfLineMk 0, γ t) with hm₀
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1 with he₀
  have hval : ∀ r : ℝ, 0 ≤ r → (𝓡∂ 1) (halfLineMk r) = r • e₀ := by
    intro r hr
    ext i
    fin_cases i
    simp [halfLineMk, he₀, hr]
  have hchart : ∀ q : EuclideanHalfSpace 1 × N, extChartAt ((𝓡∂ 1).prod J) m₀ q =
      ((𝓡∂ 1) q.1, extChartAt J (γ t) q.2) := by
    intro q
    rw [extChartAt_prod]
    simp [hm₀, chartAt_self_eq]
  -- the inward direction of the half line
  have hv : ∃ c' : ℝ, 0 < c' ∧ ∃ w ∈ interior (range ((𝓡∂ 1).prod J)),
      ((κ • e₀, (0 : E')) : EuclideanSpace ℝ (Fin 1) × E') =
        c' • (w - extChartAt ((𝓡∂ 1).prod J) m₀ m₀) := by
    refine ⟨1, one_pos, (κ • e₀, extChartAt J (γ t) (γ t)), ?_, ?_⟩
    · rw [ModelWithCorners.range_prod, interior_prod_eq, J.range_eq_univ, interior_univ,
        interior_range_modelWithCornersEuclideanHalfSpace]
      refine ⟨?_, mem_univ _⟩
      simp [he₀, hκ]
    · rw [hchart, hm₀, hval 0 le_rfl, zero_smul, one_smul]
      refine Prod.ext ?_ ?_ <;> simp
  obtain ⟨c', hc', w', hw', hkey⟩ := exists_smul_sub_fderivWithin_of_rightInverse (y₀ := m₀)
    (mem_chart_source _ m₀) hx ((hcl m₀).contMDiffAt.of_le (by simp))
    ((hcl m₀).localInverse_contMDiffAt.of_le (by simp))
    ((hcl m₀).localInverse_left_inv (hcl m₀).localInverse_mem_target)
    (hcl m₀).localInverse_eventuallyEq_right hv
  -- the product in the charts
  set Θ : EuclideanSpace ℝ (Fin 1) × E' → E :=
    extChartAt I x₀ ∘ c ∘ (extChartAt ((𝓡∂ 1).prod J) m₀).symm with hΘ
  let A : ℝ × ℝ → EuclideanSpace ℝ (Fin 1) × E' := fun p =>
    ((κ * p.1) • e₀, extChartAt J (γ t) (γ p.2))
  have hAm : ∀ p ∈ bandRect, A p =
      extChartAt ((𝓡∂ 1).prod J) m₀ (halfLineMk (κ * p.1), γ p.2) := fun p hp => by
    rw [hchart, hval _ (mul_nonneg hκ.le hp.1.1)]
  obtain ⟨L, hL⟩ : ∃ L : ℝ →L[ℝ] E',
      HasFDerivWithinAt (fun r => extChartAt J (γ t) (γ r)) L (Icc (-1) 1) t := by
    have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E') ∞ (extChartAt J (γ t) ∘ γ) (Icc (-1) 1) t :=
      (contMDiffAt_extChartAt (n := ∞)).comp_contMDiffWithinAt t (hγ t ht)
    exact ⟨_, ((contMDiffWithinAt_iff_contDiffWithinAt.1 h1).differentiableWithinAt
      (by simp)).hasFDerivWithinAt⟩
  have hA' : HasFDerivWithinAt A (((κ • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e₀).prod
      (L.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) bandRect (0, t) := by
    refine HasFDerivWithinAt.prodMk ?_ ?_
    · exact (((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), t))).const_mul κ).smul_const
        e₀).hasFDerivWithinAt
    · exact HasFDerivWithinAt.comp (f := Prod.snd) (t := Icc (-1) 1) ((0 : ℝ), t) hL
        hasFDerivAt_snd.hasFDerivWithinAt fun p hp => hp.2
  have hev : (fun p => extChartAt I x₀ (productEnd c γ κ p)) =ᶠ[𝓝[bandRect] (0, t)] Θ ∘ A := by
    have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝[bandRect] (0, t), γ p.2 ∈ (chartAt H' (γ t)).source :=
      ((hγ.continuousOn t ht).comp continuous_snd.continuousWithinAt
        fun p (hp : p ∈ bandRect) => hp.2).eventually_mem
          ((chartAt H' (γ t)).open_source.mem_nhds (mem_chart_source _ _))
    filter_upwards [h1, self_mem_nhdsWithin] with p hp hpR
    rw [hΘ, comp_apply, hAm p hpR, comp_apply, comp_apply, (extChartAt _ m₀).left_inv ?_,
      productEnd]
    rw [extChartAt_source, prodChartedSpace_chartAt]
    exact ⟨by simp [chartAt_self_eq], hp⟩
  have hA0 : A (0, t) = extChartAt ((𝓡∂ 1).prod J) m₀ m₀ := by
    rw [hAm _ h0R, mul_zero]
  have hΘd : DifferentiableWithinAt ℝ Θ (range ((𝓡∂ 1).prod J)) (A (0, t)) := by
    rw [hA0]
    exact ((contMDiffAt_iff_of_mem_source (mem_chart_source _ m₀) hx).1
      ((hcl m₀).contMDiffAt.of_le (m := 1) (by simp))).2.differentiableWithinAt one_ne_zero
  have hder := ((hΘd.hasFDerivWithinAt.comp (0, t) hA' fun p hp => by
    rw [hAm p hp]
    exact mem_range_self _).congr_of_eventuallyEq hev (hev.self_of_nhdsWithin h0R)).fderivWithin
      (uniqueDiffOn_bandRect _ h0R)
  refine ⟨c'⁻¹, inv_pos.2 hc', ?_⟩
  rw [hder, ContinuousLinearMap.comp_apply]
  have h1 : (((κ • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e₀).prod
      (L.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) ((1 : ℝ), (0 : ℝ)) = (κ • e₀, (0 : E')) := by
    simp
  rw [h1, hA0, hkey, productEnd_zero, smul_smul, inv_mul_cancel₀ hc'.ne', one_smul,
    add_sub_cancel]
  exact hw'

/-- **The product is a collar.**  The product of an embedded interval with the height, run through
so slowly that it stays in the domain of a chart, is a collar of the interval read in the chart. -/
theorem isChartCollar_productEnd (hc : IsCollarMap I J c)
    (hcl : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) J ∞ γ (Icc (-1) 1))
    (hγd : ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) J γ (Icc (-1) 1) t ≠ 0)
    (hγi : InjOn γ (Icc (-1) 1)) (hκ : 0 < κ)
    (hs : ∀ p ∈ bandRect, productEnd c γ κ p ∈ (chartAt H x₀).source) {k : ℕ}
    {ξ : Fin k → ℝ → W} {i : Fin k} (hξ : ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t = c (halfLineMk 0, γ t)) :
    IsChartCollar I ξ i x₀ (-1) 1 fun p => extChartAt I x₀ (productEnd c γ κ p) := by
  have h0 : ∀ t ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), t) ∈ bandRect := fun t ht =>
    ⟨⟨le_rfl, zero_le_one⟩, ht⟩
  have hs' : ∀ p ∈ bandRect, productEnd c γ κ p ∈ (extChartAt I x₀).source := fun p hp => by
    rw [extChartAt_source]
    exact hs p hp
  have hP := hc.contMDiffOn_productEnd hγ hκ.le
  refine ⟨by norm_num, le_rfl, le_rfl, fun t ht => ?_, ?_, fun t ht => ?_, fun p hp =>
    (extChartAt I x₀).map_source (hs' p hp), fun p hp => ?_,
    (extChartAt I x₀).injOn.comp (hc.injOn_productEnd hγi hκ) hs', fun p hp => ?_, fun t ht => ?_⟩
  · rw [hξ t ht, ← productEnd_zero c γ κ t]
    exact hs _ (h0 t ht)
  · exact contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (n := ∞)).comp hP hs)
  · show extChartAt I x₀ (productEnd c γ κ (0, t)) = _
    rw [productEnd_zero, hξ t ht]
  · have hp' : p ∈ bandRect := ⟨Ioc_subset_Icc_self hp.1, hp.2⟩
    by_contra h
    exact hp.1.1.ne' ((hc.productEnd_mem_boundary_iff γ hκ hp').1
      ((mem_boundary_iff_extChartAt (hs p hp')).2 h))
  · have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) bandRect p :=
      (uniqueDiffOn_bandRect p hp).uniqueMDiffWithinAt
    have h1 := mfderiv_comp_mfderivWithin p
      ((contMDiffAt_extChartAt' (I := I) (n := ∞) (hs p hp)).mdifferentiableAt (by simp))
      ((hP p hp).mdifferentiableWithinAt (by simp)) hu
    have h2 : fderivWithin ℝ (fun p => extChartAt I x₀ (productEnd c γ κ p)) bandRect p =
        mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (extChartAt I x₀ ∘ productEnd c γ κ) bandRect p :=
      mfderivWithin_eq_fderivWithin.symm
    change Injective (fderivWithin ℝ (fun p => extChartAt I x₀ (productEnd c γ κ p)) bandRect p)
    rw [h2, h1]
    exact (isInvertible_mfderiv_extChartAt (hs' p hp)).injective.comp
      (hc.injective_mfderivWithin_productEnd hγ hγd hκ hp)
  · refine exists_inward_productEnd hcl hγ hκ ht ?_
    rw [← productEnd_zero c γ κ t]
    exact hs _ (h0 t ht)

omit [IsManifold I ∞ W] [TopologicalSpace N] in
/-- The collar of `isChartCollar_productEnd`, seen in the manifold, is the product. -/
theorem collarMap_productEnd {p : ℝ × ℝ} (hs : productEnd c γ κ p ∈ (chartAt H x₀).source) :
    collarMap I x₀ (fun p => extChartAt I x₀ (productEnd c γ κ p)) p = productEnd c γ κ p :=
  (extChartAt I x₀).left_inv (by rwa [extChartAt_source])

end FurtherTheorems.GraphLikeBasis
