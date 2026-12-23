import Canon.Lemmas.FurtherTheorems.NahmPole.BoundaryFrame
import Canon.FurtherTheorems.NahmPole.EllipticWeight

/-!
# The normal operator in another chart

The expressions of one uniformly degenerate operator in two charts and trivialisations around a
boundary point have the same normal operator there, up to the isomorphisms of the fibres and a
linear change of the variables on the half-space, the derivative of the change of coordinates.  So
the normal operator acts on the functions on the half-space of the inward-pointing tangent vectors,
and the indicial roots do not depend on the chart.

## Main results

* `FurtherTheorems.NahmPole.normal_chart_change`: the change of the normal operator.
* `FurtherTheorems.NahmPole.indicial_chart_change`: the change of the indicial family.
-/

open Set Filter Topology KapustinWitten
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.NahmPole

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]

omit [NormedSpace ℝ F] in
/-- The value of a limit of operators at a limit of vectors. -/
theorem tendsto_clm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F]
    {α : Type*} {l : Filter α} {f : α → E →L[ℝ] F} {v : α → E} {f₀ : E →L[ℝ] F} {v₀ : E}
    (hf : Tendsto f l (𝓝 f₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun t => f t (v t)) l (𝓝 (f₀ v₀)) :=
  (isBoundedBilinearMap_apply.continuous.tendsto (f₀, v₀)).comp (hf.prodMk_nhds hv)

/-- A linear map on the coordinates is determined by its values at the unit vectors. -/
theorem clm_apply_eq_sum (T : Coord →L[ℝ] F) (w : Coord) :
    T w = ∑ μ, w μ • T (Pi.single μ 1) := by
  conv_lhs => rw [← (Pi.basisFun ℝ (Fin 4)).sum_repr w]
  simp

variable {φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}

/-- The derivative of a change of coordinates. -/
theorem hasFDerivWithinAt_coords_param (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {z : Coord} (hz : z ∈ domain ψ)
    (hzφ : param ψ z ∈ φ.source) :
    HasFDerivWithinAt (coords φ ∘ param ψ)
      (fderivWithin ℝ (coords φ ∘ param ψ) (domain ψ ∩ param ψ ⁻¹' φ.source) z)
      (domain ψ ∩ param ψ ⁻¹' φ.source) z :=
  ((contDiffOn_coords_param hψ hφ z ⟨hz, hzφ⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt

/-- The derivatives of the two changes of coordinates between two charts are inverse to each
other. -/
theorem fderivWithin_comp_fderivWithin (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {x : W} (hxφ : x ∈ φ.source)
    (hxψ : x ∈ ψ.source) :
    fderivWithin ℝ (coords ψ ∘ param φ) (domain φ ∩ param φ ⁻¹' ψ.source) (coords φ x) ∘L
      fderivWithin ℝ (coords φ ∘ param ψ) (domain ψ ∩ param ψ ⁻¹' φ.source) (coords ψ x) =
      ContinuousLinearMap.id ℝ Coord := by
  have hz := coords_mem_domain hxψ
  have hp := param_coords hxψ
  have hzφ : param ψ (coords ψ x) ∈ φ.source := hp.symm ▸ hxφ
  have h1 := hasFDerivWithinAt_coords_param hφ hψ hz hzφ
  have h2 := hasFDerivWithinAt_coords_param hψ hφ (coords_mem_domain hxφ)
    ((param_coords hxφ).symm ▸ hxψ)
  have hx : (coords φ ∘ param ψ) (coords ψ x) = coords φ x := congrArg (coords φ) hp
  rw [← hx] at h2 ⊢
  refine (uniqueDiffOn_overlap hψ φ _ ⟨hz, hzφ⟩).eq (h2.comp _ h1 fun w hw => ?_)
    ((hasFDerivWithinAt_id _ _).congr' (fun w hw => ?_) ⟨hz, hzφ⟩)
  · refine ⟨coords_mem_domain hw.2, ?_⟩
    rw [mem_preimage, Function.comp_apply, param_coords hw.2]
    exact param_mem_source hw.1
  · simp only [Function.comp_apply, param_coords hw.2, coords_param hw.1, id]

variable [IsManifold (𝓡∂ 4) ∞ W] {x : W}
  {L L' : (Coord → V) → Coord → F} {a a' : Fin 4 → V →L[ℝ] F} {b b' : V →L[ℝ] F}
  {M : Coord → V ≃L[ℝ] V} {N : Coord → F ≃L[ℝ] F}

/-- At a boundary point the normal coordinates of two charts grow together. -/
theorem chartJacobian_pos (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hxφ : x ∈ φ.source) (hxψ : x ∈ ψ.source)
    (h0 : coords ψ x 3 = 0) : 0 < chartJacobian ψ φ (coords ψ x) 3 3 := by
  have hz := coords_mem_domain hxψ
  have hp := param_coords hxψ
  have hzφ : param ψ (coords ψ x) ∈ φ.source := hp.symm ▸ hxφ
  have h0' : coords φ x 3 = 0 := by
    refine le_antisymm (not_lt.1 fun h => ?_) (nonneg_of_mem_domain (coords_mem_domain hxφ))
    exact h0.not_gt ((coords_param_pos_iff hψ hφ hz hzφ).1 (hp.symm ▸ h))
  have hne : (𝓝[domain ψ ∩ {w : Coord | 0 < w 3}] coords ψ x).NeBot :=
    FurtherTheory.nhdsWithin_pos_neBot hz
  refine lt_of_le_of_ne (ge_of_tendsto ((tendsto_div_coords hφ hψ hz h0 hzφ).mono_left
    (nhdsWithin_mono _ (inter_subset_right (s := domain ψ)))) ?_) fun h => ?_
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_mono _ inter_subset_left
      (overlap_mem_nhdsWithin hψ hz hzφ)] with w hw hwO
    exact div_nonneg (nonneg_of_mem_domain (coords_mem_domain hwO.2)) (le_of_lt hw.2)
  · have h1 := congrFun (DFunLike.congr_fun (fderivWithin_comp_fderivWithin hφ hψ hxφ hxψ)
      (Pi.single 3 1)) 3
    set D := fderivWithin ℝ (coords φ ∘ param ψ) (domain ψ ∩ param ψ ⁻¹' φ.source) (coords ψ x)
    set D' := fderivWithin ℝ (coords ψ ∘ param φ) (domain φ ∩ param φ ⁻¹' ψ.source) (coords φ x)
    have h2 : D' (D (Pi.single 3 1)) 3 = ∑ ν, D (Pi.single 3 1) ν * D' (Pi.single ν 1) 3 := by
      simp [clm_apply_eq_sum D' (D (Pi.single 3 1))]
    have h3 : ∀ j : Fin 3, D' (Pi.single j.castSucc 1) 3 = 0 :=
      chartJacobian_castSucc hφ hψ (coords_mem_domain hxφ) h0' ((param_coords hxφ).symm ▸ hxψ)
    have h4 : D (Pi.single 3 1) 3 = 0 := h.symm
    rw [ContinuousLinearMap.comp_apply, h2, Fin.sum_univ_castSucc] at h1
    simp only [h3, mul_zero, Finset.sum_const_zero, zero_add] at h1
    rw [show Fin.last 3 = 3 from rfl, h4, zero_mul] at h1
    simp at h1

/-- The coefficients of the normal operator in another chart. -/
theorem coefficient_chart_change (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hxφ : x ∈ φ.source) (hxψ : x ∈ ψ.source)
    (h : IsNormalOperator φ L (coords φ x) a b) (h' : IsNormalOperator ψ L' (coords ψ x) a' b')
    (hM : ContDiffOn ℝ 1 (fun z => (M z : V →L[ℝ] V)) (domain ψ))
    (hN : ContinuousOn (fun z => (N z : F →L[ℝ] F)) (domain ψ))
    (hL : ∀ u : Coord → V, ∀ z ∈ domain ψ, 0 < z 3 → param ψ z ∈ φ.source →
      DifferentiableAt ℝ u (coords φ (param ψ z)) →
      L' (fun w => M w (u (coords φ (param ψ w)))) z = N z (L u (coords φ (param ψ z))))
    (p : V) : b' (M (coords ψ x) p) = N (coords ψ x) (b p) ∧
      ∀ ν, ∑ μ, chartJacobian ψ φ (coords ψ x) μ ν • a' μ (M (coords ψ x) p) =
        chartJacobian ψ φ (coords ψ x) 3 3 • N (coords ψ x) (a ν p) := by
  obtain ⟨⟨hw₀, hw₀3⟩, A, B, hA, hB, hLA⟩ := h
  obtain ⟨⟨hz₀, hz₀3⟩, A', B', hA', hB', hLA'⟩ := h'
  set z₀ := coords ψ x with hz₀def
  set τ : Coord → Coord := coords φ ∘ param ψ with hτ
  have hpz₀ : param ψ z₀ = x := param_coords hxψ
  have hτz₀ : τ z₀ = coords φ x := congrArg (coords φ) hpz₀
  have hz₀φ : param ψ z₀ ∈ φ.source := hpz₀ ▸ hxφ
  set O := domain ψ ∩ param ψ ⁻¹' φ.source with hO
  set l := 𝓝[domain ψ ∩ {w : Coord | 0 < w 3}] z₀ with hl
  have : l.NeBot := FurtherTheory.nhdsWithin_pos_neBot hz₀
  have hle : l ≤ 𝓝[domain ψ] z₀ := nhdsWithin_mono _ inter_subset_left
  have hev : ∀ᶠ z in l, (z ∈ domain ψ ∧ 0 < z 3) ∧ param ψ z ∈ φ.source :=
    (eventually_nhdsWithin_of_forall fun _ hz => hz).and
      ((show ∀ᶠ z in 𝓝[domain ψ] z₀, z ∈ O from overlap_mem_nhdsWithin hψ hz₀ hz₀φ).filter_mono
        hle |>.mono fun _ hz => hz.2)
  have hlO : l ≤ 𝓝[O] z₀ :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.2 (hev.mono fun z hz => ⟨hz.1.1, hz.2⟩))
  have hτl : Tendsto τ l (𝓝[domain φ ∩ {w | 0 < w 3}] (coords φ x)) :=
    tendsto_nhdsWithin_iff.2 ⟨hτz₀ ▸ ((contDiffOn_coords_param hψ hφ).continuousOn z₀
      ⟨hz₀, hz₀φ⟩).tendsto.mono_left hlO, hev.mono fun z hz =>
      ⟨coords_mem_domain hz.2, (coords_param_pos_iff hψ hφ hz.1.1 hz.2).2 hz.1.2⟩⟩
  have hNl : Tendsto (fun z => (N z : F →L[ℝ] F)) l (𝓝 (N z₀)) := (hN z₀ hz₀).mono_left hle
  have hMl : Tendsto (fun z => (M z : V →L[ℝ] V)) l (𝓝 (M z₀)) :=
    (hM.continuousOn z₀ hz₀).mono_left hle
  have hd : ∀ z, z ∈ domain ψ ∧ 0 < z 3 → domain ψ ∈ 𝓝 z := fun z hz =>
    mem_of_superset ((isOpen_domain_inter_pos ψ).mem_nhds hz) inter_subset_left
  have hMd : ∀ z, z ∈ domain ψ ∧ 0 < z 3 →
      DifferentiableAt ℝ (fun z => (M z : V →L[ℝ] V)) z := fun z hz =>
    (hM.differentiableOn one_ne_zero).differentiableAt (hd z hz)
  have hMd' : Tendsto (fderiv ℝ (fun z => (M z : V →L[ℝ] V))) l
      (𝓝 (fderivWithin ℝ (fun z => (M z : V →L[ℝ] V)) (domain ψ) z₀)) :=
    ((hM.continuousOn_fderivWithin (uniqueDiffOn_domain ψ) le_rfl z₀ hz₀).mono_left hle).congr'
      (hev.mono fun z hz => fderivWithin_of_mem_nhds (hd z hz.1))
  have h3 : Tendsto (fun z : Coord => z 3) l (𝓝 0) :=
    hz₀3 ▸ ((continuous_apply 3).tendsto z₀).mono_left nhdsWithin_le_nhds
  have step : ∀ z, z ∈ domain ψ ∧ 0 < z 3 → param ψ z ∈ φ.source → ∀ (s c : ℝ) (ν : Fin 4),
      ∑ μ, A' μ z (z 3 • ((c * chartJacobian ψ φ z μ ν) • M z p +
        s • fderiv ℝ (fun z => (M z : V →L[ℝ] V)) z (Pi.single μ 1) p)) + B' z (s • M z p) =
      N z (A ν (τ z) ((τ z 3 * c) • p) + B (τ z) (s • p)) := fun z hz hzφ s c ν => by
    set u : Coord → V := fun w => (s + c * (w ν - τ z ν)) • p with hu
    set D : Coord →L[ℝ] V := (c • ContinuousLinearMap.proj (R := ℝ) (ν : Fin 4)).smulRight p
    have hu' : HasFDerivAt u D (τ z) := by
      have h1 : HasFDerivAt (fun w : Coord => s + c * (w ν - τ z ν))
          (c • ContinuousLinearMap.proj (R := ℝ) (ν : Fin 4)) (τ z) :=
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) ν).hasFDerivAt.sub_const
          (τ z ν)).const_mul c).const_add s
      exact h1.smul_const p
    have hτd : HasFDerivAt τ (fderiv ℝ τ z) z :=
      (((contDiffOn_coords_param hψ hφ).differentiableOn (by simp)).differentiableAt (by
        rw [← nhdsWithin_eq_nhds.2 (hd z hz)]
        exact overlap_mem_nhdsWithin hψ hz.1 hzφ)).hasFDerivAt
    have hv : HasFDerivAt (fun w => M w (u (τ w))) _ z :=
      (hMd z hz).hasFDerivAt.clm_apply (hu'.comp z hτd)
    have hu0 : u (τ z) = s • p := by simp [hu]
    have hJ : ∀ μ, fderiv ℝ τ z (Pi.single μ 1) ν = chartJacobian ψ φ z μ ν := fun μ =>
      (congrFun (congrFun (chartJacobian_eq_jacobianOf hψ hz.1 hz.2 hzφ) μ) ν).symm
    have e1 : L u (τ z) = A ν (τ z) ((τ z 3 * c) • p) + B (τ z) (s • p) := by
      rw [hLA u (τ z) (coords_mem_domain hzφ) ((coords_param_pos_iff hψ hφ hz.1 hzφ).2 hz.2)
        hu'.differentiableAt, hu'.fderiv, hu0, Finset.sum_eq_single ν]
      · simp [D, smul_smul]
      · intro μ _ hμ
        simp [D, hμ.symm]
      · simp
    have e2 := hLA' (fun w => M w (u (τ w))) z hz.1 hz.2 hv.differentiableAt
    rw [hv.fderiv, hu0, map_smul (M z)] at e2
    refine Eq.trans ?_ (e2.symm.trans ((hL u z hz.1 hz.2 hzφ hu'.differentiableAt).trans
      (congrArg (N z) e1)))
    congr 1
    refine Finset.sum_congr rfl fun μ _ => ?_
    congr 2
    simp [D, hJ]
  refine ⟨?_, fun ν => ?_⟩
  · have h1 : Tendsto (fun z => ∑ μ, A' μ z (z 3 • (fderiv ℝ (fun z => (M z : V →L[ℝ] V)) z
        (Pi.single μ 1)) p) + B' z ((M z : V →L[ℝ] V) p)) l (𝓝 (∑ μ, a' μ ((0 : ℝ) •
          (fderivWithin ℝ (fun z => (M z : V →L[ℝ] V)) (domain ψ) z₀ (Pi.single μ 1)) p) +
            b' (M z₀ p))) :=
      (tendsto_finsetSum _ fun μ _ => tendsto_clm_apply (hA' μ) (h3.smul
        (tendsto_clm_apply (tendsto_clm_apply hMd' tendsto_const_nhds) tendsto_const_nhds))).add
        (tendsto_clm_apply hB' (tendsto_clm_apply hMl tendsto_const_nhds))
    simp only [zero_smul, map_zero, Finset.sum_const_zero, zero_add] at h1
    refine tendsto_nhds_unique h1 ((tendsto_clm_apply hNl (tendsto_clm_apply (hB.comp hτl)
      (tendsto_const_nhds (x := p)))).congr' (hev.mono fun z hz => ?_))
    simpa using (step z hz.1 hz.2 1 0 0).symm
  · have hdiv := (tendsto_div_coords hφ hψ hz₀ hz₀3 hz₀φ).mono_left
      (nhdsWithin_mono z₀ (inter_subset_right (s := domain ψ)))
    refine tendsto_nhds_unique (f := fun z =>
        ∑ μ, chartJacobian ψ φ z μ ν • A' μ z ((M z : V →L[ℝ] V) p))
      (tendsto_finsetSum _ fun μ _ => ((continuousOn_chartJacobian hψ hφ μ ν z₀
        ⟨hz₀, hz₀φ⟩).tendsto.mono_left hlO).smul
        (tendsto_clm_apply (hA' μ) (tendsto_clm_apply hMl tendsto_const_nhds)))
      ((hdiv.smul (tendsto_clm_apply hNl (tendsto_clm_apply
        ((hA ν).comp hτl) (tendsto_const_nhds (x := p))))).congr' (hev.mono fun z hz => ?_))
    have e := step z hz.1 hz.2 0 1 ν
    simp only [one_mul, zero_smul, add_zero, map_smul, map_zero, mul_one, ← Finset.smul_sum] at e
    rw [div_eq_inv_mul, mul_smul]
    exact (congrArg ((z 3)⁻¹ • ·) e.symm).trans (inv_smul_smul₀ hz.1.2.ne' _)

/-- **The normal operator in another chart.**  If `L` and `L'` are the expressions of one operator
in the charts `φ` and `ψ`, with the fibres identified by `M` and `N`, then the derivative `D` of the
change of coordinates at a common boundary point, which preserves the half-space, and the
isomorphisms of the fibres there take one normal operator to the other. -/
theorem normal_chart_change (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hxφ : x ∈ φ.source) (hxψ : x ∈ ψ.source)
    (h : IsNormalOperator φ L (coords φ x) a b) (h' : IsNormalOperator ψ L' (coords ψ x) a' b')
    (hM : ContDiffOn ℝ 1 (fun z => (M z : V →L[ℝ] V)) (domain ψ))
    (hN : ContinuousOn (fun z => (N z : F →L[ℝ] F)) (domain ψ))
    (hL : ∀ u : Coord → V, ∀ z ∈ domain ψ, 0 < z 3 → param ψ z ∈ φ.source →
      DifferentiableAt ℝ u (coords φ (param ψ z)) →
      L' (fun w => M w (u (coords φ (param ψ w)))) z = N z (L u (coords φ (param ψ z)))) :
    ∃ D : Coord ≃L[ℝ] Coord,
      HasFDerivWithinAt (coords φ ∘ param ψ) (D : Coord →L[ℝ] Coord)
        (domain ψ ∩ param ψ ⁻¹' φ.source) (coords ψ x) ∧
      (∀ w, 0 < D w 3 ↔ 0 < w 3) ∧
      ∀ (u : Coord → V) (w : Coord), DifferentiableAt ℝ u (D w) →
        ∑ μ, a' μ (w 3 • fderiv ℝ (fun v => M (coords ψ x) (u (D v))) w (Pi.single μ 1)) +
            b' (M (coords ψ x) (u (D w))) =
          N (coords ψ x) (∑ μ, a μ (D w 3 • fderiv ℝ u (D w) (Pi.single μ 1)) + b (u (D w))) := by
  have key := coefficient_chart_change hφ hψ hxφ hxψ h h' hM hN hL
  have hz := coords_mem_domain hxψ
  have hzφ : param ψ (coords ψ x) ∈ φ.source := (param_coords hxψ).symm ▸ hxφ
  have hJ3 : ∀ j : Fin 3, chartJacobian ψ φ (coords ψ x) j.castSucc 3 = 0 :=
    chartJacobian_castSucc hψ hφ hz h'.1.2 hzφ
  have hpos := chartJacobian_pos hφ hψ hxφ hxψ h'.1.2
  let D : Coord ≃L[ℝ] Coord := ContinuousLinearEquiv.equivOfInverse
    (fderivWithin ℝ (coords φ ∘ param ψ) (domain ψ ∩ param ψ ⁻¹' φ.source) (coords ψ x))
    (fderivWithin ℝ (coords ψ ∘ param φ) (domain φ ∩ param φ ⁻¹' ψ.source) (coords φ x))
    (DFunLike.congr_fun (fderivWithin_comp_fderivWithin hφ hψ hxφ hxψ))
    (DFunLike.congr_fun (fderivWithin_comp_fderivWithin hψ hφ hxψ hxφ))
  have hD : ∀ μ ν, D (Pi.single μ 1) ν = chartJacobian ψ φ (coords ψ x) μ ν := fun _ _ => rfl
  have hD3 : ∀ w, D w 3 = chartJacobian ψ φ (coords ψ x) 3 3 * w 3 := fun w => by
    have h1 := congrFun (clm_apply_eq_sum (D : Coord →L[ℝ] Coord) w) 3
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe, hD,
      Fin.sum_univ_castSucc, hJ3, mul_zero, Finset.sum_const_zero, zero_add] at h1
    exact h1.trans (mul_comm _ _)
  refine ⟨D, hasFDerivWithinAt_coords_param hφ hψ hz hzφ, fun w => ?_, fun u w hu => ?_⟩
  · rw [hD3, mul_pos_iff_of_pos_left hpos]
  · have h1 : ∀ μ, fderiv ℝ (fun v => M (coords ψ x) (u (D v))) w (Pi.single μ 1) =
        ∑ ν, chartJacobian ψ φ (coords ψ x) μ ν • M (coords ψ x) (fderiv ℝ u (D w)
          (Pi.single ν 1)) := fun μ => by
      have h2 : HasFDerivAt (fun v => M (coords ψ x) (u (D v)))
          (((M (coords ψ x) : V →L[ℝ] V) ∘L fderiv ℝ u (D w)) ∘L (D : Coord →L[ℝ] Coord)) w :=
        (M (coords ψ x)).hasFDerivAt.comp w (hu.hasFDerivAt.comp w D.hasFDerivAt)
      rw [h2.fderiv, ContinuousLinearMap.comp_apply, clm_apply_eq_sum]
      rfl
    simp only [h1, (key _).1, map_add, map_smul, map_sum, hD3]
    congr 1
    rw [← Finset.smul_sum, Finset.sum_comm]
    simp only [(key _).2, Finset.smul_sum, smul_smul, mul_comm]

/-- **The indicial family in another chart.**  If `L` and `L'` are the expressions of one operator
in the charts `φ` and `ψ`, with the fibres identified by `M` and `N`, then `λ a³ + b` changes by
these isomorphisms at a common boundary point. -/
theorem indicial_chart_change (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hxφ : x ∈ φ.source) (hxψ : x ∈ ψ.source)
    (h : IsNormalOperator φ L (coords φ x) a b) (h' : IsNormalOperator ψ L' (coords ψ x) a' b')
    (hM : ContDiffOn ℝ 1 (fun z => (M z : V →L[ℝ] V)) (domain ψ))
    (hN : ContinuousOn (fun z => (N z : F →L[ℝ] F)) (domain ψ))
    (hL : ∀ u : Coord → V, ∀ z ∈ domain ψ, 0 < z 3 → param ψ z ∈ φ.source →
      DifferentiableAt ℝ u (coords φ (param ψ z)) →
      L' (fun w => M w (u (coords φ (param ψ w)))) z = N z (L u (coords φ (param ψ z)))) (lam : ℝ) :
    lam • a' 3 + b' = (N (coords ψ x) : F →L[ℝ] F) ∘L (lam • a 3 + b) ∘L
      ((M (coords ψ x)).symm : V →L[ℝ] V) := by
  have hz := coords_mem_domain hxψ
  have hJ3 : ∀ j : Fin 3, chartJacobian ψ φ (coords ψ x) j.castSucc 3 = 0 :=
    chartJacobian_castSucc hψ hφ hz h'.1.2 ((param_coords hxψ).symm ▸ hxφ)
  ext q
  obtain ⟨p, rfl⟩ := (M (coords ψ x)).surjective q
  obtain ⟨h1, h2⟩ := coefficient_chart_change hφ hψ hxφ hxψ h h' hM hN hL p
  have h3 := h2 3
  simp only [Fin.sum_univ_castSucc, hJ3, zero_smul, Finset.sum_const_zero, zero_add] at h3
  have h4 := smul_right_injective F (chartJacobian_pos hφ hψ hxφ hxψ h'.1.2).ne' h3
  simp [h1, show a' 3 (M (coords ψ x) p) = _ from h4]

end FurtherTheorems.NahmPole

end
