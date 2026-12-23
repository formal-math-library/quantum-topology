/-
Gauge transformations between fields with Nahm poles.
-/
import Canon.Lemmas.Gauge.NahmPole.AdaptedAtlas
import Canon.Lemmas.FurtherNotions.NahmPole.GaugeEquivalence

/-!
# Gauge transformations between fields with Nahm poles

The connections of fields with Nahm poles are less singular than `1 / y`.  So a gauge transformation
`h` between such fields that tends to the identity at the boundary has `y dh → 0` there as well.

## Main results

* `FurtherNotions.NahmPole.tendsto_smul_connectionIn`: the connection is less singular than `1 / y`, in
  every chart and every trivialisation.
* `FurtherNotions.NahmPole.isGaugeEquivalent_iff_of_isNahmPole`: gauge equivalence of such fields.
-/

open Set Filter Gauge KapustinWitten
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.NahmPole

universe w

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W} {t t' : Fin 3 → 𝔸} {F F' : Fields P} {x : W}

/-- The coordinates of the interior points near `x` tend to those of `x`. -/
theorem tendsto_coords_comap (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hx : x ∈ ψ.source)
    {N : Set W} (hN : N ∈ 𝓝 x) :
    Tendsto (fun y : interiorOpens W => coords ψ y) (comap Subtype.val (𝓝 x))
      (𝓝[domain ψ ∩ param ψ ⁻¹' N] coords ψ x) := by
  refine tendsto_nhdsWithin_iff.2 ⟨((contMDiffOn_coords hψ).continuousOn.continuousAt
    (ψ.open_source.mem_nhds hx)).tendsto.comp tendsto_comap, ?_⟩
  filter_upwards [preimage_mem_comap (ψ.open_source.mem_nhds hx), preimage_mem_comap hN]
    with y hy hyN
  exact ⟨coords_mem_domain hy, by rwa [mem_preimage, param_coords hy]⟩

/-- A function that is smooth up to the boundary and its derivatives have limits at the boundary. -/
theorem exists_tendsto_coords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Coord → E}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hx : x ∈ ψ.source) {N : Set W} (hN : IsOpen N)
    (hxN : x ∈ N) (hf : ContDiffOn ℝ ∞ f (domain ψ ∩ param ψ ⁻¹' N)) :
    (∃ a, Tendsto (fun y : interiorOpens W => f (coords ψ y)) (comap Subtype.val (𝓝 x)) (𝓝 a)) ∧
      ∃ L : Coord →L[ℝ] E, Tendsto (fun y : interiorOpens W =>
        fderivWithin ℝ f (domain ψ ∩ param ψ ⁻¹' N) (coords ψ y)) (comap Subtype.val (𝓝 x))
          (𝓝 L) := by
  have hxd : coords ψ x ∈ domain ψ ∩ param ψ ⁻¹' N :=
    ⟨coords_mem_domain hx, by rwa [mem_preimage, param_coords hx]⟩
  have hu : UniqueDiffOn ℝ (domain ψ ∩ param ψ ⁻¹' N) := fun z hz => (uniqueDiffWithinAt_inter'
    (((contMDiffOn_param hψ).continuousOn z hz.1).preimage_mem_nhdsWithin
      (hN.mem_nhds hz.2))).2 (uniqueDiffOn_domain ψ z hz.1)
  have hl := tendsto_coords_comap hψ hx (hN.mem_nhds hxN)
  exact ⟨⟨_, (hf.continuousOn _ hxd).tendsto.comp hl⟩,
    ⟨_, ((hf.continuousOn_fderivWithin hu (by simp)) _ hxd).tendsto.comp hl⟩⟩

/-- The coordinate `y` tends to zero at a boundary point. -/
theorem tendsto_coords_three (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hxφ : x ∈ φ.source)
    (hx : x ∈ (𝓡∂ 4).boundary W) :
    Tendsto (fun y : interiorOpens W => coords φ y 3) (comap Subtype.val (𝓝 x)) (𝓝 0) := by
  have h0 : coords φ x 3 = 0 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) (nonneg_of_mem_domain (coords_mem_domain hxφ))
    have h' := (param_mem_interior_iff hφ (coords_mem_domain hxφ)).2 h
    rw [param_coords hxφ, ← ModelWithCorners.compl_boundary] at h'
    exact h' hx
  rw [← h0]
  exact ((continuous_apply 3).tendsto _).comp
    ((tendsto_coords_comap hφ hxφ univ_mem).mono_right nhdsWithin_le_nhds)

/-- The connection is less singular than `1 / y` in the charts of the boundary condition. -/
theorem tendsto_smul_connectionIn_of_isPoleChart {ε : ℝ} (hε : 0 < ε) {i : P.ι}
    (h : IsPoleChart g o t F ε φ i) (hx : x ∈ (𝓡∂ 4).boundary W) (hxφ : x ∈ φ.source) (μ : Fin 4) :
    Tendsto (fun y : interiorOpens W => coords φ y 3 • F.connectionIn φ i (coords φ y) μ)
      (comap Subtype.val (𝓝 x)) (𝓝 0) := by
  obtain ⟨u, v, e, C, ⟨⟨hφ, -⟩, -, hi⟩, ⟨hu, hv, huv⟩, -, hb⟩ := h
  have hd : domain φ ∩ param φ ⁻¹' univ = domain φ := inter_univ _
  have h3 := tendsto_coords_three hφ hxφ hx
  obtain ⟨⟨a, ha⟩, L, hL⟩ := exists_tendsto_coords hφ hxφ isOpen_univ (mem_univ x) (hd ▸ hu)
  obtain ⟨⟨b, hb'⟩, -⟩ := exists_tendsto_coords hφ hxφ isOpen_univ (mem_univ x) (hd ▸ hv)
  have hpos : ∀ᶠ y : interiorOpens W in comap Subtype.val (𝓝 x),
      coords φ y ∈ domain φ ∧ 0 < coords φ y 3 := by
    filter_upwards [preimage_mem_comap (φ.open_source.mem_nhds hxφ)] with y hy
    exact ⟨coords_mem_domain hy,
      (param_mem_interior_iff hφ (coords_mem_domain hy)).1 (by rw [param_coords hy]; exact y.2)⟩
  have hdu : Tendsto (fun y : interiorOpens W => coords φ y 3 •
      fderiv ℝ u (coords φ y) (Pi.single μ 1)) (comap Subtype.val (𝓝 x)) (𝓝 0) := by
    have h4 := h3.smul ((ContinuousLinearMap.apply ℝ 𝔸 (Pi.single μ 1 : Coord)).continuous.tendsto
      L |>.comp hL)
    rw [zero_smul] at h4
    refine h4.congr' ?_
    filter_upwards [hpos] with y hy
    have hn : domain φ ∩ param φ ⁻¹' univ ∈ 𝓝 (coords φ y) := by
      rw [hd]
      exact mem_of_superset ((isOpen_domain_inter_pos φ).mem_nhds hy) inter_subset_left
    show _ • fderivWithin ℝ u _ _ _ = _
    rw [fderivWithin_of_mem_nhds hn]
  have hA : Tendsto (fun y : interiorOpens W => coords φ y 3 •
      (v (coords φ y) * F.connectionIn φ i (coords φ y) μ * u (coords φ y) +
        v (coords φ y) * fderiv ℝ u (coords φ y) (Pi.single μ 1))) (comap Subtype.val (𝓝 x))
          (𝓝 0) := by
    have h4 := (h3.rpow_const (p := ε) (Or.inr hε.le)).const_mul C
    rw [Real.zero_rpow hε.ne', mul_zero] at h4
    refine squeeze_zero_norm' ?_ h4
    filter_upwards [hpos] with y hy
    rw [norm_smul, Real.norm_of_nonneg hy.2.le]
    refine (mul_le_mul_of_nonneg_left (hb _ hy.1 hy.2 μ).1 hy.2.le).trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_one_add' hy.2.le (by simpa using hε.ne'), add_sub_cancel]
  have h5 := ((ha.mul hA).mul hb').sub (hdu.mul hb')
  simp only [mul_zero, zero_mul, sub_zero] at h5
  refine h5.congr' ?_
  filter_upwards [hpos] with y hy
  obtain ⟨-, -, h6, -⟩ := huv _ hy.1
  rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ← smul_sub]
  congr 1
  rw [mul_add, add_mul, mul_assoc (v _), ← mul_assoc (u _), h6, one_mul, ← mul_assoc (u _), h6,
    one_mul, mul_assoc (F.connectionIn _ _ _ _), h6, mul_one, add_sub_cancel_right]

/-- **The connection is less singular than `1 / y`** in every chart and every trivialisation. -/
theorem tendsto_smul_connectionIn (hF : IsNahmPole g o t F)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hx : x ∈ (𝓡∂ 4).boundary W) (hxψ : x ∈ ψ.source)
    {j : P.ι} (hj : x ∈ P.baseSet j) (μ : Fin 4) :
    Tendsto (fun y : interiorOpens W => coords ψ y 3 • F.connectionIn ψ j (coords ψ y) μ)
      (comap Subtype.val (𝓝 x)) (𝓝 0) := by
  obtain ⟨ε, hε, h⟩ := hF.exists_isPoleChart
  obtain ⟨φ, i, hxφ, hφ⟩ := h x hx
  have hφm := hφ.isOrientedChart.1
  have hxi := hφ.source_subset hxφ
  have hpos : ∀ᶠ y : interiorOpens W in comap Subtype.val (𝓝 x), ((y : W) ∈ ψ.source ∧
      0 < coords ψ y 3) ∧ (y : W) ∈ φ.source ∧ (y : W) ∈ P.baseSet i ∧ (y : W) ∈ P.baseSet j := by
    filter_upwards [preimage_mem_comap (ψ.open_source.mem_nhds hxψ),
      preimage_mem_comap (φ.open_source.mem_nhds hxφ),
      preimage_mem_comap ((P.isOpen_baseSet j).mem_nhds hj)] with y hy hyφ hyj
    exact ⟨⟨hy, (param_mem_interior_iff hψ (coords_mem_domain hy)).1 (by
      rw [param_coords hy]; exact y.2)⟩, hyφ, hφ.source_subset hyφ, hyj⟩
  -- the normal coordinates of the two charts are comparable
  have := (𝓡∂ 4).locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 4) W
  obtain ⟨K, hK, hxK, hKs⟩ := exists_compact_subset (ψ.open_source.inter φ.open_source) ⟨hxψ, hxφ⟩
  obtain ⟨c, _, hc, -, hcK⟩ := exists_mul_le_coords_le_mul hψ hφm
    (hK.image_of_continuousOn ((contMDiffOn_coords hψ).continuousOn.mono fun y hy => (hKs hy).1))
    (by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨coords_mem_domain (hKs hy).1, ?_⟩
      rw [mem_preimage, param_coords (hKs hy).1]
      exact (hKs hy).2)
  have h1 (ν) : Tendsto (fun y : interiorOpens W =>
      coords ψ y 3 • F.connectionIn φ i (coords φ y) ν) (comap Subtype.val (𝓝 x)) (𝓝 0) := by
    have h2 := (tendsto_smul_connectionIn_of_isPoleChart hε hφ hx hxφ ν).norm.const_mul c⁻¹
    rw [norm_zero, mul_zero] at h2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [preimage_mem_comap (mem_interior_iff_mem_nhds.1 hxK), hpos] with y hy hy'
    have h3 := (hcK _ (mem_image_of_mem _ hy)).1
    rw [param_coords hy'.1.1] at h3
    rw [norm_smul, norm_smul, ← mul_assoc, Real.norm_of_nonneg hy'.1.2.le,
      Real.norm_of_nonneg ((mul_pos hc hy'.1.2).le.trans h3)]
    exact mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ hc).2 h3) (norm_nonneg _)
  -- the change of charts
  obtain ⟨-, L, hL⟩ := exists_tendsto_coords hψ hxψ φ.open_source hxφ
    (contDiffOn_coords_param hψ hφm)
  have h4 : Tendsto (fun y : interiorOpens W => coords ψ y 3 • F.connectionIn ψ i (coords ψ y) μ)
      (comap Subtype.val (𝓝 x)) (𝓝 0) := by
    have h5 := tendsto_finsetSum Finset.univ fun ν _ => ((((continuous_apply ν).comp
      (ContinuousLinearMap.apply ℝ Coord (Pi.single μ 1 : Coord)).continuous).tendsto L).comp
        hL).smul (h1 ν)
    simp only [smul_zero, Finset.sum_const_zero] at h5
    refine h5.congr' ?_
    filter_upwards [hpos] with y hy
    have h6 : F.connectionIn ψ i (coords ψ y) μ = ∑ ν, fderivWithin ℝ (coords φ ∘ param ψ)
        (domain ψ ∩ param ψ ⁻¹' φ.source) (coords ψ y) (Pi.single μ 1) ν •
          F.connectionIn φ i (coords φ (param ψ (coords ψ y))) ν :=
      component_eq_sum (F.connection.form i) hψ hφm (coords_mem_domain hy.1.1) hy.1.2
        (by rw [param_coords hy.1.1]; exact hy.2.1) μ
    rw [h6, param_coords hy.1.1, Finset.smul_sum]
    exact Finset.sum_congr rfl fun ν _ => smul_comm _ _ _
  -- the change of trivialisations
  obtain ⟨⟨a, ha⟩, L', hL'⟩ := exists_tendsto_coords hψ hxψ
    ((P.isOpen_baseSet i).inter (P.isOpen_baseSet j)) ⟨hxi, hj⟩ (contDiffOn_transition_param hψ i j)
  obtain ⟨⟨b, hb⟩, -⟩ := exists_tendsto_coords hψ hxψ
    ((P.isOpen_baseSet j).inter (P.isOpen_baseSet i)) ⟨hj, hxi⟩ (contDiffOn_transition_param hψ j i)
  have h7 := ((hb.mul h4).mul ha).add (hb.mul ((tendsto_coords_three hψ hxψ hx).smul
    (((ContinuousLinearMap.apply ℝ 𝔸 (Pi.single μ 1 : Coord)).continuous.tendsto L').comp hL')))
  simp only [zero_smul, mul_zero, zero_mul, add_zero] at h7
  refine h7.congr' ?_
  filter_upwards [hpos] with y hy
  have h8 := connectionIn_change F hψ (coords_mem_domain hy.1.1) hy.1.2 (i := j) (j := i)
    (by rw [param_coords hy.1.1]; exact hy.2.2.2) (by rw [param_coords hy.1.1]; exact hy.2.2.1) μ
  rw [h8, smul_add, mul_smul_comm, smul_mul_assoc, mul_smul_comm]
  rfl

variable [CompleteSpace 𝔸]

/-- **Gauge equivalence of fields with Nahm poles**: the gauge transformations between them that
tend to the identity at the boundary have `y dh → 0` there. -/
theorem isGaugeEquivalent_iff_of_isNahmPole (hF : IsNahmPole g o t F) (hF' : IsNahmPole g o t' F') :
    IsGaugeEquivalent F F' ↔ ∃ h : (interiorBundle P).IsomorphismOn (interiorBundle P) univ,
      Carries h F F' ∧ ∀ i, ∀ x ∈ P.baseSet i ∩ (𝓡∂ 4).boundary W,
        Tendsto (h.toFun i i) (comap Subtype.val (𝓝 x)) (𝓝 1) := by
  refine ⟨fun ⟨h, h1, h2⟩ => ⟨h, h1, fun i x hx => (h2 i x hx).1⟩, fun ⟨h, h1, h2⟩ =>
    h1.isGaugeEquivalent fun x hx => ?_⟩
  refine isTrivialAt_iff.2 fun i hi => ⟨h2 i x ⟨hi, hx⟩, fun φ hφ hxφ μ => ?_⟩
  have h3 := ((h2 i x ⟨hi, hx⟩).mul (tendsto_smul_connectionIn hF' hφ hx hxφ hi μ)).sub
    ((tendsto_smul_connectionIn hF hφ hx hxφ hi μ).mul (h2 i x ⟨hi, hx⟩))
  rw [mul_zero, zero_mul, sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [preimage_mem_comap (φ.open_source.mem_nhds hxφ),
    preimage_mem_comap ((P.isOpen_baseSet i).mem_nhds hi)] with y hy hyi
  obtain ⟨hpos, h4, h5⟩ := readIn_coords hφ h hy hyi
  have hp : param φ (coords φ y) ∈ P.baseSet i := by rwa [param_coords hy]
  obtain ⟨-, -, -, h6, -⟩ := readIn_toFun h hφ (coords_mem_domain hy) hpos hp
  rw [← h5, (Carries.connectionIn_higgsIn h1 hφ (coords_mem_domain hy) hpos hp μ).1, ← h4,
    mul_smul_comm, smul_mul_assoc, ← smul_sub]
  congr 1
  rw [mul_add, mul_assoc (Ring.inverse _), ← mul_assoc, h6, one_mul, ← mul_assoc, h6, one_mul,
    add_sub_cancel_left]

end FurtherNotions.NahmPole

end
