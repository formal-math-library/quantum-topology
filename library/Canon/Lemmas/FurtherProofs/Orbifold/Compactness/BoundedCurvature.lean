/-
Connections with bounded curvature on a closed orbifold are close to each other modulo gauge
transformations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.BoundedCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.FibreMean
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Patching
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Tame
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Between
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Connections with bounded curvature

Connections with bounded curvature are small in gauges on small balls of the manifold over an
orbifold, of a size which depends only on the bound.  Along an ultrafilter these gauges converge at
the centre of the ball, so the sections which carry the connections to each other have means over
the fibres without zeros.  This gives gauges on the orbifold.  The transition functions between them
have bounded derivatives, so they converge along ultrafilters, and the gauges can be patched.  So a
family of connections with bounded curvature on a closed orbifold is Cauchy along every ultrafilter,
for the uniform distance modulo gauge transformations.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_gauge_near_point`: gauges near a point.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_gauge_of_curvature_le`: the gauge
  transformations.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n}

/-- Moves which keep a point nearly keep values there which are close to one. -/
private theorem norm_along_sub_le (F : QuaternionBundle T) {m : Move I M} {y : Cover I M}
    (hm : move m y = y) (s : Cover I M → ℍ[ℝ]) : ‖F.along m s y - s y‖ ≤ 2 * ‖s y - 1‖ := by
  have h1 (k : T.cover.Index) (z : Cover I M) : F.cover.turn k z 1 = 1 := F.onCover.turn_one k z
  have h2 : F.along m s y - 1 = (F.cover.turn (T.cover.index y) y).symm
      (F.cover.turn (T.carry m (T.cover.index y)) (move m y) (s (move m y) - 1)) := by
    rw [map_sub, h1, map_sub, ← h1 (T.cover.index y) y, LinearIsometryEquiv.symm_apply_apply, h1]
    rfl
  have h3 : ‖F.along m s y - 1‖ = ‖s y - 1‖ := by
    rw [h2, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, hm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans_eq ?_
  rw [h3, norm_sub_rev 1, two_mul]

variable [I.Boundaryless] [T2Space M] {κ : Type*} {l : Ultrafilter κ}
  {B : κ → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {K ε : ℝ}

/-- **Gauges near a point** in which the connections with bounded curvature of a family are close to
each other, along an ultrafilter. -/
theorem exists_gauge_near_point (F : QuaternionBundle T) (hB : ∀ k, F.IsConnection (B k))
    (hK : ∀ᶠ k in l, ∀ i j x, ‖F.curvature (B k) i j x‖ ≤ K) (hε : 0 < ε) (x₀ : M) :
    ∃ U, IsOpen U ∧ x₀ ∈ U ∧ ∃ s ∈ l, ∀ k ∈ s, ∀ m ∈ s, ∃ u : M → ℍ[ℝ], ∀ x ∈ U,
      (F.IsSmoothAt u x ∧ ‖u x‖ = 1) ∧ ‖F.gaugeTransform u (B k) x - B m x‖ ≤ ε := by
  borelize E
  set y : Cover I M := lift x₀ with hy
  obtain ⟨O, D, hO, hyO, -, hOu⟩ := F.onCover.exists_gauge_near_point y K
    (show 0 < ε / 4 by positivity)
  obtain ⟨U, hU, hxU, hmean⟩ := T.exists_fibreMean (V := ℍ[ℝ]) x₀ (hO.mem_nhds hyO) (ε / 2)
  set s₀ : Set κ := {k | ∀ i j x, ‖F.curvature (B k) i j x‖ ≤ K}
  choose! u hu using fun (k : κ) (hk : k ∈ s₀) => hOu (B k ∘ proj)
    (isConnection_comp_proj_iff.2 (hB k)) fun i j z => by
      rw [curvature_proj ((hB k).1.isDiffAt _)]
      exact hk i j _
  -- the values at the point converge
  obtain ⟨q, -, hq⟩ := (isCompact_sphere (0 : ℍ[ℝ]) 1).ultrafilter_le_nhds (l.map fun k => u k y)
    (le_principal_iff.2 (Ultrafilter.mem_map.2 (mem_of_superset hK fun k hk =>
      mem_sphere_zero_iff_norm.2 (hu k hk y hyO).1.2)))
  refine ⟨U, hU, hxU, s₀ ∩ (fun k => u k y) ⁻¹' Metric.ball q (1 / 16),
    inter_mem hK (hq (Metric.ball_mem_nhds q (by norm_num))), fun k hk m hm => ?_⟩
  have h0 {p : ℍ[ℝ]} (hp : ‖p‖ = 1) : p ≠ 0 := norm_ne_zero_iff.1 (by simp [hp])
  have hs (z : Cover I M) (hz : z ∈ O) : F.onCover.IsSmoothAt (fun z => u k z * (u m z)⁻¹) z ∧
      ‖u k z * (u m z)⁻¹‖ = 1 ∧ ‖F.onCover.defect (B k ∘ proj) (B m ∘ proj)
        (fun z => u k z * (u m z)⁻¹) z‖ ≤ ε / 2 := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hu k hk.1 z hz
    obtain ⟨⟨h4, h5⟩, h6⟩ := hu m hm.1 z hz
    refine ⟨InstantonKnot.QuaternionBundle.isSmoothAt_mul h1
      (InstantonKnot.QuaternionBundle.isSmoothAt_inv h4 (h0 h5)), by simp [h2, h5], ?_⟩
    rw [InstantonKnot.QuaternionBundle.norm_defect_mul_inv h1 h2 h4 h5]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (D z) _).trans ?_
    rw [norm_sub_rev] at h6
    linarith
  set G := F.between (hB k) (hB m) with hG
  have hd (z : Cover I M) : G.cover.gradient (fun z => u k z * (u m z)⁻¹) z =
      F.onCover.defect (B k ∘ proj) (B m ∘ proj) (fun z => u k z * (u m z)⁻¹) z := congrFun
        (InstantonKnot.QuaternionBundle.gradient_between (isConnection_comp_proj_iff.2 (hB k))
          (isConnection_comp_proj_iff.2 (hB m)) _) z
  have hj (j : Move I M) (hj : move j y = y) :
      ‖G.along j (fun z => u k z * (u m z)⁻¹) y - u k y * (u m y)⁻¹‖ ≤ 1 / 4 := by
    have h1 := F.norm_along_sub_le hj fun z => u k z * (u m z)⁻¹
    have h2 : u k y * (u m y)⁻¹ - 1 = (u k y - u m y) * (u m y)⁻¹ := by
      rw [sub_mul, mul_inv_cancel₀ (h0 (hu m hm.1 y hyO).1.2)]
    have h3 := norm_sub_le_norm_sub_add_norm_sub (u k y) q (u m y)
    have h4 := mem_ball_iff_norm.1 hk.2
    have h5 := mem_ball_iff_norm.1 hm.2
    rw [norm_sub_rev] at h5
    rw [h2, norm_mul, norm_inv, (hu m hm.1 y hyO).1.2, inv_one, mul_one] at h1
    exact h1.trans (by linarith)
  obtain ⟨f, hf, hfU⟩ := hmean G (fun z => u k z * (u m z)⁻¹)
    (fun z hz => ⟨(hs z hz).1, (hs z hz).2.1, (hd z).symm ▸ (hs z hz).2.2⟩) fun j _ => hj j
  refine ⟨fun x => ‖f x‖⁻¹ • f x, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hfU x hx
  have hfx : F.IsSmoothAt f x := hf.isSmoothAt x
  have h3 : f x ≠ 0 := norm_ne_zero_iff.1 ((lt_of_lt_of_le (by norm_num) h1).ne')
  have h4 : ‖‖f x‖⁻¹ • f x‖ = 1 := by simp [norm_smul, h3]
  refine ⟨⟨(isSmoothAt_inv_norm_smul hfx h3).2, h4⟩, (norm_gaugeTransform_sub (F := F) (A := B k)
    (B := B m) (f := fun x => ‖f x‖⁻¹ • f x) h4).trans_le ((norm_defect_inv_norm_smul_le hfx h3
      ((hB k).2 x) ((hB m).2 x)).trans ?_)⟩
  rw [gradient_between] at h2
  have h5 : ‖f x‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (lt_of_lt_of_le (by norm_num) h1) two_pos, ← one_div]
    exact h1
  linarith [mul_le_mul h5 h2 (norm_nonneg _) two_pos.le]

/-- **Connections with bounded curvature** are close to each other modulo gauge transformations,
along an ultrafilter. -/
theorem exists_gauge_of_curvature_le [CompactSpace M] (F : QuaternionBundle T)
    (hB : ∀ k, F.IsConnection (B k)) (hK : ∀ᶠ k in l, ∀ i j x, ‖F.curvature (B k) i j x‖ ≤ K)
    (hε : 0 < ε) : ∃ s ∈ l, ∀ k ∈ s, ∀ m ∈ s, ∃ g ∈ F.gaugeGroup,
      ∀ x, ‖F.gaugeTransform g (B k) x - B m x‖ ≤ ε := by
  classical
  borelize E M
  choose U hUo hxU s hs hsU using F.exists_gauge_near_point hB hK (show 0 < ε / 8 by positivity)
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U fun x => (hUo x).mem_nhds (hxU x)
  obtain ⟨f, hf, hfU⟩ := exists_smoothPartition I isClosed_univ (fun i : t => U i)
    (fun i => hUo i) fun x _ => by
      have h1 : x ∈ ⋃ i ∈ t, U i := ht ▸ trivial
      obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 h1
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hx⟩
  set w : t → M → ℝ := fun i => f i
  have hw0 (i : t) (x : M) : 0 ≤ w i x := f.nonneg i x
  have hwU (i : t) : tsupport (w i) ⊆ U i := hfU i
  have hw1 (x : M) : ∑ i, w i x = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact f.sum_eq_one (mem_univ x)
  -- the derivatives of the partition are bounded
  obtain ⟨W, hW⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun x => ∑ i, ‖(MetricBundle.trivial T ℝ).gradient (w i) x‖)
    (continuous_finsetSum _ fun i _ => continuous_iff_continuousAt.2 fun x =>
      ((MetricBundle.isSmooth_trivial.2 (hf i)).isSmoothAt
        x).gradient.continuousAt_norm).continuousOn
  set δ : ℝ := min (1 / 2) (ε / (4 * (|W| + 1))) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  -- the gauges
  set s₀ : Set κ := ⋂ i : t, s i
  have hs₀ : s₀ ∈ l := iInter_mem.2 fun i => hs i
  obtain ⟨q, hq⟩ := l.nonempty_of_mem hs₀
  choose! u hu using fun (i : t) (k : κ) (hk : k ∈ s₀) =>
    hsU i k (mem_iInter.1 hk i) q (mem_iInter.1 hq i)
  have h0 {p : ℍ[ℝ]} (hp : ‖p‖ = 1) : p ≠ 0 := norm_ne_zero_iff.1 (by simp [hp])
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun x => ‖B q x‖)
    (continuous_iff_continuousAt.2 fun x =>
      ((hB q).1.isSmoothAt x).continuousAt_norm).continuousOn
  -- the transition functions
  have htrans (i j : t) : ∃ s ∈ l, ∀ k ∈ s, ∀ m ∈ s, ∀ x ∈ tsupport (w i) ∩ tsupport (w j),
      ‖(u i k x)⁻¹ * u j k x - (u i m x)⁻¹ * u j m x‖ ≤ δ := by
    have key (x : M) (hx : x ∈ tsupport (w i) ∩ tsupport (w j)) : ∃ V ∈ 𝓝 x, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
        ∀ᶠ k in (l : Filter κ), (∀ y ∈ V, F.IsSmoothAt (fun y => (u i k y)⁻¹ * u j k y) y ∧
          ‖(u i k y)⁻¹ * u j k y‖ₑ ≤ C) ∧ eLpNorm (F.gradient fun y => (u i k y)⁻¹ * u j k y)
            (n + 2) (T.volume.restrict V) ≤ C := by
      obtain ⟨V', hV', hVfin⟩ := T.volume.finiteAt_nhds x
      obtain ⟨V, hVs, hVo, hxV⟩ := mem_nhds_iff.1 (inter_mem hV'
        (((hUo i).inter (hUo j)).mem_nhds ⟨hwU i hx.1, hwU j hx.2⟩))
      refine ⟨V, hVo.mem_nhds hxV, (T.volume.restrict V) univ ^ (n + 2 : ℝ≥0∞).toReal⁻¹ *
        ENNReal.ofReal (2 * (D + ε / 8)) + 1, ?_, ?_⟩
      · have hV : (T.volume.restrict V) univ ≠ ⊤ := by
          rw [Measure.restrict_apply_univ]
          exact ((measure_mono fun y hy => (hVs hy).1).trans_lt hVfin).ne
        exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
          (by positivity) hV) ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩
      filter_upwards [hs₀] with k hk
      have h2 (y : M) (hy : y ∈ V) := hu i k hk y (hVs hy).2.1
      have h3 (y : M) (hy : y ∈ V) := hu j k hk y (hVs hy).2.2
      refine ⟨fun y hy => ⟨isSmoothAt_mul (isSmoothAt_inv (h2 y hy).1.1 (h0 (h2 y hy).1.2))
        (h3 y hy).1.1, le_trans (le_of_eq ?_) le_add_self⟩, ?_⟩
      · rw [← ofReal_norm, norm_mul, norm_inv, (h2 y hy).1.2, (h3 y hy).1.2]
        simp
      refine (eLpNorm_le_of_ae_bound ?_).trans le_self_add
      filter_upwards [ae_restrict_mem hVo.measurableSet] with y hy
      have h4 := hD y (mem_univ y)
      rw [norm_norm] at h4
      refine (norm_gradient_transition_le (A := B k) (h2 y hy).1.1 (h2 y hy).1.2 (h3 y hy).1.1
        (h3 y hy).1.2).trans ?_
      linarith [(h2 y hy).2, (h3 y hy).2,
        norm_le_norm_add_norm_sub' (F.gaugeTransform (u i k) (B k) y) (B q y),
        norm_le_norm_add_norm_sub' (F.gaugeTransform (u j k) (B k) y) (B q y)]
    obtain ⟨s, hs, h⟩ := F.exists_forall_enorm_sub_le (p := n + 2)
      (by exact_mod_cast (by lia : 1 < n + 2)) (by exact_mod_cast (by lia : n < n + 2))
      (by norm_num) ((isClosed_tsupport (w i)).inter (isClosed_tsupport (w j))).isCompact key
      (ENNReal.ofReal_pos.2 hδ0)
    refine ⟨s, hs, fun k hk m hm x hx => ?_⟩
    have h1 := h k hk m hm x hx
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hδ0.le] at h1
  choose s' hs' hsδ using htrans
  refine ⟨s₀ ∩ ⋂ i, ⋂ j, s' i j, inter_mem hs₀ (iInter_mem.2 fun i => iInter_mem.2 (hs' i)),
    fun k hk m hm => ?_⟩
  obtain ⟨g, hg, h⟩ := exists_gauge_of_pieces (F := F) (A := B k) (B := B m) (w := w) (δ := δ)
    (u := fun i => u i k) (v := fun i => u i m) (hB k).2 (hB m).2 (fun i => ⟨hf i, hw0 i⟩) hw1
    (fun i x hx => ⟨(hu i k hk.1 x (hwU i hx)).1, (hu i m hm.1 x (hwU i hx)).1⟩)
    (min_le_left _ _) fun i j => hsδ i j m (mem_iInter₂.1 hm.2 i j) k (mem_iInter₂.1 hk.2 i j)
  refine ⟨g, hg, fun x => (h x).trans ?_⟩
  have h1 : ∑ i, w i x * ‖F.gaugeTransform (u i k) (B k) x - F.gaugeTransform (u i m) (B m) x‖ ≤
      ε / 4 := by
    rw [← one_mul (ε / 4), ← hw1 x, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hx : x ∈ tsupport (w i)
    · refine mul_le_mul_of_nonneg_left ?_ (hw0 i x)
      have h2 := norm_sub_le_norm_sub_add_norm_sub (F.gaugeTransform (u i k) (B k) x) (B q x)
        (F.gaugeTransform (u i m) (B m) x)
      have h3 := (hu i m hm.1 x (hwU i hx)).2
      rw [norm_sub_rev] at h3
      linarith [(hu i k hk.1 x (hwU i hx)).2]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  have h2 : (∑ i, ‖(MetricBundle.trivial T ℝ).gradient (w i) x‖) * δ ≤ ε / 4 := by
    have h3 := min_le_right (1 / 2) (ε / (4 * (|W| + 1)))
    rw [← hδ, le_div_iff₀ (by positivity)] at h3
    have h4 := mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans ((hW x (mem_univ x)).trans (le_abs_self W))) hδ0.le
    linarith
  linarith

end FurtherProofs.Orbifold.QuaternionBundle
