/-
Filling in bubbles along a family of connections of a bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Energy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.ChangeError
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Cut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.LocalChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.SmallCutoff
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.FillFamily

/-!
# Filling in bubbles

The energy of a family of connections concentrates at finitely many points. The connections are
changed near these points, so that little energy is left there.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isCut_piece`: one point, in a gauge.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isCut_near`: one point.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isCut_of_finite`: all points.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

open PropertyP (FormSpace selfDualForm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {k : T.Index}

/-- Conjugate curvatures are conjugate in the gauges. -/
theorem norm_selfDualCurvature_localForm [BoundarylessManifold I M] {A A' : M → FormSpace}
    (hA : F.IsConnection A) (hA' : F.IsConnection A') {x : T.piece k} {v : ℍ[ℝ]} (hv : ‖v‖ = 1)
    (h : ∀ i j, F.curvature A' i j x = v⁻¹ * F.curvature A i j x * v) (i : Fin 3) :
    ‖PropertyP.selfDualCurvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A') i x‖ =
      ‖PropertyP.selfDualCurvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A) i x‖ := by
  have h1 (i j : Fin 4) :
      PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A') i j x =
        (F.turn k x v)⁻¹ * PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A)
          i j x * F.turn k x v := by
    simp only [← sum_turn_curvature (hA.1.isDiffAt _), ← sum_turn_curvature (hA'.1.isDiffAt _), h,
      F.turn_mul, turn_inv, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  simp only [PropertyP.selfDualCurvature, PropertyP.selfDual, h1, ← mul_add, ← add_mul, norm_mul,
    norm_inv, LinearIsometryEquiv.norm_map, hv, inv_one, one_mul, mul_one]

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M]

/-- **Filling in the bubble at a point, in a gauge.** -/
theorem exists_isCut_piece {κ : Type*} {l : Filter κ} {A : κ → M → FormSpace}
    (hA : ∀ n, F.IsConnection (A n)) {x : T.piece k}
    (hx : PropertyP.HasOuterExtension I (1 : TrivialGroup (T.piece k) → ℍ[ℝ]) x)
    (hann : ∀ ε > 0, ∃ V ∈ 𝓝 (x : M), ∀ W ∈ 𝓝 (x : M), ∀ᶠ n in l,
      ∫⁻ y in V \ W, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal ε)
    {K : Set (T.piece k)} (hK : K ∈ 𝓝 x) {Λ : ℝ} (hΛ : ∀ y ∈ K, y ≠ x → ∃ V ∈ 𝓝 (y : M),
      ∀ᶠ n in l, ∀ z ∈ V, ∀ i, ‖F.selfDualCurvature (A n) i z‖ ≤ Λ) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ D ∈ 𝓝 x, D ⊆ K ∧ ∀ᶠ n in l, ∀ A', F.IsConnection A' →
      (∀ y ∈ K, ∃ v : ℍ[ℝ], ‖v‖ = 1 ∧
        ∀ i j, F.curvature A' i j y = v⁻¹ * F.curvature (A n) i j y * v) →
      ∃ C, PropertyP.IsCut (q := (1 : TrivialGroup (T.piece k) → ℍ[ℝ]))
        (T.isLocalFrameOn_gaugeFrame k) 0 (F.localForm k A') C D η := by
  have ho : Topology.IsOpenEmbedding (Subtype.val : T.piece k → M) := (T.piece k).isOpenEmbedding'
  have := T.sigmaCompactSpace_piece k
  have he := T.isLocalFrameOn_gaugeFrame k
  have h1 : ∀ δ > 0, ∃ V ∈ 𝓝 x, ∀ W ∈ 𝓝 x, ∀ᶠ n in l, ∫⁻ y in V \ W, ENNReal.ofReal
      (PropertyP.energyDensity he (F.localForm k (A n)) y) ∂frameVolume (T.gaugeFrame k) ≤
        ENNReal.ofReal δ := fun δ hδ => by
    obtain ⟨V, hV, hVW⟩ := hann δ hδ
    refine ⟨Subtype.val ⁻¹' interior V, continuous_subtype_val.continuousAt.preimage_mem_nhds
      (interior_mem_nhds.2 hV), fun W hW => ?_⟩
    have h2 : IsOpen (Subtype.val '' interior W) := ho.isOpenMap _ isOpen_interior
    filter_upwards [hVW (Subtype.val '' interior W)
      (h2.mem_nhds (mem_image_of_mem _ (mem_interior_iff_mem_nhds.2 hW)))] with n hn
    refine (lintegral_mono_set (t := Subtype.val ⁻¹' (interior V \ Subtype.val '' interior W))
      fun y hy => ⟨hy.1, fun h => hy.2 (interior_subset
        (Subtype.val_injective.mem_set_image.1 h))⟩).trans ?_
    rw [setLIntegral_energyDensity_localForm (hA n) k
      (isOpen_interior.measurableSet.diff h2.measurableSet)]
    refine (lintegral_mono_set ?_).trans hn
    exact fun y hy => ⟨interior_subset hy.1.1, hy.1.2⟩
  have h2 : ∀ y ∈ K, y ≠ x → ∃ V ∈ 𝓝 y, ∀ᶠ n in l, ∀ z ∈ V, ∀ i,
      ‖PropertyP.selfDualCurvature he (F.localForm k (A n)) i z‖ ≤ 2 * Λ := fun y hy hyx => by
    obtain ⟨V, hV, hVn⟩ := hΛ y hy hyx
    refine ⟨Subtype.val ⁻¹' V, continuous_subtype_val.continuousAt.preimage_mem_nhds hV, ?_⟩
    filter_upwards [hVn] with n hn z hz i
    have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans (hn z hz 0)
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    refine (Finset.single_le_sum (f := fun i => ‖PropertyP.selfDualCurvature he
      (F.localForm k (A n)) i z‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans ?_
    rw [sum_norm_selfDualCurvature_localForm_sq (hA n), Fin.sum_univ_three]
    have h3 (i) := pow_le_pow_left₀ (norm_nonneg _) (hn z hz i) 2
    nlinarith [h3 0, h3 1, h3 2, sq_nonneg Λ]
  obtain ⟨D, hD, hDK, hcut⟩ := PropertyP.exists_isCut_near he 0
    (isTwist_trivialGroup (T.gaugeFrame k)) (fun n => isConnection_iff.1 (hA n) k) hx h1 hK h2 hη
  have hDU : ⋃ g : TrivialGroup (T.piece k), (fun y => g • y) '' D = D := by
    simp only [smul_trivialGroup, image_id', iUnion_const]
  rw [hDU] at hcut
  refine ⟨D, hD, hDK, ?_⟩
  filter_upwards [hcut] with n hn A' hA' hAA'
  refine hn (F.localForm k A') (isConnection_iff.1 hA' k) fun y hy => ?_
  obtain ⟨v, hv, h3⟩ := hAA' y hy
  refine ⟨?_, norm_selfDualCurvature_localForm (hA n) hA' hv h3⟩
  rw [energyDensity_localForm (hA'.1.isDiffAt _), energyDensity_localForm ((hA n).1.isDiffAt _)]
  simp [energyDensity, h3, hv]

/-- **Filling in the bubble at a point.** -/
theorem exists_isCut_near (P : Perturbation F) {𝓔 : (M → FormSpace) → M → ℝ≥0∞}
    (h𝓔 : F.IsEnergyPart 𝓔) {κ : Type*} {l : Filter κ}
    {A : κ → M → FormSpace} (hA : ∀ n, F.IsConnection (A n)) {x : M} (hx : F.HasOuterExtension x)
    (hann : ∀ ε > 0, ∃ V ∈ 𝓝 x, ∀ W ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V \ W, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal ε)
    {N : Set M} (hN : N ∈ 𝓝 x) {Λ : ℝ} (hΛ : ∀ y ∈ N, y ≠ x → ∃ V ∈ 𝓝 y, ∀ᶠ n in l, ∀ z ∈ V,
      ∀ i, ‖F.selfDualCurvature (A n) i z‖ ≤ Λ) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ D ∈ 𝓝 x, D ⊆ N ∧ ∀ᶠ n in l, ∀ A', F.IsConnection A' →
      (∀ y ∈ N, ∃ v : ℍ[ℝ], ‖v‖ = 1 ∧
        ∀ i j, F.curvature A' i j y = v⁻¹ * F.curvature (A n) i j y * v) →
      ∃ A'', F.IsCut 𝓔 (fun A => selfDualForm (F.selfDualCurvature A) + P.toFun A) A' A'' D η := by
  set k := T.index x
  have hxk : x ∈ T.source k := T.mem_source_index x
  set x' : T.piece k := ⟨x, hxk⟩
  have ho : Topology.IsOpenEmbedding (Subtype.val : T.piece k → M) := (T.piece k).isOpenEmbedding'
  have := T.sigmaCompactSpace_piece k
  have he := T.isLocalFrameOn_gaugeFrame k
  have : LocallyCompactSpace (T.piece k) := Manifold.locallyCompact_of_finiteDimensional I
  -- the sets
  obtain ⟨B, hBN, hBo, hxB, hB⟩ := hx.exists_isConnection (k := k)
    (inter_mem hN ((T.isOpen_source k).mem_nhds hxk)) inter_subset_right
  set ε : ℝ≥0∞ := η / 2 / (2 * (P.bound + P.majorant.bound) + 1)
  have hε : 0 < ε := ENNReal.div_pos (ENNReal.div_pos hη.ne' (by simp)).ne' (by finiteness)
  obtain ⟨Y, S, c, hY, hYx, hS, hSB, hYS, hc, hYd, hSε⟩ :=
    T.exists_small_cutoff (hBo.mem_nhds hxB) hε
  obtain ⟨O, hOY, hOo, hxO⟩ := mem_nhds_iff.1 hYx
  obtain ⟨K, hK, hKO, hKc⟩ := local_compact_nhds (x := x')
    (continuous_subtype_val.continuousAt.preimage_mem_nhds
      (inter_mem (hBo.mem_nhds hxB) (hOo.mem_nhds hxO)))
  -- the change in the gauge
  obtain ⟨D, hD, hDK, hcut⟩ := exists_isCut_piece hA hx.piece hann hK
    (fun y hy hyx => hΛ y (hBN (hKO hy).1).1 fun h => hyx (Subtype.ext h)) (ENNReal.half_pos hη.ne')
  refine ⟨Subtype.val '' D, ho.image_mem_nhds.2 hD, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hBN (hKO (hDK hy)).1).1
  filter_upwards [hcut] with n hn A' hA' hAA'
  obtain ⟨C, hC⟩ := hn A' hA' fun y hy => hAA' y (hBN (hKO hy).1).1
  have hDc : IsCompact D := hKc.of_isClosed_subset hC.isClosed hDK
  have hDc' : IsClosed (Subtype.val '' D) := (hDc.image continuous_subtype_val).isClosed
  obtain ⟨u, -, hu⟩ := hC.exists_gauge
  -- the change of the whole connection
  obtain ⟨A'', V, hA'', hAC, hV⟩ := hB (u := u) hA' hDc'
    (image_subset_iff.2 fun y hy => (hKO (hDK hy)).1) hC.isConnection
    fun y hy => hu y fun h => hy (mem_image_of_mem _ h)
  have hAC' (y) (hy : y ∈ D) (i) : F.localForm k A'' i =ᶠ[𝓝 y] C i := by
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (hBo.mem_nhds (hKO (hDK hy)).1)] with z hz using hAC z hz i
  refine ⟨A'', hA'', hDc', ⟨V, hV⟩, ?_, fun p hp U => ?_⟩
  · refine (lintegral_mono fun y => h𝓔.le A'' y).trans ?_
    have h3 := setLIntegral_energyDensity_localForm hA'' k hDc'.measurableSet
    rw [preimage_image_eq D Subtype.val_injective,
      inter_eq_left.2 (image_subset_iff.2 fun y _ => y.2)] at h3
    rw [← h3, setLIntegral_congr_fun hC.isClosed.measurableSet fun y hy =>
      congrArg ENNReal.ofReal (PropertyP.density_congr he (hAC' y hy)).1]
    exact hC.lintegral_le.trans ENNReal.half_le_self
  · have hp1 : 1 ≤ p := by
      rcases hp with rfl | rfl
      · exact one_le_two
      · exact (ENNReal.toReal_le_toReal (by simp) (by finiteness)).1 (by
          norm_num [ENNReal.toReal_div])
    have h3 : eLpNorm ((Subtype.val '' D).indicator (selfDualForm (F.selfDualCurvature A''))) p
        T.volume ≤ η / 2 := by
      have h4 : eLpNorm (selfDualForm (PropertyP.selfDualCurvature he C + 0)) p
          ((frameVolume (T.gaugeFrame k)).restrict D) ≤ _ := hC.eLpNorm_restrict_le p hp D
      rw [sdiff_self, Measure.restrict_empty, eLpNorm_measure_zero, zero_add, add_zero,
        ← eLpNorm_indicator_eq_eLpNorm_restrict hC.isClosed.measurableSet] at h4
      rw [← T.eLpNorm_comp_val (k := k) fun y hy => ?_]
      · refine le_trans (le_of_eq (eLpNorm_congr_norm_ae (ae_of_all _ fun y => ?_))) h4
        by_cases hy : y ∈ D
        · rw [indicator_of_mem hy, indicator_of_mem (mem_image_of_mem _ hy)]
          have h6 : selfDualForm (PropertyP.selfDualCurvature he C) y =
              selfDualForm (PropertyP.selfDualCurvature he (F.localForm k A'')) y := by
            simp only [selfDualForm, PropertyP.selfDualCurvature,
              PropertyP.curvature_congr he (hAC' y hy)]
          rw [h6, ← values_read_selfDualCurvature y (hA''.1.isDiffAt _)]
          exact ((F.values.turn k y).norm_map _).symm
        · rw [indicator_of_notMem hy, indicator_of_notMem fun h =>
            hy (Subtype.val_injective.mem_set_image.1 h)]
      · obtain ⟨z, _, rfl⟩ := mem_of_indicator_ne_zero hy
        exact z.2
    refine (eLpNorm_perturbed_le P hA' hA'' hDc' hV hY (fun y hy => ?_) hYd hYS hc hS hp1 h3
      (hSε p hp) U).trans (add_le_add le_rfl ?_)
    · obtain ⟨z, hz, rfl⟩ := hy
      exact eventually_of_mem (hOo.mem_nhds (hKO (hDK hz)).2) hOY
    · have h4 : 2 * (P.bound + P.majorant.bound) * ε ≤ η / 2 :=
        (mul_le_mul_left le_self_add ε).trans ENNReal.mul_div_le
      exact (add_le_add le_rfl h4).trans_eq (ENNReal.add_halves η)

/-- **Filling in all bubbles.** -/
theorem exists_isCut_of_finite (P : Perturbation F) {𝓔 : (M → FormSpace) → M → ℝ≥0∞}
    (h𝓔 : F.IsEnergyPart 𝓔) {κ : Type*} {l : Filter κ} {A : κ → M → FormSpace}
    (hA : ∀ n, F.IsConnection (A n)) {S : Set M} (hS : S.Finite)
    (hx : ∀ x ∈ S, F.HasOuterExtension x)
    (hann : ∀ x ∈ S, ∀ ε > 0, ∃ V ∈ 𝓝 x, ∀ W ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V \ W, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal ε)
    {Λ : ℝ} (hΛ : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V, ∀ i, ‖F.selfDualCurvature (A n) i y‖ ≤ Λ)
    {η : ℝ≥0∞} (hη : 0 < η) {W : Set M} (hW : W ∈ 𝓝ˢ S) :
    ∃ Z, S ⊆ interior Z ∧ Z ⊆ W ∧ ∀ᶠ n in l, ∃ A',
      F.IsCut 𝓔 (fun A => selfDualForm (F.selfDualCurvature A) + P.toFun A) (A n) A' Z η := by
  obtain ⟨V, hV, hVd⟩ := hS.t2_separation
  set N : M → Set M := fun x => V x ∩ (W ∩ (S \ {x})ᶜ) with hNdef
  have hN (x) (hxS : x ∈ S) : N x ∈ 𝓝 x := inter_mem ((hV x).2.mem_nhds (hV x).1)
    (inter_mem (mem_nhdsSet_iff_forall.1 hW x hxS)
      ((hS.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)))
  suffices h : ∀ η : ℝ≥0∞, 0 < η → ∃ Z, S ⊆ interior Z ∧ Z ⊆ ⋃ x ∈ S, N x ∧ ∀ᶠ n in l, ∃ A',
      F.IsCut 𝓔 (fun A => selfDualForm (F.selfDualCurvature A) + P.toFun A) (A n) A' Z η by
    obtain ⟨Z, h1, h2, h3⟩ := h η hη
    exact ⟨Z, h1, h2.trans (iUnion₂_subset fun x _ y hy => hy.2.1), h3⟩
  refine Set.Finite.induction_on_subset (motive := fun t _ => ∀ η : ℝ≥0∞, 0 < η → ∃ Z,
    t ⊆ interior Z ∧ Z ⊆ ⋃ x ∈ t, N x ∧ ∀ᶠ n in l, ∃ A', F.IsCut 𝓔
      (fun A => selfDualForm (F.selfDualCurvature A) + P.toFun A) (A n) A' Z η) S hS
    (fun η _ => ⟨∅, empty_subset _, empty_subset _, .of_forall fun n =>
      ⟨A n, (IsCut.refl (hA n)).mono zero_le⟩⟩) fun {x t} hxS htS hxt ih η hη => ?_
  obtain ⟨Z, htZ, hZN, hZ⟩ := ih (η / 2) (ENNReal.half_pos hη.ne')
  obtain ⟨D, hD, hDN, hcut⟩ := exists_isCut_near P h𝓔 hA (hx x hxS) (hann x hxS) (hN x hxS)
    (fun y hy hyx => hΛ y fun hyS => hy.2.2 ⟨hyS, hyx⟩) (ENNReal.half_pos hη.ne')
  refine ⟨Z ∪ D, ?_, ?_, ?_⟩
  · refine insert_subset (interior_mono subset_union_right (mem_interior_iff_mem_nhds.2 hD))
      (htZ.trans (interior_mono subset_union_left))
  · rw [biUnion_insert, union_comm]
    exact union_subset_union hDN hZN
  filter_upwards [hZ, hcut] with n ⟨A', hA'⟩ hn
  obtain ⟨A'', hA''⟩ := hn A' hA'.isConnection fun y hy => hA'.exists_curvature_eq (hA n)
    fun hyZ => by
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hZN hyZ)
      exact (hVd hxS (htS hz) fun h => hxt (h ▸ hz)).le_bot ⟨hy.1, hyz.1⟩
  exact ⟨A'', (hA'.trans h𝓔 hA'').mono (ENNReal.add_halves η).le⟩

end FurtherProofs.InstantonKnot.QuaternionBundle
