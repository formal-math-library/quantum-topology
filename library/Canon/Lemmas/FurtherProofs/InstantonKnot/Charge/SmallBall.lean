/-
The charge of a connection off a small ball.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Joined
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Fill
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Concentration

/-!
# The charge off a small ball

A connection on a closed four-manifold is anti-self-dual except on a very small ball.  The ball may
be filled in with little energy, by a connection which need not be one of the same bundle.  So the
charge off some small ball is nearly that of the bundle, up to an integer.  As it is not negative,
it is nearly at least that of the bundle, if this is small.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_eventually_abs_charge_compl_le`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.exists_forall_abs_charge_compl_le`: the charge
  off a ball, up to integers.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_forall_le_integral_chargeDensity_compl`:
  the charge off a ball.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Filter Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {k : T.Index}

/-- A connection which is changed on a compact part of a gauge has, off this part, the charge of the
bundle up to an integer and to the energy of the new connection there. -/
private theorem exists_int_charge_compl (hE : finrank ℝ E = 4) {A : M → FormSpace}
    (hA : F.IsConnection A) {O : Set M} (hO : IsOpen O) (hOc : IsPreconnected O)
    (hOk : closure O ⊆ T.source k) {D : Set (T.piece k)} (hD : IsCompact D)
    (hDO : ∀ y ∈ D, (y : M) ∈ O) {C : Fin 4 → T.piece k → ℍ[ℝ]}
    (hC : PropertyP.IsConnection I (1 : TrivialGroup (T.piece k) → ℍ[ℝ]) C) {u : T.piece k → ℍ[ℝ]}
    (hu : ∀ y ∉ D, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u y ∧ ‖u y‖ = 1 ∧
      ∀ i, C i y = PropertyP.gaugeTransform (T.gaugeFrame k) u (F.localForm k A) i y) {η : ℝ}
    (hη : 0 ≤ η) (hη' : ∫⁻ y in D, ENNReal.ofReal (PropertyP.energyDensity
      (T.isLocalFrameOn_gaugeFrame k) C y) ∂frameVolume (T.gaugeFrame k) ≤ ENNReal.ofReal η) :
    ∃ n : ℤ, |∫ x in (Subtype.val '' D)ᶜ, F.chargeDensity A x ∂T.volume -
      (∫ x, F.chargeDensity 0 x ∂T.volume + 2 * Real.pi ^ 2 * n)| ≤ η := by
  obtain ⟨φ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
    (T.isOpen_source k).isClosed_compl isClosed_closure (s := (T.source k)ᶜ) (t := closure O)
    (disjoint_compl_left_iff_subset.2 hOk)
  have hOk' : O ⊆ T.source k := subset_closure.trans hOk
  -- the new connection
  let B : M → FormSpace := fun x => φ x • F.ofLocalForm k C x
  have hBO {x : M} (hx : x ∈ O) : B =ᶠ[𝓝 x] F.ofLocalForm k C := by
    filter_upwards [h1.filter_mono (nhds_le_nhdsSet (subset_closure hx))] with y hy
    exact (congrArg (· • F.ofLocalForm k C y) hy).trans (one_smul ℝ _)
  have hB0 {x : M} (hx : x ∉ T.source k) : B =ᶠ[𝓝 x] 0 := by
    filter_upwards [h0.filter_mono (nhds_le_nhdsSet hx)] with y hy
    exact (congrArg (· • F.ofLocalForm k C y) hy).trans (zero_smul ℝ _)
  have hB : F.IsConnection B := by
    refine ⟨MetricBundle.isSmooth_iff.2 fun x => ?_, fun x i => ?_⟩
    · by_cases hx : x ∈ T.source k
      · refine ((isSmoothAt_forms_iff (x := (⟨x, hx⟩ : T.piece k))).2 fun i => ?_).smul
          φ.contMDiff.contMDiffAt
        rw [localForm_ofLocalForm]
        exact (hC i).1 _
      · exact (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq (hB0 hx)
    · by_cases hx : x ∈ T.source k
      · have h2 := (forall_re_localForm_iff (F := F) (A := F.ofLocalForm k C)
          (x := (⟨x, hx⟩ : T.piece k))).1 (fun i => by
            rw [localForm_ofLocalForm]
            exact (hC i).2.1 _) i
        simp [B, h2]
      · rw [(hB0 hx).self_of_nhds]
        simp
  -- the transformation
  let v := F.ofPiece k u
  have hv {x : M} (hx : x ∈ O) (hxD : x ∉ Subtype.val '' D) :
      F.IsSmoothAt v x ∧ ‖v x‖ = 1 ∧ F.ofLocalForm k C x = F.gaugeTransform v A x := by
    obtain ⟨h2, h3, h4⟩ := hu ⟨x, hOk' hx⟩ fun h => hxD ⟨_, h, rfl⟩
    have h5 : F.IsSmoothAt v x := (MetricBundle.isSmoothAt_iff (hOk' hx)).2
      ((contMDiffAt_subtype_iff (x := (⟨x, hOk' hx⟩ : T.piece k))).1
        (h2.congr_of_eventuallyEq (.of_forall (F.read_ofPiece u))))
    have h6 : ‖v x‖ = 1 := (F.norm_ofPiece u ⟨x, hOk' hx⟩).trans h3
    refine ⟨h5, h6, Eq.trans ?_ (ofLocalForm_localForm (F := F) (⟨x, hOk' hx⟩ : T.piece k))⟩
    have h7 (i) : C i ⟨x, hOk' hx⟩ = F.localForm k (F.gaugeTransform v A) i ⟨x, hOk' hx⟩ := by
      rw [h4 i, localForm_gaugeTransform h5.isDiffAt (norm_ne_zero_iff.1 (by simp [h6]))]
      simp only [v, F.read_ofPiece]
    simp only [ofLocalForm, h7]
  have hDc := (hD.image continuous_subtype_val).isClosed
  have hDO' : Subtype.val '' D ⊆ O := image_subset_iff.2 hDO
  obtain ⟨n, hn, -⟩ := exists_int_charge_joined hE hO hOc (hD.image continuous_subtype_val) hDO'
    (fun x _ => ⟨hA.1.isSmoothAt x, hA.2 x⟩) hB (fun x hx => by
      rw [(hBO hx.1).self_of_nhds]
      exact hv hx.1 hx.2) F.isConnection_zero
  refine ⟨n, ?_⟩
  have hi {A : M → FormSpace} (hA : F.IsConnection A) : Integrable (F.chargeDensity A) T.volume :=
    (continuous_chargeDensity hA).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h2 : ∫ x in O \ Subtype.val '' D, F.chargeDensity A x ∂T.volume =
      ∫ x in O \ Subtype.val '' D, F.chargeDensity B x ∂T.volume :=
    setIntegral_congr_fun (hO.measurableSet.diff hDc.measurableSet) fun x hx => by
      obtain ⟨h3, h4, -⟩ := hv hx.1 hx.2
      refine (chargeDensity_eq_of_eventuallyEq hA h3 (norm_ne_zero_iff.1 (h4.trans_ne one_ne_zero))
        ?_).symm
      filter_upwards [hBO hx.1, hO.mem_nhds hx.1, hDc.isOpen_compl.mem_nhds hx.2] with y hy hyO hyD
      rw [hy, (hv hyO hyD).2.2]
  rw [setIntegral_sdiff hDc.measurableSet (hi hA).integrableOn hDO',
    setIntegral_sdiff hDc.measurableSet (hi hB).integrableOn hDO'] at h2
  have h3 := setIntegral_compl hO.measurableSet (hi hA)
  rw [show ∫ x in (Subtype.val '' D)ᶜ, F.chargeDensity A x ∂T.volume -
      (∫ x, F.chargeDensity 0 x ∂T.volume + 2 * Real.pi ^ 2 * n) =
        -∫ x in Subtype.val '' D, F.chargeDensity B x ∂T.volume by
    rw [← hn, h3, setIntegral_compl hDc.measurableSet (hi hA)]
    linarith, abs_neg]
  have hiB : Integrable (F.energyDensity B) T.volume :=
    (continuous_energyDensity hB).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine abs_integral_le_integral_abs.trans ((integral_mono (hi hB).abs.restrict hiB.restrict
    fun y => F.abs_chargeDensity_le B y).trans ((ENNReal.ofReal_le_ofReal_iff hη).1 ?_))
  rw [ofReal_integral_eq_lintegral_ofReal hiB.restrict (ae_of_all _ fun y =>
    F.energyDensity_nonneg B y)]
  have h4 := setLIntegral_energyDensity_localForm hB k hDc.measurableSet
  rw [preimage_image_eq D Subtype.val_injective, inter_eq_left.2 (hDO'.trans hOk')] at h4
  rw [← h4]
  refine (setLIntegral_congr_fun hD.measurableSet fun y hy => congrArg ENNReal.ofReal
    (PropertyP.density_congr (T.isLocalFrameOn_gaugeFrame k) (B := C) fun i => ?_).1).trans_le hη'
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
    (hO.mem_nhds (hDO y hy))] with z hz
  rw [← localForm_ofLocalForm (F := F) C]
  simp only [localForm, (hBO hz).self_of_nhds]

/-- **The charge off a point at which energy concentrates.**  The energy of a family of connections
on a closed four-manifold does not concentrate near the point `x`, except at `x` itself.  Then the
charges off some small neighbourhood of `x` are nearly admissible. -/
theorem exists_eventually_abs_charge_compl_le (hE : finrank ℝ E = 4) {ι : Type*} {l : Filter ι}
    {A : ι → M → FormSpace} (hA : ∀ n, F.IsConnection (A n)) {x : T.piece k}
    (hx : PropertyP.HasOuterExtension I (1 : TrivialGroup (T.piece k) → ℍ[ℝ]) x)
    (hann : ∀ δ > 0, ∃ V ∈ 𝓝 (x : M), ∀ W ∈ 𝓝 (x : M), ∀ᶠ n in l,
      ∫⁻ y in V \ W, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal δ)
    {V : Set M} (hV : V ∈ 𝓝 (x : M)) {Λ : ℝ} (hΛ : ∀ y ∈ V, y ≠ x → ∃ U ∈ 𝓝 y, ∀ᶠ n in l,
      ∀ z ∈ U, ∀ i, ‖F.selfDualCurvature (A n) i z‖ ≤ Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Z ∈ 𝓝 (x : M), IsClosed Z ∧ Z ⊆ V ∧ ∀ᶠ n in l, ∃ m : ℤ,
      |∫ y in Zᶜ, F.chargeDensity (A n) y ∂T.volume -
        (∫ y, F.chargeDensity 0 y ∂T.volume + 2 * Real.pi ^ 2 * m)| ≤ ε := by
  have : LocallyConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  have : LocallyCompactSpace (T.piece k) := Manifold.locallyCompact_of_finiteDimensional I
  -- a connected part of the gauge
  obtain ⟨O, hO, hOc, hxO, hOV⟩ : ∃ O, IsOpen O ∧ IsPreconnected O ∧ (x : M) ∈ O ∧
      closure O ⊆ V ∩ T.source k := by
    obtain ⟨O, ⟨hxO, hO⟩, hOV⟩ := ((nhds_basis_opens (x : M)).lift'_closure).mem_iff.1
      ((lift'_nhds_closure (x : M)).symm ▸ inter_mem hV ((T.isOpen_source k).mem_nhds x.2))
    exact ⟨_, hO.connectedComponentIn, isPreconnected_connectedComponentIn,
      mem_connectedComponentIn hxO, (closure_mono (connectedComponentIn_subset O x)).trans hOV⟩
  obtain ⟨K, hK, hKO, hKc⟩ := local_compact_nhds (x := x)
    (continuous_subtype_val.continuousAt.preimage_mem_nhds (hO.mem_nhds hxO))
  -- the ball is filled in
  obtain ⟨D, hD, hDK, hcut⟩ := exists_isCut_piece hA hx hann hK (fun y hy hyx =>
    hΛ y (hOV (subset_closure (hKO hy))).1 fun h => hyx (Subtype.ext h)) (ENNReal.ofReal_pos.2 hε)
  have hDO (y) (hy : y ∈ D) : (y : M) ∈ O := hKO (hDK hy)
  refine ⟨closure (Subtype.val '' D), mem_of_superset ((T.piece k).isOpenEmbedding'.image_mem_nhds.2
    hD) subset_closure, isClosed_closure, ?_, ?_⟩
  · exact (closure_mono (image_subset_iff.2 hDO)).trans (hOV.trans inter_subset_left)
  filter_upwards [hcut] with n hn
  obtain ⟨C, hC⟩ := hn (A n) (hA n) fun y _ => ⟨1, norm_one, by simp⟩
  have hDc : IsCompact D := hKc.of_isClosed_subset hC.isClosed hDK
  obtain ⟨u, -, hu⟩ := hC.exists_gauge
  rw [(hDc.image continuous_subtype_val).isClosed.closure_eq]
  exact exists_int_charge_compl hE (hA n) hO hOc (hOV.trans inter_subset_right) hDc hDO
    hC.isConnection hu hε.le hC.lintegral_le

/-- **The charge off a small ball, up to integers.**  A connection on a closed four-manifold which
is anti-self-dual near the point `x`, except on a very small ball, has nearly an admissible charge
off some small ball about `x`. -/
theorem exists_forall_abs_charge_compl_le (hE : finrank ℝ E = 4) {x : T.piece k}
    (hx : PropertyP.HasOuterExtension I (1 : TrivialGroup (T.piece k) → ℍ[ℝ]) x) {V : Set M}
    (hV : V ∈ 𝓝 (x : M)) (N : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ∈ 𝓝 (x : M), ∀ A : M → FormSpace, F.IsConnection A →
      (∀ y ∈ V \ W, ∀ i, F.selfDualCurvature A i y = 0) →
      ∫ y in V \ W, F.energyDensity A y ∂T.volume ≤ N →
      ∃ Z, IsClosed Z ∧ W ⊆ Z ∧ Z ⊆ V ∧ ∃ n : ℤ, |∫ y in Zᶜ, F.chargeDensity A y ∂T.volume -
        (∫ y, F.chargeDensity 0 y ∂T.volume + 2 * Real.pi ^ 2 * n)| ≤ ε := by
  by_contra! h
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨U, hU⟩ := (𝓝 (x : M)).exists_antitone_basis
  choose A hA hsd hN hbad using fun n => h (U n) (hU.mem n)
  let l : Ultrafilter ℕ := .of atTop
  have hl {W : Set M} (hW : W ∈ 𝓝 (x : M)) : ∀ᶠ n in l, U n ⊆ W :=
    Ultrafilter.of_le _ (hU.eventually_subset hW)
  -- small annuli carry little energy
  have hann : ∀ δ > 0, ∃ V' ∈ 𝓝 (x : M), ∀ W ∈ 𝓝 (x : M), ∀ᶠ n in l,
      ∫⁻ y in V' \ W, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal δ := by
    intro δ hδ
    obtain ⟨V', hV', h1⟩ := PropertyP.exists_nhds_forall_measure_sdiff_le (l := l) (C := N.toNNReal)
      (μ := fun n => (T.volume.restrict (V \ U n)).withDensity fun y =>
        ENNReal.ofReal (F.energyDensity (A n) y)) (.of_forall fun n => by
          rw [withDensity_apply _ .univ, Measure.restrict_univ,
            ← ofReal_integral_eq_lintegral_ofReal ((continuous_energyDensity
              (hA n)).integrable_of_hasCompactSupport (.of_compactSpace _)).restrict
              (ae_of_all _ fun y => F.energyDensity_nonneg (A n) y)]
          exact ENNReal.ofReal_le_ofReal (hN n)) (x : M) (ENNReal.ofReal_pos.2 hδ)
    refine ⟨V' ∩ V, inter_mem hV' hV, fun W hW => ?_⟩
    filter_upwards [h1 W hW, hl hW] with n hn hnW
    refine le_trans ?_ ((measure_mono (s := (V' ∩ V) \ W)
      (sdiff_subset_sdiff_left inter_subset_left)).trans hn)
    rw [withDensity_apply', Measure.restrict_restrict_of_subset
      (sdiff_subset_sdiff inter_subset_right hnW)]
  obtain ⟨Z, hZ, hZc, hZV, hZn⟩ := exists_eventually_abs_charge_compl_le (Λ := 0) hE hA hx hann
    (interior_mem_nhds.2 hV) (fun y hy hyx => by
      obtain ⟨O₁, O', hO₁, hO', hyO, hxO', hd⟩ := t2_separation hyx
      refine ⟨interior V ∩ O₁, inter_mem (isOpen_interior.mem_nhds hy) (hO₁.mem_nhds hyO), ?_⟩
      filter_upwards [hl (hO'.mem_nhds hxO')] with n hn z hz i
      rw [hsd n z ⟨interior_subset hz.1, fun h => disjoint_left.1 hd hz.2 (hn h)⟩, norm_zero]) hε
  obtain ⟨n, ⟨m, hm⟩, hnZ⟩ := (hZn.and (hl hZ)).exists
  exact (hbad n Z hZc hnZ (hZV.trans interior_subset) m).not_ge hm

/-- **The charge off a small ball.**  A connection on a closed four-manifold which is
anti-self-dual off a very small ball has at least the charge of the bundle off some small ball, up
to a small error. -/
theorem exists_forall_le_integral_chargeDensity_compl (hE : finrank ℝ E = 4) {p : T.piece k}
    (hp : PropertyP.HasOuterExtension I (1 : TrivialGroup (T.piece k) → ℍ[ℝ]) p)
    (h : ∫ x, F.chargeDensity 0 x ∂T.volume < 2 * Real.pi ^ 2) {V : Set M} (hV : V ∈ 𝓝 (p : M))
    {ε : ℝ} (hε : 0 < ε) : ∃ W ∈ 𝓝 (p : M), ∀ A : M → FormSpace, F.IsConnection A →
      (∀ x ∉ W, ∀ i, F.selfDualCurvature A i x = 0) → ∃ Z, IsClosed Z ∧ W ⊆ Z ∧ Z ⊆ V ∧
        ∫ x, F.chargeDensity 0 x ∂T.volume - ε ≤ ∫ x in Zᶜ, F.chargeDensity A x ∂T.volume := by
  set q := ∫ x, F.chargeDensity 0 x ∂T.volume
  obtain ⟨W₀, hW₀, h1⟩ := exists_forall_abs_charge_compl_le (F := F) hE hp hV
    (2 * |q|) (ε := min ε ((2 * Real.pi ^ 2 - q) / 2)) (lt_min hε (by linarith))
  obtain ⟨W, hW, hWc, hWV⟩ := exists_mem_nhds_isClosed_subset (inter_mem hW₀ hV)
  refine ⟨W, hW, fun A hA hsd => ?_⟩
  have hic : Integrable (F.chargeDensity A) T.volume :=
    (continuous_chargeDensity hA).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hie : Integrable (F.energyDensity A) T.volume :=
    (continuous_energyDensity hA).integrable_of_hasCompactSupport (.of_compactSpace _)
  -- the energy off the ball is twice the charge
  have h2 (x : M) (hx : x ∉ W) : F.energyDensity A x = 2 * F.chargeDensity A x := by
    rw [F.energyDensity_eq, Finset.sum_eq_zero fun i _ => by
      rw [hsd x hx i, norm_zero, sq, zero_mul], zero_add]
  by_cases hN : ∫ y in V \ W₀, F.energyDensity A y ∂T.volume ≤ 2 * |q|
  · obtain ⟨Z, hZ, hWZ, hZV, n, hn⟩ := h1 A hA (fun y hy => hsd y fun h3 => hy.2 (hWV h3).1) hN
    have hWZ' : W ⊆ Z := fun y hy => hWZ (hWV hy).1
    refine ⟨Z, hZ, hWZ', hZV, ?_⟩
    have h3 : 0 ≤ ∫ x in Zᶜ, F.chargeDensity A x ∂T.volume :=
      setIntegral_nonneg hZ.measurableSet.compl fun x hx => by
        linarith [h2 x fun h => hx (hWZ' h), F.energyDensity_nonneg A x]
    have h4 := abs_le.1 (hn.trans (min_le_left _ _))
    have h5 := abs_le.1 (hn.trans (min_le_right _ _))
    have h6 : 0 ≤ n := by
      by_contra! h7
      have h8 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h7
      nlinarith [sq_pos_of_pos Real.pi_pos]
    have h7 : 0 ≤ 2 * Real.pi ^ 2 * n := by positivity
    linarith [h4.1]
  · refine ⟨W, hWc, subset_rfl, hWV.trans inter_subset_right, ?_⟩
    have h3 : ∫ y in V \ W₀, F.energyDensity A y ∂T.volume ≤
        ∫ y in Wᶜ, F.energyDensity A y ∂T.volume :=
      setIntegral_mono_set hie.integrableOn (ae_of_all _ fun y => F.energyDensity_nonneg A y)
        (Eventually.of_forall fun y hy h => hy.2 (hWV h).1)
    rw [setIntegral_congr_fun hWc.measurableSet.compl fun x hx => h2 x hx, integral_const_mul] at h3
    linarith [le_abs_self q]

end FurtherProofs.InstantonKnot.QuaternionBundle
