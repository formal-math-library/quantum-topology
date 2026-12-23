/-
The charge which is lost where the energy of a family of connections concentrates.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Zeros
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ChargeLoss
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.InvariantPartition

/-!
# The charge of a bubble

A change of a connection on a compact set changes its charge by a multiple of the order of the
group.  So at least one unit of charge is lost at every point where the energy of approximate
solutions of the perturbed equation of anti-self-duality concentrates.

## Main results

* `FurtherProofs.PropertyP.IsCut.exists_charge_sub_eq`: integrality.
* `FurtherProofs.PropertyP.exists_le_setIntegral_chargeDensity`: the charge near a bubble.
* `FurtherProofs.PropertyP.exists_charge_add_ncard_le`,
  `FurtherProofs.PropertyP.exists_charge_add_ncard_le_of_eventually`: the charge of the limit.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {P : Perturbation (I := I) e q}
  {τ : M → ℝ} {A A' B : Fin 4 → M → ℍ[ℝ]} {Z : Set M} {η : ℝ≥0∞}

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- The charge density of a connection with finite energy is integrable. -/
theorem IsConnection.integrable_chargeDensity (hA : IsConnection I q A)
    (hE : Integrable (energyDensity he A) (frameVolume e)) :
    Integrable (chargeDensity he A) (frameVolume e) :=
  hE.mono' hA.continuous_chargeDensity.aestronglyMeasurable
    (ae_of_all _ fun x => abs_chargeDensity_le he A x)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- Where there is little energy, there is little charge. -/
theorem abs_setIntegral_chargeDensity_le {S : Set M} {r : ℝ} (hr : 0 ≤ r)
    (h : ∫⁻ x in S, ENNReal.ofReal (energyDensity he A x) ∂frameVolume e ≤ ENNReal.ofReal r) :
    |∫ x in S, chargeDensity he A x ∂frameVolume e| ≤ r := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal hr
    ((lintegral_mono fun x => ENNReal.ofReal_le_ofReal (abs_chargeDensity_le he A x)).trans h))

namespace IsCut

omit [SigmaCompactSpace M] in
/-- A changed connection has finite energy. -/
theorem integrable_energyDensity (h : IsCut he P A A' Z η) (hη : η ≠ ⊤) (hA : IsConnection I q A)
    (hE : Integrable (energyDensity he A) (frameVolume e)) :
    Integrable (energyDensity he A') (frameVolume e) := by
  refine (lintegral_ofReal_ne_top_iff_integrable
    (h.isConnection.continuous_energyDensity (he := he)).aestronglyMeasurable
    (ae_of_all _ (energyDensity_nonneg he _))).1 (ne_top_of_le_ne_top (b :=
      ∫⁻ x, ENNReal.ofReal (energyDensity he A x) ∂frameVolume e + η) ?_ ?_)
  · exact ENNReal.add_ne_top.2 ⟨(lintegral_ofReal_ne_top_iff_integrable
      (hA.continuous_energyDensity (he := he)).aestronglyMeasurable
      (ae_of_all _ (energyDensity_nonneg he _))).2 hE, hη⟩
  · rw [← setLIntegral_univ]
    exact (h.setLIntegral_le hA univ).trans (add_le_add (setLIntegral_le_lintegral _ _) le_rfl)

variable [Finite G]

/-- **Integrality**: a change on a compact set changes the charge by a multiple of the order of the
group. -/
theorem exists_charge_sub_eq (h : IsCut he P A A' Z η) (ht : IsTwist e q) (hτ : IsExhaustion e τ)
    (hη : η ≠ ⊤) (hA : IsConnection I q A) (hE : Integrable (energyDensity he A) (frameVolume e))
    (hZ : IsCompact Z) : ∃ k : ℤ, charge he A - charge he A' = Nat.card G * k := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : ContinuousConstSMul G M := ⟨fun g => (ht.contMDiff_smul g).continuous⟩
  obtain ⟨u, hut, hu⟩ := h.exists_gauge
  -- an invariant function which vanishes near the set and is one far away
  obtain ⟨K, hK, hZK⟩ := exists_compact_superset hZ
  set U : Set M := {x | ∀ g : G, g • x ∉ Z} with hU
  set L : Set M := {x | ∀ g : G, g • x ∉ interior K} with hL
  have hUo : IsOpen U := by
    rw [hU, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun g =>
      h.isClosed.isOpen_compl.preimage (continuous_const_smul g)
  have hLc : IsClosed L := by
    rw [hL, Set.ofPred_forall]
    exact isClosed_iInter fun g => isOpen_interior.isClosed_compl.preimage (continuous_const_smul g)
  obtain ⟨w, hw, hwL⟩ := exists_invariant_partition (ν := Unit) ht.contMDiff_smul hLc
    (fun g x hx k => by
      rw [← mul_smul]
      exact hx _) (U := fun _ => U) (fun _ => hUo) (fun _ g x hx k => by
      rw [← mul_smul]
      exact hx _) (by
      rw [iUnion_const]
      exact fun x hx g hg => hx g (hZK hg))
  obtain ⟨hws, -, hwG, hwU⟩ := hw ()
  replace hwL : ∀ x ∈ L, w () x = 1 := fun x hx => by simpa using hwL x hx
  set v : M → ℍ[ℝ] := fun x => w () x • u x
  have hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v := fun x => by
    by_cases hx : x ∈ tsupport (w ())
    · exact (hws x).smul (hu x (by simpa using hwU hx 1)).1
    · refine (contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
      simp only [v, image_eq_zero_of_notMem_tsupport hy, zero_smul]
  set K' : Set M := ⋃ g : G, (fun x => g • x) '' K with hK'
  have hK'c : IsCompact K' := isCompact_iUnion fun g => hK.image (continuous_const_smul g)
  have hK'L : K'ᶜ ⊆ L := fun x hx g hg => hx (mem_iUnion.2 ⟨g⁻¹, g • x, interior_subset hg,
    inv_smul_smul g x⟩)
  have hK'Z : ∀ x ∈ K'ᶜ, x ∉ Z := fun x hx hxZ => hK'L hx 1 (by
    rw [one_smul]
    exact hZK hxZ)
  have hvu : ∀ x ∈ K'ᶜ, v x = u x := fun x hx => by
    simp only [v, hwL x (hK'L hx), one_smul]
  have h0 : ∀ i, ∀ x ∈ K'ᶜ, gaugeTransform e (fun y => ‖v y‖⁻¹ • v y) A i x - A' i x = 0 := by
    intro i x hx
    have h1 : (fun y => ‖v y‖⁻¹ • v y) =ᶠ[𝓝 x] u := by
      filter_upwards [hK'c.isClosed.isOpen_compl.mem_nhds hx] with y hy
      rw [hvu y hy, (hu y (hK'Z y hy)).2.1, inv_one, one_smul]
    rw [gaugeTransform_congr h1, (hu x (hK'Z x hx)).2.2, sub_self]
  have hmem : ∀ (p : ℝ≥0∞) i, MemLp (fun x => gaugeTransform e (fun y => ‖v y‖⁻¹ • v y) A i x -
      A' i x) p ((frameVolume e).restrict K'ᶜ) := fun p i =>
    (memLp_congr_ae (ae_restrict_of_forall_mem hK'c.measurableSet.compl (h0 i))).2 MemLp.zero'
  obtain ⟨k, hk⟩ := exists_charge_sub_charge_eq_card_mul he ht hτ (fun i => (hA i).1)
    (fun i => (hA i).2.1) (fun i => (h.isConnection i).1) (fun i => (h.isConnection i).2.1) hE
    (h.integrable_energyDensity hη hA hE) hv (fun g x => by
      simp only [v, hwG, hut g x, smul_mul_assoc, mul_smul_comm]) hK'c (fun x hx => by
      rw [hvu x hx]
      exact norm_ne_zero_iff.1 ((hu x (hK'Z x hx)).2.1.trans_ne one_ne_zero)) (hmem 2) (hmem 4)
  refine ⟨-k, ?_⟩
  push_cast
  rw [mul_neg, ← hk, neg_sub]

/-- If the charge on a compact set is more than what a change leaves there, it is at least the order
of the group up to this rest. -/
theorem le_setIntegral_chargeDensity {r : ℝ} (h : IsCut he P A A' Z (ENNReal.ofReal r))
    (ht : IsTwist e q) (hτ : IsExhaustion e τ) (hA : IsConnection I q A)
    (hE : Integrable (energyDensity he A) (frameVolume e)) (hZ : IsCompact Z) (hr : 0 ≤ r)
    (h0 : r < ∫ x in Z, chargeDensity he A x ∂frameVolume e) :
    2 * Real.pi ^ 2 * Nat.card G - r ≤ ∫ x in Z, chargeDensity he A x ∂frameVolume e := by
  obtain ⟨k, hk⟩ := h.exists_charge_sub_eq ht hτ ENNReal.ofReal_ne_top hA hE hZ
  have hE' := h.integrable_energyDensity ENNReal.ofReal_ne_top hA hE
  have hc := hA.integrable_chargeDensity hE
  have hc' := h.isConnection.integrable_chargeDensity hE'
  have h1 : ∫ x in Zᶜ, chargeDensity he A' x ∂frameVolume e =
      ∫ x in Zᶜ, chargeDensity he A x ∂frameVolume e :=
    setIntegral_congr_fun hZ.measurableSet.compl fun x hx => h.chargeDensity_eq hA hx
  have h2 := abs_le.1 (abs_setIntegral_chargeDensity_le hr h.lintegral_le)
  have h3 : ∫ x in Z, chargeDensity he A x ∂frameVolume e -
      ∫ x in Z, chargeDensity he A' x ∂frameVolume e = 2 * Real.pi ^ 2 * (Nat.card G * k) := by
    rw [← hk, charge, charge, ← integral_add_compl hZ.measurableSet hc,
      ← integral_add_compl hZ.measurableSet hc', h1]
    field_simp
    ring
  have h4 : (1 : ℝ) ≤ k := by
    have h4 : 0 < 2 * Real.pi ^ 2 * (Nat.card G * (k : ℝ)) := by linarith
    have h5 := pos_of_mul_pos_right (pos_of_mul_pos_right h4 (by positivity)) (by positivity)
    exact_mod_cast h5
  have h5 : 2 * Real.pi ^ 2 * Nat.card G ≤ 2 * Real.pi ^ 2 * (Nat.card G * k) := by
    gcongr
    exact le_mul_of_one_le_right (by positivity) h4
  linarith

end IsCut

omit [T2Space M] in
/-- **The charge on the translates of a small set.** -/
theorem IsConnection.setIntegral_iUnion_smul [Fintype G] (hA : IsConnection I q A)
    (ht : IsTwist e q) (hE : Integrable (energyDensity he A) (frameVolume e)) {D : Set M}
    (hD : MeasurableSet D) (hDG : ∀ g : G, ∀ y ∈ D, g • y ∈ D → g = 1) :
    ∫ x in ⋃ g : G, (fun y => g • y) '' D, chargeDensity he A x ∂frameVolume e =
      Nat.card G * ∫ x in D, chargeDensity he A x ∂frameVolume e := by
  have : ContinuousConstSMul G M := ⟨fun g => (ht.contMDiff_smul g).continuous⟩
  have hem : ∀ g : G, MeasurableEmbedding fun y : M => g • y := fun g =>
    (Homeomorph.smul g).measurableEmbedding
  have h1 : ∀ g : G, ∫ x in (fun y => g • y) '' D, chargeDensity he A x ∂frameVolume e =
      ∫ x in D, chargeDensity he A x ∂frameVolume e := fun g => by
    rw [(ht.measurePreserving g).setIntegral_image_emb (hem g)]
    simp only [hA.chargeDensity_smul ht]
  rw [integral_iUnion_fintype (fun g => (hem g).measurableSet_image.2 hD) (fun g g' hg => ?_)
    fun g => (hA.integrable_chargeDensity hE).integrableOn]
  · simp [h1]
  · refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, h⟩
    have h2 : (g'⁻¹ * g) • y = z := by
      rw [mul_smul, inv_smul_eq_iff]
      exact h.symm
    exact hg (inv_mul_eq_one.1 (hDG _ y hy (h2 ▸ hz))).symm

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Where the self-dual part of the curvature is small compared with the energy, the charge is
positive. -/
theorem le_chargeDensity {x : M} {Λ : ℝ} (h : ∀ i, ‖selfDualCurvature he A i x‖ ≤
    Λ + 1 / 4 * √(energyDensity he A x)) :
    1 / 4 * energyDensity he A x - 3 * Λ ^ 2 ≤ chargeDensity he A x := by
  have h1 : ∀ i, ‖selfDualCurvature he A i x‖ ^ 2 ≤ 2 * Λ ^ 2 + 1 / 8 * energyDensity he A x :=
    fun i => by
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (h i) 2
      nlinarith [sq_nonneg (Λ - 1 / 4 * √(energyDensity he A x)),
        Real.sq_sqrt (energyDensity_nonneg he A x)]
  have h2 := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => h1 i
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  push_cast at h2
  linarith [energyDensity_eq he A x, energyDensity_nonneg he A x]

variable [Fintype G]

/-- **The charge near a bubble** is at least one. -/
theorem exists_le_setIntegral_chargeDensity (he : IsLocalFrameOn I E₄ ∞ e univ) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ ε₀ ∈ Ioc 0 θ₀, ∀ {κ : Type*} {l : Ultrafilter κ}
      {A : κ → Fin 4 → M → ℍ[ℝ]} {P : Perturbation (I := I) e q} {τ : M → ℝ}
      {𝓑 : Set (Fin 4 → M → ℍ[ℝ])} {S : Set M} {B : Fin 4 → M → ℍ[ℝ]}, IsTwist e q →
      IsExhaustion e τ → IsApproximateSolution he P τ ε₀ l A → IsBubbleLimit he P τ 𝓑 ε₀ l A S B →
      ∀ x ∈ S, HasOuterExtension I q x → ∀ δ > 0, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsOpen V ∧ x ∈ V ∧
        ∀ D ⊆ V, D ∈ 𝓝 x → MeasurableSet D → ∀ᶠ n in l,
          2 * Real.pi ^ 2 - δ ≤ ∫ y in D, chargeDensity he (A n) y ∂frameVolume e := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  refine ⟨1 / 4, by positivity, fun ε₀ ⟨hε₀, hε₀'⟩ {κ l A P τ 𝓑 S B} ht hτ h hB x hxS hx δ hδ N
    hN => ?_⟩
  have : ContinuousConstSMul G M := ⟨fun g => (ht.contMDiff_smul g).continuous⟩
  have hA := h.isConnection
  obtain ⟨C, hC⟩ := h.exists_energy_le
  obtain ⟨Λ, hΛ⟩ := h.exists_forall
  obtain ⟨Λ', V₁, hV₁, hF⟩ := h.exists_norm_le x
  have hann : ∀ ε > 0, ∃ V ∈ 𝓝 x, ∀ W ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V \ W, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤
        ENNReal.ofReal ε := fun ε hε => by
    obtain ⟨V, hV, hVn⟩ := exists_nhds_forall_measure_sdiff_le (μ := fun n =>
      (frameVolume e).withDensity fun y => ENNReal.ofReal (energyDensity he (A n) y)) (l := l)
      (C := C) (by simpa using hC) x (ENNReal.ofReal_pos.2 hε)
    exact ⟨V, hV, fun W hW => (hVn W hW).mono fun n hn => (withDensity_apply_le _ _).trans hn⟩
  obtain ⟨V₂, hV₂, hV₂W⟩ := hann (δ / 2) (half_pos hδ)
  obtain ⟨V₃, hxV₃, hV₃, hvol⟩ := exists_isOpen_frameVolume_lt he (finite_singleton x)
    (ε := ENNReal.ofReal (ε₀ / (32 * (Λ' ^ 2 + 1)))) (ENNReal.ofReal_pos.2 (by positivity))
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  have hSx : (S \ {x})ᶜ ∈ 𝓝 x :=
    (hB.finite.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨V, hVN, hVo, hxV, hVG⟩ := exists_disjoint_translates ht (inter_mem (inter_mem hN hV₁)
    (inter_mem (inter_mem hV₂ (hV₃.mem_nhds (hxV₃ rfl))) (inter_mem hxK hSx)))
  refine ⟨V, fun y hy => (hVN hy).1.1, hVo, hxV, fun D hDV hD hDm => ?_⟩
  set r : ℝ := min (δ / 2) (ε₀ / 16) with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨D', hD', hD'D, hcut⟩ := exists_isCut_near he P ht hA hx hann hD (fun y hy hyx =>
    (hΛ y (hB.exists_lintegral_le y (fun hyS => (hVN (hDV hy)).2.2.2 ⟨hyS, hyx⟩) ε₀ hε₀)).imp
      fun V h => ⟨h.1, h.2.1⟩) (ENNReal.ofReal_pos.2 hr0)
  have hD'V := hD'D.trans hDV
  filter_upwards [hcut, hC, hF, hB.lt_lintegral x hxS D' hD', hV₂W D' hD']
    with n hn hnC hnF hnD hnV
  obtain ⟨A'', hA''⟩ := hn (A n) (hA n) fun y _ => ⟨rfl, fun _ => rfl⟩
  have hE : Integrable (energyDensity he (A n)) (frameVolume e) :=
    (lintegral_ofReal_ne_top_iff_integrable
      ((hA n).continuous_energyDensity (he := he)).aestronglyMeasurable
      (ae_of_all _ (energyDensity_nonneg he _))).1 (hnC.trans_lt ENNReal.coe_lt_top).ne
  have hc := (hA n).integrable_chargeDensity hE
  -- the set on which the connection is changed
  set Z := ⋃ g : G, (fun y => g • y) '' D' with hZ
  have hZV : Z ∩ V = D' := by
    ext y
    refine ⟨fun ⟨hy, hyV⟩ => ?_, fun hy => ⟨mem_iUnion.2 ⟨1, y, hy, one_smul G y⟩, hD'V hy⟩⟩
    obtain ⟨g, z, hz, rfl⟩ := mem_iUnion.1 hy
    rw [hVG g z (hD'V hz) hyV]
    simpa using hz
  have hD'm : MeasurableSet D' := hZV ▸ hA''.isClosed.measurableSet.inter hVo.measurableSet
  have hZc : IsCompact Z := (isCompact_iUnion fun g : G =>
    hK.image (continuous_const_smul g)).of_isClosed_subset hA''.isClosed (iUnion_mono fun g =>
      image_mono fun y hy => (hVN (hD'V hy)).2.2.1)
  have h1 : r < ∫ y in D', chargeDensity he (A n) y ∂frameVolume e := by
    have hv := (measure_mono fun y hy => (hVN (hD'V hy)).2.1.2).trans hvol.le
    have h1 : ε₀ < ∫ y in D', energyDensity he (A n) y ∂frameVolume e := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (energyDensity_nonneg he _))
        hE.aestronglyMeasurable.restrict]
      exact (ENNReal.ofReal_lt_iff_lt_toReal hε₀.le (ne_top_of_le_ne_top ENNReal.coe_ne_top
        ((setLIntegral_le_lintegral _ _).trans hnC))).1 hnD
    have h2 : (frameVolume e).real D' * (3 * Λ' ^ 2) ≤ 3 * ε₀ / 32 := by
      refine (mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal (by positivity) hv)
        (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have hi := integrableOn_const (C := 3 * Λ' ^ 2) (hv.trans_lt ENNReal.ofReal_lt_top).ne
    have h3 := setIntegral_mono_on (f := fun y => 1 / 4 * energyDensity he (A n) y - 3 * Λ' ^ 2)
      ((hE.const_mul _).integrableOn.sub hi) hc.integrableOn hD'm fun y hy =>
        le_chargeDensity fun i => (hnF y (hVN (hD'V hy)).1.2 i).trans (by gcongr)
    rw [integral_sub (hE.const_mul _).integrableOn hi, integral_const_mul, setIntegral_const,
      smul_eq_mul] at h3
    linarith [min_le_right (δ / 2) (ε₀ / 16)]
  have h2 := (hA n).setIntegral_iUnion_smul ht hE hD'm fun g y hy hgy =>
    hVG g y (hD'V hy) (hD'V hgy)
  have hG : (1 : ℝ) ≤ Nat.card G := by exact_mod_cast Nat.card_pos
  have h3 := hA''.le_setIntegral_chargeDensity ht hτ (hA n) hE hZc hr0.le (by
    rw [h2]
    nlinarith)
  rw [h2] at h3
  have h4 : 2 * Real.pi ^ 2 - r ≤ ∫ y in D', chargeDensity he (A n) y ∂frameVolume e := by
    by_contra! h4
    nlinarith
  have h5 := abs_setIntegral_chargeDensity_le (half_pos hδ).le ((lintegral_mono_set
    (sdiff_subset_sdiff_left (t := D') fun y hy => (hVN (hDV hy)).2.1.1)).trans hnV)
  have h6 := setIntegral_sdiff hD'm hc.integrableOn hD'D
  linarith [(abs_le.1 h5).1, min_le_left (δ / 2) (ε₀ / 16)]

/-- **Every bubble takes a unit of charge away**: the charge of the limit and the number of bubbles
are at most the charge of the connections before a late time, up to a small error. -/
theorem exists_charge_add_ncard_le (he : IsLocalFrameOn I E₄ ∞ e univ) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ ε₀ ∈ Ioc 0 θ₀, ∀ {κ : Type*} {l : Ultrafilter κ}
      {A : κ → Fin 4 → M → ℍ[ℝ]} {P : Perturbation (I := I) e q} {τ : M → ℝ}
      {𝓑 : Set (Fin 4 → M → ℍ[ℝ])} {S : Set M} {B : Fin 4 → M → ℍ[ℝ]}, IsTwist e q →
      IsExhaustion e τ → IsApproximateSolution he P τ ε₀ l A → IsBubbleLimit he P τ 𝓑 ε₀ l A S B →
      (∀ x ∈ S, HasOuterExtension I q x) → ∀ δ > 0, ∃ c₀, ∀ c ≥ c₀, ∀ᶠ n in l,
        2 * Real.pi ^ 2 * (charge he B + S.ncard) ≤
          ∫ y in {y | τ y < c}, chargeDensity he (A n) y ∂frameVolume e + δ := by
  obtain ⟨θ₀, hθ₀, hbub⟩ := exists_le_setIntegral_chargeDensity (q := q) he
  refine ⟨θ₀, hθ₀, fun ε₀ hε₀ {κ l A P τ 𝓑 S B} ht hτ h hB hx δ hδ => ?_⟩
  have hτc := hτ.contMDiff.continuous
  have hA := h.isConnection
  obtain ⟨C, hC⟩ := h.exists_energy_le
  obtain ⟨b, hb⟩ := (hB.finite.image τ).bddAbove
  obtain ⟨U, hU, hUd⟩ := hB.finite.t2_separation
  set m := S.ncard
  -- the neighbourhoods of the bubbles
  have hV (x : M) : ∃ V : Set M, x ∈ S → V ⊆ U x ∩ {y | τ y < b + 1} ∧ IsOpen V ∧ x ∈ V ∧
      ∀ D ⊆ V, D ∈ 𝓝 x → MeasurableSet D → ∀ᶠ n in l,
        2 * Real.pi ^ 2 - δ / (4 * (m + 1)) ≤
          ∫ y in D, chargeDensity he (A n) y ∂frameVolume e := by
    by_cases hxS : x ∈ S
    · obtain ⟨V, hV⟩ := hbub ε₀ hε₀ ht hτ h hB x hxS (hx x hxS) (δ / (4 * (m + 1))) (by positivity)
        (U x ∩ {y | τ y < b + 1}) (inter_mem ((hU x).2.mem_nhds (hU x).1)
          ((isOpen_lt hτc continuous_const).mem_nhds
            ((hb (mem_image_of_mem τ hxS)).trans_lt (lt_add_one b))))
      exact ⟨V, fun _ => hV⟩
    · exact ⟨∅, fun h => absurd h hxS⟩
  choose V hV using hV
  -- the energy far out
  obtain ⟨k₀, hk₀⟩ := exists_forall_measure_sdiff_le (μ := fun n =>
      (frameVolume e).withDensity fun y => ENNReal.ofReal (energyDensity he (A n) y)) (l := l)
      (C := C) (by simpa using hC) (S := fun k : ℕ => {x | (k : ℝ) < τ x})
    (fun i j hij x (hx : (j : ℝ) < τ x) => show (i : ℝ) < τ x from (Nat.cast_le.2 hij).trans_lt hx)
    (fun k => (isOpen_lt continuous_const hτc).measurableSet)
    (ENNReal.ofReal_pos.2 (show 0 < δ / 4 by positivity))
  refine ⟨max (k₀ + 1) (b + 1), fun c hc => ?_⟩
  obtain ⟨t, ht'⟩ := hB.exists_isCutNear
  obtain ⟨K, Z, -, hZc, hSZ, hZV, hcut⟩ := ht' (ENNReal.ofReal (δ / 4))
    (ENNReal.ofReal_pos.2 (by positivity)) (⋃ x ∈ S, V x) (mem_nhdsSet_iff_forall.2 fun x hxS =>
      mem_of_superset ((hV x hxS).2.1.mem_nhds (hV x hxS).2.2.1)
        (subset_biUnion_of_mem (u := V) hxS)) c
  obtain ⟨k, hk⟩ := hZc.exists_bound_of_continuousOn hτc.continuousOn
  obtain ⟨k', hk'⟩ := exists_nat_ge k
  have hZ : IsClosed Z := by
    obtain ⟨n, A', hA', -⟩ := hcut.exists
    exact hA'.isClosed
  have hZVm (x : M) (hx : x ∈ S) : MeasurableSet (Z ∩ V x) :=
    hZ.measurableSet.inter (hV x hx).2.1.measurableSet
  have hD : MeasurableSet {y | τ y < c} := (isOpen_lt hτc continuous_const).measurableSet
  have hDZ : {y | τ y < c} ∩ Z = ⋃ x ∈ hB.finite.toFinset, Z ∩ V x := by
    ext y
    simp only [mem_inter_iff, mem_iUnion, hB.finite.mem_toFinset, exists_prop]
    refine ⟨fun ⟨hyc, hyZ⟩ => ?_, fun ⟨x, hxS, hyZ, hyV⟩ => ⟨?_, hyZ⟩⟩
    · rcases hZV hyZ with h1 | h1
      · obtain ⟨x, hxS, hyV⟩ := mem_iUnion₂.1 h1
        exact ⟨x, hxS, hyZ, hyV⟩
      · exact absurd hyc (not_lt.2 (show c ≤ τ y from h1))
    · exact ((hV x hxS).1 hyV).2.trans_le ((le_max_right _ _).trans hc)
  filter_upwards [hcut, hk₀ k', hC, (eventually_all_finite hB.finite).2 fun x hxS =>
    (hV x hxS).2.2.2 (Z ∩ V x) inter_subset_right (inter_mem (mem_interior_iff_mem_nhds.1 (hSZ hxS))
      ((hV x hxS).2.1.mem_nhds (hV x hxS).2.2.1)) (hZVm x hxS)] with n ⟨A', hA', _⟩ hnk hnC hnV
  have hE : Integrable (energyDensity he (A n)) (frameVolume e) :=
    (lintegral_ofReal_ne_top_iff_integrable
      ((hA n).continuous_energyDensity (he := he)).aestronglyMeasurable
      (ae_of_all _ (energyDensity_nonneg he _))).1 (hnC.trans_lt ENNReal.coe_lt_top).ne
  have hi := (hA n).integrable_chargeDensity hE
  have h1 : 2 * Real.pi ^ 2 * charge he B = ∫ x in Z, chargeDensity he A' x ∂frameVolume e +
      ∫ x in Zᶜ, chargeDensity he (A n) x ∂frameVolume e := by
    rw [← hA'.charge_eq ENNReal.ofReal_ne_top ht hτ hB.isSolution.isConnection
      hB.isSolution.integrable, charge, mul_inv_cancel_left₀ (by positivity),
      ← integral_add_compl hZ.measurableSet
        (hA'.isConnection.integrable_chargeDensity hA'.integrable)]
    exact congrArg _ (setIntegral_congr_fun hZ.measurableSet.compl fun x hx =>
      hA'.chargeDensity_eq (hA n) hx)
  have h2 := abs_le.1 (abs_setIntegral_chargeDensity_le (by positivity) hA'.lintegral_le)
  have h3 := abs_le.1 (abs_setIntegral_chargeDensity_le (he := he) (A := A n)
    (S := Zᶜ \ {y | τ y < c}) (r := δ / 4) (by positivity) (by
      refine (lintegral_mono_set fun y hy => ?_).trans ((withDensity_apply_le _ _).trans hnk)
      refine ⟨?_, fun h5 : (k' : ℝ) < τ y => ?_⟩
      · exact (lt_add_one _).trans_le ((le_max_left _ _).trans (hc.trans (not_lt.1 hy.2)))
      · exact h5.not_ge (((le_abs_self _).trans (hk y fun h6 => hy.1 (interior_subset h6))).trans
          hk')))
  have h4 := integral_inter_add_sdiff hD (hi.integrableOn (s := Zᶜ))
  have h5 := integral_inter_add_sdiff hZ.measurableSet (hi.integrableOn (s := {y | τ y < c}))
  rw [Set.sdiff_eq, inter_comm _ Zᶜ] at h5
  have h6 : m * (2 * Real.pi ^ 2 - δ / (4 * (m + 1))) ≤
      ∫ x in {y | τ y < c} ∩ Z, chargeDensity he (A n) x ∂frameVolume e := by
    rw [hDZ, integral_biUnion_finset _ (fun x hx => hZVm x (hB.finite.mem_toFinset.1 hx))
      (fun x hx y hy hxy => ?_) fun x _ => hi.integrableOn]
    · have h7 := Finset.card_nsmul_le_sum hB.finite.toFinset _ _ fun x hx =>
        hnV x (hB.finite.mem_toFinset.1 hx)
      rwa [nsmul_eq_mul, ← ncard_eq_toFinset_card S hB.finite] at h7
    · rw [Finset.mem_coe, hB.finite.mem_toFinset] at hx hy
      exact (hUd hx hy hxy).mono (fun z hz => ((hV x hx).1 hz.2).1) fun z hz => ((hV y hy).1 hz.2).1
  have h7 : m * (δ / (4 * (m + 1))) ≤ δ / 4 := by
    rw [← div_div, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [Fintype G] in
/-- **The energy of a part**: the charge and the square of the self-dual part of the curvature. -/
theorem integral_energyDensity_le_of_eLpNorm_le (hA : IsConnection I q A)
    (hE : Integrable (energyDensity he A) (frameVolume e)) {D : Set M} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : eLpNorm (selfDualForm (selfDualCurvature he A)) 2 ((frameVolume e).restrict D) ≤
      ENNReal.ofReal δ) : ∫ x in D, energyDensity he A x ∂frameVolume e ≤
        δ ^ 2 + 2 * ∫ x in D, chargeDensity he A x ∂frameVolume e := by
  set μ := (frameVolume e).restrict D
  have h1 : ∀ x, ‖selfDualForm (selfDualCurvature he A) x‖ ^ 2 =
      energyDensity he A x - 2 * chargeDensity he A x := fun x => by
    rw [energyDensity_eq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    simp [selfDualForm]
  have hi := hE.integrableOn (s := D)
  have hc := ((hA.integrable_chargeDensity hE).integrableOn (s := D)).const_mul 2
  have h2 : ∫ x, ‖selfDualForm (selfDualCurvature he A) x‖ ^ 2 ∂μ ≤ δ ^ 2 := by
    have h3 := eLpNorm_nnreal_pow_eq_lintegral (f := selfDualForm (selfDualCurvature he A)) (μ := μ)
      (p := 2) two_ne_zero
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
      ((hi.sub hc).congr (ae_of_all _ fun x => (h1 x).symm)).aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (sq_nonneg δ) ?_
    rw [ENNReal.ofReal_pow hδ]
    refine le_of_eq_of_le ?_ (pow_le_pow_left' h 2)
    rw [ENNReal.coe_ofNat, NNReal.coe_ofNat] at h3
    simp only [ENNReal.rpow_ofNat] at h3
    rw [h3]
    exact lintegral_congr fun x => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [h1] at h2
  rw [integral_sub hi hc, integral_const_mul] at h2
  linarith

/-- **The charge of the limit** and the number of bubbles are at most the charge of the connections,
if the self-dual part of their curvature is small far out. -/
theorem exists_charge_add_ncard_le_of_eventually (he : IsLocalFrameOn I E₄ ∞ e univ) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ ε₀ ∈ Ioc 0 θ₀, ∀ {κ : Type*} {l : Ultrafilter κ}
      {A : κ → Fin 4 → M → ℍ[ℝ]} {P : Perturbation (I := I) e q} {τ : M → ℝ}
      {𝓑 : Set (Fin 4 → M → ℍ[ℝ])} {S : Set M} {B : Fin 4 → M → ℍ[ℝ]} {k : ℝ}, IsTwist e q →
      IsExhaustion e τ → IsApproximateSolution he P τ ε₀ l A → IsBubbleLimit he P τ 𝓑 ε₀ l A S B →
      (∀ x ∈ S, HasOuterExtension I q x) → (∀ δ > 0, ∃ c : ℝ, ∀ᶠ n in l,
        eLpNorm (selfDualForm (selfDualCurvature he (A n))) 2
          ((frameVolume e).restrict {x | c ≤ τ x}) ≤ ENNReal.ofReal δ) →
      (∀ᶠ n in l, charge he (A n) ≤ k) → charge he B + S.ncard ≤ k := by
  obtain ⟨θ₀, hθ₀, hle⟩ := exists_charge_add_ncard_le (q := q) he
  refine ⟨θ₀, hθ₀, fun ε₀ hε₀ {κ l A P τ 𝓑 S B k} ht hτ h hB hx hF hk => ?_⟩
  obtain ⟨C, hC⟩ := h.exists_energy_le
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set r := min δ 1
  have hr : 0 < r := lt_min hδ one_pos
  obtain ⟨c₀, hc₀⟩ := hle ε₀ hε₀ ht hτ h hB hx r hr
  obtain ⟨c, hc⟩ := hF r hr
  obtain ⟨n, hn, hnF, hnk, hnC⟩ := ((hc₀ (max c₀ c) (le_max_left _ _)).and
    (hc.and (hk.and hC))).exists
  have hE : Integrable (energyDensity he (A n)) (frameVolume e) :=
    (lintegral_ofReal_ne_top_iff_integrable
      ((h.isConnection n).continuous_energyDensity (he := he)).aestronglyMeasurable
      (ae_of_all _ (energyDensity_nonneg he _))).1 (hnC.trans_lt ENNReal.coe_lt_top).ne
  have h1 := (integral_nonneg (energyDensity_nonneg he (A n))).trans
    (integral_energyDensity_le_of_eLpNorm_le (h.isConnection n) hE hr.le
      (D := {x | τ x < max c₀ c}ᶜ) ((eLpNorm_mono_measure _ (Measure.restrict_mono (fun x hx =>
        (le_max_right c₀ c).trans (not_lt.1 hx)) le_rfl)).trans hnF))
  have h2 := integral_add_compl (isOpen_lt hτ.contMDiff.continuous
    (continuous_const (y := max c₀ c))).measurableSet
      ((h.isConnection n).integrable_chargeDensity hE)
  have h3 : ∫ x, chargeDensity he (A n) x ∂frameVolume e ≤ 2 * Real.pi ^ 2 * k := by
    rwa [charge, inv_mul_le_iff₀ (by positivity)] at hnk
  have h4 : 1 ≤ Real.pi ^ 2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
  have h5 : r + r ^ 2 / 2 ≤ 2 * Real.pi ^ 2 * δ := by
    nlinarith [min_le_left δ 1, min_le_right δ 1]
  refine le_of_mul_le_mul_left (a := 2 * Real.pi ^ 2) ?_ (by positivity)
  linarith

end FurtherProofs.PropertyP
