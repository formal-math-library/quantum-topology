/-
Regular solutions on a half of a long neck with given limits.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.CriticalForm
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SliceLinearization
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.FormLimit
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfSolutions
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.RegularToward
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.RegularGauge

/-!
# Regular solutions on a half with given limits

On a half of a long neck a regular solution with insertions tends to a critical point on the slices
of the neck.  Gauge transformations of the half which do not depend on the time on the neck change
the limit, and they can be chosen so that the solution stays bounded on the other ends.

## Main results

* `FurtherProofs.PropertyP.IsQuietHalf.exists_hasGap`: solutions have a gap.
* `FurtherProofs.PropertyP.IsQuietHalf.exists_isRegularToward`: limits of regular solutions.
* `FurtherProofs.PropertyP.IsQuietHalf.exists_isRegularToward_gaugeTransform`: regular solutions
  with other limits.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  {G : Type*} [Group G] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ}
  {P : Perturbation (I := I) e q} {s τ τ₁ : M → ℝ} {A : Fin 4 → M → ℍ[ℝ]}

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [Fintype G] in
/-- **Solutions are quiet** after some time. -/
theorem IsQuietPart.exists_isQuiet_of_isSolution {𝓑 : Set (Fin 4 → M → ℍ[ℝ])}
    (h : IsQuietPart he P τ 𝓑) (hτ : Measurable τ) (hA : IsSolution he P A) {δ : ℝ≥0}
    (hδ : 0 < δ) : ∃ t : ℝ, 1 ≤ t ∧ IsQuiet he q τ 𝓑 A t δ := by
  obtain ⟨ε, hε, H⟩ := h.exists_isQuiet
  obtain ⟨T, hT⟩ := H δ hδ
  obtain ⟨b, hb⟩ := exists_setIntegral_energyDensity_le hA.integrable hτ (NNReal.coe_pos.2 hε)
  refine ⟨max 1 (max T (b + T)), le_max_left _ _, hT A _ hA.isConnection
    ((le_max_left _ _).trans (le_max_right _ _)) (fun x _ i => hA.selfDualCurvature_add i x) ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hA.integrable.integrableOn
    (.of_forall (energyDensity_nonneg he _)), ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (hb _ (by
    linarith [(le_max_right T (b + T)).trans (le_max_right (1 : ℝ) _)]))

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N] [MulAction G N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E' ∞ f univ} {κ : Type*}
  {S : SliceTerm hf q} {x : κ → Fin 3 → N → ℍ[ℝ]} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M} {β : Fin 3 → N → ℍ[ℝ]}

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [Fintype G] [BoundarylessManifold J N]
  [CompactSpace N] [T2Space N] in
/-- **Solutions on a half have a gap.** -/
theorem IsQuietHalf.exists_hasGap (hH : IsQuietHalf he P τ₁ s τ S x R j) (hA : IsSolution he P A) :
    ∃ C, HasGap (I := I) e q A C := by
  obtain ⟨𝓑₁, 𝓑, -, -, hQ⟩ := hH.exists_hasQuietEnds
  obtain ⟨δ, hδ, h⟩ := hQ.exists_hasGap
  obtain ⟨t, -, ht⟩ := hQ.exists_isQuiet_of_isSolution
    hH.isExhaustion.contMDiff.continuous.measurable hA hδ
  exact (h t).imp fun C hC => hC A hA.isConnection ht

omit [T2Space M] [SigmaCompactSpace M] [Fintype G] [BoundarylessManifold J N] [T2Space N] in
/-- **Bounded transforms** of solutions with a limit on the neck. -/
theorem IsQuietHalf.exists_norm_gaugeTransform_le (hH : IsQuietHalf he P τ₁ s τ S x R j)
    (hA : IsSolution he P A) (hβ : IsConnection J q β) (hlim : HasFormLimit s R j A β) :
    ∃ g ∈ gaugeGroup I q, (∀ t y, 0 < t → g (j (t, y)) = 1) ∧
      ∃ K, ∀ i y, ‖gaugeTransform e g A i y‖ ≤ K := by
  obtain ⟨𝓑₁, 𝓑, hQ, -, -⟩ := hH.exists_hasQuietEnds
  obtain ⟨δ, hδ, h⟩ := hQ.exists_mem_gaugeGroup
  obtain ⟨t, ht1, ht⟩ := hQ.exists_isQuiet_of_isSolution hH.continuous_left.measurable hA hδ
  obtain ⟨g, hg, hg1, K₁, T₁, hK₁⟩ := h A t hA.isConnection ht1 ht
  obtain ⟨T₂, K₂, hK₂⟩ := hH.isProductEnd.exists_forall_norm_le hβ hlim
  have hs := hH.isNeckTimeFunction.contMDiff.continuous
  obtain ⟨K, hK⟩ := (hH.isExhaustion.isCompact_le (max 1 (max T₁ T₂))).exists_bound_of_continuousOn
    (continuous_pi fun i =>
      (hA.isConnection.gaugeTransform hH.isTwist he hg i).1.continuous).continuousOn
  have hg2 : ∀ y, 0 < s y → g y = 1 := fun y hy =>
    hg1 y (not_lt.1 fun h4 => (hH.isTimeUnion.disjoint y h4).not_gt hy)
  refine ⟨g, hg, fun t y h1 => hg2 _ ((hH.isProductEnd.height (t, y) h1).symm ▸ h1),
    max K (max K₁ K₂), fun i y => ?_⟩
  rcases le_or_gt (τ y) (max 1 (max T₁ T₂)) with hy | hy
  · exact ((norm_le_pi_norm (fun i => gaugeTransform e g A i y) i).trans (hK y hy)).trans
      (le_max_left _ _)
  obtain ⟨hy1, hy2⟩ := max_lt_iff.1 hy
  obtain ⟨hy2, hy3⟩ := max_lt_iff.1 hy2
  refine le_trans ?_ (le_max_right _ _)
  rcases hH.isTimeUnion.pos_or_pos y hy1 with h3 | h3
  · exact (hK₁ i y (hy2.trans_eq (hH.isTimeUnion.left y h3))).trans (le_max_left _ _)
  · rw [gaugeTransform_congr (u := 1) (by
      filter_upwards [(isOpen_lt continuous_const hs).mem_nhds h3] with z hz using hg2 z hz),
      gaugeTransform_one]
    exact (hK₂ y (hy3.trans_eq (hH.isTimeUnion.right y h3)) i).trans (le_max_right _ _)

variable {X : Fin 4 → M → ℍ[ℝ]}

omit [I.Boundaryless] [SigmaCompactSpace M] [Fintype G] in
/-- **Limits on the neck.** -/
theorem IsQuietHalf.hasEndLimit (hH : IsQuietHalf he P τ₁ s τ S x R j) (hA : IsConnection I q A)
    (hβ : S.IsCritical β) (hlim : HasExpLimit s R j A β) (hX : IsConnection I q X)
    (hXβ : ∀ t, 1 ≤ t → IsConstantAt R j X β t) : HasEndLimit he P s A X := by
  have h := hH.isProductEnd
  have hs := hH.isNeckTimeFunction.contMDiff.continuous
  obtain ⟨δ, hδ, K, hK⟩ := hlim
  have h1 : ∀ y, 1 ≤ s y →
      ‖toForm (A - X) y‖ ≤ 4 * |K| * Real.exp (-δ * |s y - 0|) := fun y hy => by
    have h0 : 0 < s y := one_pos.trans_le hy
    rw [sub_zero, abs_of_pos h0]
    refine (norm_le_sum_norm _).trans ((Finset.sum_le_card_nsmul _ _ (|K| * Real.exp (-δ * s y))
      fun i _ => ?_).trans_eq (by simp [mul_assoc]))
    obtain ⟨z, hz⟩ := h.exists_eq h0
    have h2 := hK y hy i
    have h3 := h.isProductPart.apply_eq_of_isConstantAt (hXβ _ hy) z i
    rw [← hz, j.left_inv (h.mem_source (p := (s y, z)) h0), ← h3, hz] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le)
  have hc : Continuous (toForm (A - X)) := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => ((hA.sub hX) i).1.continuous)
  have := isLocallyFiniteMeasure_frameVolume he
  have hL := hH.isExhaustion.isCompact_le 1
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn hc.continuousOn
  have hsτ : ∀ y, 0 < s y → s y < 1 → τ y ≤ 1 := fun y hy hy1 =>
    (hH.isTimeUnion.right y hy).trans_le hy1.le
  refine ⟨hX, fun i y hy => h.selfDualCurvature_add_eq_zero he hH.isEndTerm hX hβ hXβ hy i, ?_,
    ⟨⟨max C (4 * |K|), by positivity⟩, fun y hy => ?_⟩⟩
  · have h2 : {y | 0 < s y} ⊆ {y | τ y ≤ 1} ∪ s ⁻¹' Ici 1 := fun y hy =>
      (lt_or_ge (s y) 1).imp (hsτ y hy) id
    rw [memLp_indicator_iff_restrict (measurableSet_lt measurable_const hs.measurable)]
    refine MemLp.mono_measure (Measure.restrict_mono h2 le_rfl) ⟨hc.aestronglyMeasurable,
      (eLpNorm_restrict_union_le one_le_two ENNReal.ofNat_ne_top _ _ _).trans_lt
        (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)⟩
    · have : IsFiniteMeasure ((frameVolume e).restrict {y | τ y ≤ 1}) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hL.measure_lt_top⟩
      exact (MemLp.of_bound hc.aestronglyMeasurable C
        (ae_restrict_of_forall_mem hL.measurableSet hC)).2
    · obtain ⟨D, hD⟩ := h.exists_eLpNorm_le_of_exp hf he hs.measurable hδ
      refine (hD (toForm (A - X)) (Ici 1) (4 * |K|) 0 0 measurableSet_Ici
        (Ici_subset_Ioi.2 one_pos) (by positivity) (fun y hy => (h1 y hy).trans ?_) 2
          (by simp)).trans_lt ENNReal.ofReal_lt_top
      gcongr
      exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rcases lt_or_ge (s y) 1 with hy1 | hy1
    · exact (hC y (hsτ y hy hy1)).trans (le_max_left _ _)
    · refine (h1 y hy1).trans (le_trans ?_ (le_max_right _ _))
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by
        nlinarith [abs_nonneg (s y - 0)]))

omit [T2Space M] [SigmaCompactSpace M] [Fintype G] [BoundarylessManifold J N] [T2Space N]
  [CompactSpace N] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] in
/-- **Transforms of forms which do not depend on the time** on a product end. -/
theorem IsProductEnd.isConstantAt_gaugeTransform (h : IsProductEnd G f e s R j)
    (he : IsLocalFrameOn I E₄ ∞ e univ) (ht : IsTwist e q) (hs : Continuous s)
    (hX : IsConnection I q X) (hXβ : ∀ t, 1 ≤ t → IsConstantAt R j X β t) {u : M → ℍ[ℝ]}
    (hu : u ∈ gaugeGroup I q) {v : N → ℍ[ℝ]} (hv : v ∈ gaugeGroup J q)
    (huv : ∀ t y, 1 ≤ t → u (j (t, y)) = v y) {t : ℝ} (h1 : 1 ≤ t) :
    IsConstantAt R j (gaugeTransform e u X) (gaugeTransform f v β) t := by
  refine h.isProductPart.isConstantAt_of_apply_eq fun y i => ?_
  have hc : ContinuousOn (fun t => gaugeTransform e u X i (j (t, y))) (Ici (1 : ℝ)) :=
    (hX.gaugeTransform ht he hu i).1.continuous.comp_continuousOn (j.continuousOn.comp
      (Continuous.prodMk_left y).continuousOn fun t ht => h.mem_source (one_pos.trans_le ht))
  refine (show EqOn _ (fun _ => _) (Ioi (1 : ℝ)) from fun t ht => ?_).of_subset_closure hc
    continuousOn_const Ioi_subset_Ici_self (closure_Ioi (1 : ℝ)).ge h1
  have ht0 : 0 < t := one_pos.trans ht
  have h2 := h.norm_gaugeTransform_sub_of_eq (A := X) (β := β) hs hv huv (x := j (t, y))
    ((h.height (t, y) ht0).symm ▸ ht) i
  rw [j.left_inv (h.mem_source (p := (t, y)) ht0),
    h.isProductPart.apply_eq_of_isConstantAt (hXβ t (le_of_lt ht)) y i, sub_self, norm_zero] at h2
  exact sub_eq_zero.1 (norm_eq_zero.1 h2)

omit [T2Space M] [SigmaCompactSpace M] [Fintype G] in
/-- **Limits of transforms.** -/
theorem HasEndLimit.gaugeTransform (h : HasEndLimit he P s A X) (ht : IsTwist e q)
    (hs : Measurable s) (hA : IsConnection I q A) {u : M → ℍ[ℝ]} (hu : u ∈ gaugeGroup I q) :
    HasEndLimit he P s (PropertyP.gaugeTransform e u A) (PropertyP.gaugeTransform e u X) where
  isConnection := h.isConnection.gaugeTransform ht he hu
  selfDualCurvature_add i y hy := by
    rw [selfDualCurvature_gaugeTransform he hu.1 (ne_zero_of_mem_gaugeGroup hu)
      (fun i => (h.isConnection i).1), P.gaugeTransform i y h.isConnection hu, ← add_mul,
      ← mul_add, h.selfDualCurvature_add i y hy, mul_zero, zero_mul]
  memLp := by
    have hc := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      (((hA.gaugeTransform ht he hu).sub (h.isConnection.gaugeTransform ht he hu)) i).1.continuous)
    refine h.memLp.of_le (hc.aestronglyMeasurable.indicator (measurableSet_lt measurable_const hs))
      (.of_forall fun y => ?_)
    rw [norm_indicator_eq_indicator_norm, norm_indicator_eq_indicator_norm]
    exact indicator_le_indicator (norm_toForm_gaugeTransform_sub hu.2.1 y).le
  exists_norm_le := h.exists_norm_le.imp fun m hm y hy =>
    (norm_toForm_gaugeTransform_sub hu.2.1 y).trans_le (hm y hy)

section Insertions

variable {ι κ' Φ : Type*} [Fintype ι] [Fintype κ'] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  {C : Insertions e G ι κ' Φ} {p : ι → M}

omit [BoundarylessManifold J N] in
/-- **Limits of regular solutions**, after a gauge transformation. -/
theorem IsQuietHalf.exists_isRegularToward [J.Boundaryless] {k : κ} {b : ℝ}
    {z : (Fin 4 → M → ℍ[ℝ]) × (ι → M)} (hH : IsQuietHalf he P τ₁ s τ S x R j)
    (hC : C.IsAdmissible P) (hz : z ∈ insertionsToward he P hf R j C (x k) b)
    (hreg : IsRegularInsertion he P C z.1 z.2) :
    ∃ w ∈ gaugeGroup J q, ∃ X A, IsGaugeEquivalent e q z.1 A ∧
      HasExpLimit s R j A (gaugeTransform f w (x k)) ∧
      (∀ t, 1 ≤ t → IsConstantAt R j X (gaugeTransform f w (x k)) t) ∧
        IsRegularToward he P C s X A z.2 := by
  obtain ⟨ha, hb, hk, -, hp, hval⟩ := hz
  have h := hH.isProductEnd
  have ht := hH.isTwist
  have ht' := hH.isTwist_slice
  have hs := hH.isNeckTimeFunction.contMDiff.continuous
  obtain ⟨w, hw, g₁, hg₁, -, hlim⟩ := hH.isQuietSystem.exists_hasExpLimit h ht ht' hs hH.isEndTerm
    ha.isConnection ha.integrable (c := 0) (fun y _ i => ha.selfDualCurvature_add i y) hk 0
  have hβ := (hH.isQuietSystem.isCritical k).gaugeTransform ht' hw
  obtain ⟨g₂, hg₂, hg1, hgK⟩ := hH.exists_norm_gaugeTransform_le (ha.gaugeTransform hg₁ ht) hβ.1
    hlim.hasFormLimit
  have hg := mul_mem hg₁ hg₂
  have hlim' := hlim.gaugeTransform h he hf ht ht' hs (ha.isConnection.gaugeTransform ht he hg₁)
    hβ.1 hg₂ (one_mem _) fun t y h1 => hg1 t y (one_pos.trans_le h1)
  rw [gaugeTransform_one] at hlim'
  rw [← gaugeTransform_mul (hg₁.1.mdifferentiable (by simp)) (hg₂.1.mdifferentiable (by simp))
    (ne_zero_of_mem_gaugeGroup hg₁)] at hgK hlim'
  obtain ⟨X, hX, hXβ⟩ := h.isProductPart.exists_isConnection he ht ht' hs isOpen_Ioi
    (isClosed_Ici (a := 1)) (Ici_subset_Ioi.2 one_pos) hβ.1
  obtain ⟨N₀, hN₀⟩ := hH.exists_structureFunction_le
  obtain ⟨C₁, hC₁⟩ := hH.exists_isSobolevPiece
  have ha' := ha.gaugeTransform hg ht
  refine ⟨w, hw, X, _, ⟨_, hg, rfl⟩, hlim', hXβ, ha', hgK, hH.exists_hasGap ha',
    hH.hasEndLimit ha'.isConnection hβ hlim' hX hXβ, hp, ?_, hreg.gaugeTransform ht
      (hH.isExhaustion.isEmbedded he hC₁ q) (denseRange_smoothJet ht
        ht.isIsometricAction_twistForm.isTwistedProjection hH.isExhaustion) hN₀ hC ha.isConnection
          hb hg hgK hval⟩
  rw [hC.value_gaugeTransform ht he ha.isConnection hg, hval, map_zero]

omit [T2Space N] in
/-- **Regular solutions with other limits**: a gauge transformation which does not depend on the
time on the neck is changed on the other ends so that the solution stays bounded. -/
theorem IsQuietHalf.exists_isRegularToward_gaugeTransform (hH : IsQuietHalf he P τ₁ s τ S x R j)
    (hC : C.IsAdmissible P) (hA : IsRegularToward he P C s X A p) (hβ : IsConnection J q β)
    (hlim : HasExpLimit s R j A β) {u : M → ℍ[ℝ]} (hu : u ∈ gaugeGroup I q) {v : N → ℍ[ℝ]}
    (hv : v ∈ gaugeGroup J q) (huv : ∀ t y, 1 ≤ t → u (j (t, y)) = v y) :
    ∃ u' ∈ gaugeGroup I q, (∀ t y, 1 ≤ t → u' (j (t, y)) = v y) ∧
      IsRegularToward he P C s (gaugeTransform e u' X) (gaugeTransform e u' A) p := by
  have h := hH.isProductEnd
  have ht := hH.isTwist
  have hs := hH.isNeckTimeFunction.contMDiff.continuous
  have ha := hA.isSolution
  obtain ⟨g, hg, hg1, hgK⟩ := hH.exists_norm_gaugeTransform_le (ha.gaugeTransform hu ht)
    (hβ.gaugeTransform hH.isTwist_slice hf hv) (hlim.gaugeTransform h he hf ht hH.isTwist_slice hs
      ha.isConnection hβ hu hv huv).hasFormLimit
  have hu' := mul_mem hu hg
  rw [← gaugeTransform_mul (hu.1.mdifferentiable (by simp)) (hg.1.mdifferentiable (by simp))
    (ne_zero_of_mem_gaugeGroup hu)] at hgK
  obtain ⟨N₀, hN₀⟩ := hH.exists_structureFunction_le
  obtain ⟨C₁, hC₁⟩ := hH.exists_isSobolevPiece
  refine ⟨_, hu', fun t y h1 => ?_, ha.gaugeTransform hu' ht, hgK,
    hA.exists_hasGap.imp fun _ hK => hK.gaugeTransform ht hu',
    hA.hasEndLimit.gaugeTransform ht hs.measurable ha.isConnection hu', hA.mem_domain, ?_,
    hA.isRegular.gaugeTransform ht (hH.isExhaustion.isEmbedded he hC₁ q) (denseRange_smoothJet ht
      ht.isIsometricAction_twistForm.isTwistedProjection hH.isExhaustion) hN₀ hC ha.isConnection
        hA.exists_norm_le hu' hgK hA.value_eq_zero⟩
  · rw [Pi.mul_apply, huv t y h1, hg1 t y (one_pos.trans_le h1), mul_one]
  · rw [hC.value_gaugeTransform ht he ha.isConnection hu', hA.value_eq_zero, map_zero]

end Insertions

end FurtherProofs.PropertyP
