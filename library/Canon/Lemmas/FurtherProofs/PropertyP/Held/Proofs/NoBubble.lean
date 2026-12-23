/-
The energy of connections with small self-dual curvature and small charge does not concentrate.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.BubbleCharge

/-!
# Small charge prevents concentration

Where the energy of a family of connections concentrates, the charge is at least the order of the
group, if the self-dual curvature tends to zero.  So no energy concentrates if the charge is less.

## Main results

* `FurtherProofs.PropertyP.exists_lintegral_le_of_charge_le`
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
  {G : Type*} [Group G] [Fintype G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- **Small charge prevents concentration** of the energy. -/
theorem exists_lintegral_le_of_charge_le (ht : IsTwist e q) {τ : M → ℝ} (hτ : IsExhaustion e τ)
    {x : M} (hx : HasOuterExtension I q x) {κ : Type*} {l : Ultrafilter κ}
    {A : κ → Fin 4 → M → ℍ[ℝ]} (hA : ∀ n, IsConnection I q (A n))
    (hi : ∀ n, Integrable (energyDensity he (A n)) (frameVolume e)) {Λ : ℝ}
    (hΛ : ∀ᶠ n in l, ∀ y i, ‖selfDualCurvature he (A n) i y‖ ≤ Λ)
    (hF : Tendsto (fun n => eLpNorm (selfDualForm (selfDualCurvature he (A n))) 2 (frameVolume e)) l
      (𝓝 0))
    {a : ℝ} (ha : a < Nat.card G) (hc : ∀ᶠ n in l, charge he (A n) ≤ a) {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∫⁻ y in V, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤
      ENNReal.ofReal ε := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : ContinuousConstSMul G M := ⟨fun g => (ht.contMDiff_smul g).continuous⟩
  obtain ⟨ε₁, hε₁, hNC⟩ := exists_forall_energy_le I
  refine hNC he hA ?_ ⟨Λ, univ, univ_mem, hΛ.mono fun n hn y _ i =>
    (hn y i).trans (le_add_of_nonneg_right (by positivity))⟩ ε hε
  by_contra! hno
  set μ := frameVolume e
  have hci : ∀ n, Integrable (chargeDensity he (A n)) μ := fun n =>
    (hA n).integrable_chargeDensity (hi n)
  have hFi : ∀ n, Integrable (fun y => ∑ i, ‖selfDualCurvature he (A n) i y‖ ^ 2) μ := fun n =>
    ((hi n).sub ((hci n).const_mul 2)).congr (ae_of_all _ fun y => by
      rw [Pi.sub_apply, energyDensity_eq, add_sub_cancel_right])
  set F := fun n => ∫ y, ∑ i, ‖selfDualCurvature he (A n) i y‖ ^ 2 ∂μ
  replace hF : Tendsto F l (𝓝 0) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      ((((ENNReal.continuous_pow 2).tendsto' 0 0 (by simp))).comp hF)
    refine h1.congr fun n => ?_
    have h2 := eLpNorm_pow_eq_lintegral (selfDualForm (selfDualCurvature he (A n))) μ 2
    rw [Nat.cast_ofNat] at h2
    rw [Function.comp_apply, Function.comp_apply, h2]
    refine (Eq.trans (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => by positivity)
      (hFi n).aestronglyMeasurable) (congrArg _ (lintegral_congr fun y => ?_))).symm
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      Fin.sum_univ_succ (n := 3)]
    simp [selfDualForm]
  have hsum : ∀ n (Z : Set M), ∫ y in Z, energyDensity he (A n) y ∂μ =
      ∫ y in Z, ∑ i, ‖selfDualCurvature he (A n) i y‖ ^ 2 ∂μ +
        2 * ∫ y in Z, chargeDensity he (A n) y ∂μ := fun n Z => by
    rw [← integral_const_mul, ← integral_add (hFi n).integrableOn
      ((hci n).integrableOn.const_mul 2)]
    exact integral_congr_ae (ae_of_all _ fun y => energyDensity_eq he (A n) y)
  have hF0 : ∀ n (Z : Set M), 0 ≤ ∫ y in Z, ∑ i, ‖selfDualCurvature he (A n) i y‖ ^ 2 ∂μ ∧
      ∫ y in Z, ∑ i, ‖selfDualCurvature he (A n) i y‖ ^ 2 ∂μ ≤ F n := fun n Z =>
    ⟨integral_nonneg fun y => by positivity,
      setIntegral_le_integral (hFi n) (ae_of_all _ fun y => by positivity)⟩
  have hcharge : ∀ n, ∫ y, chargeDensity he (A n) y ∂μ = 2 * Real.pi ^ 2 * charge he (A n) :=
    fun n => (mul_inv_cancel_left₀ (by positivity) _).symm
  -- the energy is bounded
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, ∀ᶠ n in l, ((frameVolume e).withDensity fun y =>
      ENNReal.ofReal (energyDensity he (A n) y)) univ ≤ C := by
    refine ⟨(1 + 4 * Real.pi ^ 2 * a).toNNReal, ?_⟩
    filter_upwards [hc, hF.eventually_le_const one_pos] with n hn hn'
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (energyDensity_nonneg he _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hsum n univ
    simp only [Measure.restrict_univ] at h1
    rw [h1, hcharge]
    have h2 : 2 * Real.pi ^ 2 * charge he (A n) ≤ 2 * Real.pi ^ 2 * a := by gcongr
    linarith
  have hann : ∀ ε > 0, ∃ V ∈ 𝓝 x, ∀ W ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V \ W, ENNReal.ofReal (energyDensity he (A n) y) ∂μ ≤ ENNReal.ofReal ε :=
    fun ε hε => by
      obtain ⟨V, hV, hVn⟩ := exists_nhds_forall_measure_sdiff_le hC x (ENNReal.ofReal_pos.2 hε)
      exact ⟨V, hV, fun W hW => (hVn W hW).mono fun n hn => (withDensity_apply_le _ _).trans hn⟩
  -- the connections are changed near the orbit
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  set r : ℝ := min (ε₁ / 8) (Real.pi ^ 2 * (Nat.card G - a)) with hr
  have hr0 : 0 < r := lt_min (by positivity) (mul_pos (by positivity) (sub_pos.2 ha))
  obtain ⟨D, hD, hDK, hcut⟩ := exists_isCut_near he 0 ht hA hx hann hxK
    (fun y _ _ => ⟨univ, univ_mem, hΛ.mono fun n hn y _ i => hn y i⟩) (ENNReal.ofReal_pos.2 hr0)
  have hDZ : D ⊆ ⋃ g : G, (fun y => g • y) '' D := fun y hy =>
    mem_iUnion.2 ⟨1, y, hy, one_smul G y⟩
  obtain ⟨n, hn, hne, hnF, hnc⟩ := (hcut.and ((hno _ (mem_of_superset hD hDZ)).and
    ((hF.eventually_lt_const (show 0 < r by exact hr0)).and hc))).exists
  obtain ⟨A', hA'⟩ := hn (A n) (hA n) fun y _ => ⟨rfl, fun _ => rfl⟩
  set Z := ⋃ g : G, (fun y => g • y) '' D with hZ
  have hZc : IsCompact Z := (isCompact_iUnion fun g : G =>
    hK.image (continuous_const_smul g)).of_isClosed_subset hA'.isClosed (iUnion_mono fun g =>
      image_mono hDK)
  have h1 : ε₁ < ∫ y in Z, energyDensity he (A n) y ∂μ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n).integrableOn (ae_of_all _
      (energyDensity_nonneg he _)), ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε₁.le] at hne
    exact hne
  have h2 := hA'.le_setIntegral_chargeDensity ht hτ (hA n) (hi n) hZc hr0.le (by
    linarith [hsum n Z, hF0 n Z, min_le_left (ε₁ / 8) (Real.pi ^ 2 * (Nat.card G - a))])
  have h3 := integral_add_compl hZc.measurableSet (hci n)
  rw [hcharge] at h3
  have h4 : 0 ≤ ∫ y in Zᶜ, energyDensity he (A n) y ∂μ :=
    integral_nonneg (energyDensity_nonneg he _)
  have h5 : 2 * Real.pi ^ 2 * charge he (A n) ≤ 2 * Real.pi ^ 2 * a := by gcongr
  have h6 : r ≤ Real.pi ^ 2 * (Nat.card G - a) := min_le_right _ _
  linarith [hsum n Zᶜ, hF0 n Zᶜ]

end FurtherProofs.PropertyP
