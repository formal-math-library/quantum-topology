/-
Cauchy-Riemann operators on the half plane with marked points that differ by a term of order zero
that vanishes at the ends differ by a compact operator.
-/
import Canon.Lemmas.FloerAnalysis.CR.CompactMultiplication
import Canon.Lemmas.FloerAnalysis.TRI.WeightedSubstitution
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Evaluation

/-!
# Compact terms of order zero

On a compact set off the marked points the representatives of a bounded set of sections are bounded
and equicontinuous, so that a bounded term of order zero, cut off to this set, is compact.  A term
that is small off compact sets is a limit in norm of such ones.

## Main results

* `ScaledHalfPlane.exists_linear_representative`: the representatives depend linearly on the
  section.
* `ScaledHalfPlane.isCompactOperator_sub`: the difference of two operators is compact.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
open KnotContact (upperHalf)
open FloerAnalysis

noncomputable section

namespace ScaledHalfPlane

/-- A limit in norm of compact operators is compact. -/
theorem isCompactOperator_of_norm_sub_le {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {T : V →L[ℝ] W}
    (h : ∀ ε > 0, ∃ G : V →L[ℝ] W, IsCompactOperator G ∧ ‖T - G‖ ≤ ε) : IsCompactOperator T := by
  choose G hG hTG using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  have hlim : Tendsto G atTop (𝓝 T) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _)
      (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [norm_sub_rev]
    exact hTG n
  exact isCompactOperator_of_tendsto hlim (.of_forall hG)

/-- Extension by zero from a measurable set. -/
theorem exists_extend {α E : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set α} (hK : MeasurableSet K) :
    ∃ T : Lp E p (μ.restrict K) →L[ℝ] Lp E p μ, ∀ f, T f =ᵐ[μ] K.indicator f := by
  refine exists_continuousLinearMap_toLp
    (fun f : Lp E p (μ.restrict K) => K.indicator (f : α → E)) (fun f g => ?_) (fun c f => ?_)
    zero_le_one (fun f => ?_) fun f => ?_
  · filter_upwards [(ae_restrict_iff' hK).1 (Lp.coeFn_add f g)] with z hz
    by_cases h : z ∈ K
    · simpa only [indicator_of_mem h, Pi.add_apply] using hz h
    · simp [h]
  · filter_upwards [(ae_restrict_iff' hK).1 (Lp.coeFn_smul c f)] with z hz
    by_cases h : z ∈ K
    · simpa only [indicator_of_mem h, Pi.smul_apply] using hz h
    · simp [h]
  · exact (aestronglyMeasurable_indicator_iff hK).2 (Lp.aestronglyMeasurable f)
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict hK, one_mul, ofReal_norm, Lp.enorm_def]

variable {d : ℕ} {X : Finset ℂ} {C : ℝ} {w : ℂ → ℝ}

/-- The representatives can be chosen to depend linearly on the section. -/
theorem exists_linear_representative (hX : IsMarking X) (hw : IsWeight X C w)
    (F : ℝ → Submodule ℝ (Fin d → ℂ)) :
    ∃ (v : sections X w F →ₗ[ℝ] ℂ → Fin d → ℂ) (D : ℝ), 0 ≤ D ∧ ∀ ξ,
      (fun z => (ξ.1 z).1) =ᵐ[area X w] v ξ ∧ (∀ z ∈ upperHalf \ X, w z * ‖v ξ z‖ ≤ D * ‖ξ‖) ∧
        ∀ z ∈ upperHalf \ X, ∀ z' ∈ upperHalf \ X, ‖z' - z‖ ≤ scale X z / 4 →
          w z * ‖v ξ z' - v ξ z‖ ≤ D * √(‖z' - z‖ / scale X z) * ‖ξ‖ := by
  obtain ⟨D, hD, h⟩ := exists_representative d X.card C
  choose v hvc _ hv hb hh _ using h X w hX le_rfl hw F
  have hadd : ∀ ξ η, EqOn (v (ξ + η)) (v ξ + v η) (upperHalf \ X) := fun ξ η => by
    refine eqOn_of_ae_eq hX hw (hvc _) ((hvc ξ).add (hvc η)) ?_
    filter_upwards [hv ξ, hv η, hv (ξ + η), Lp.coeFn_add ξ.1 η.1] with z h1 h2 h3 h4
    rw [Pi.add_apply, ← h1, ← h2, ← h3]
    exact congrArg Prod.fst h4
  have hsmul : ∀ (c : ℝ) ξ, EqOn (v (c • ξ)) (c • v ξ) (upperHalf \ X) := fun c ξ => by
    refine eqOn_of_ae_eq hX hw (hvc _) (continuousOn_const.smul (hvc ξ)) ?_
    filter_upwards [hv ξ, hv (c • ξ), Lp.coeFn_smul c ξ.1] with z h1 h2 h3
    rw [Pi.smul_apply, ← h1, ← h2]
    exact congrArg Prod.fst h3
  classical
  let V : sections X w F →ₗ[ℝ] ℂ → Fin d → ℂ :=
    { toFun := fun ξ => (upperHalf \ X).indicator (v ξ)
      map_add' := fun ξ η => by
        rw [← indicator_add', indicator_congr (hadd ξ η)]
      map_smul' := fun c ξ => by
        rw [RingHom.id_apply, indicator_congr (hsmul c ξ)]
        exact indicator_const_smul _ c (v ξ) }
  have hV : ∀ ξ, ∀ z ∈ upperHalf \ X, V ξ z = v ξ z := fun ξ z hz => indicator_of_mem hz _
  refine ⟨V, D, hD, fun ξ => ⟨?_, fun z hz => ?_, fun z hz z' hz' h => ?_⟩⟩
  · filter_upwards [hv ξ, ae_mem_area X w] with z h1 h2
    rw [h1, hV ξ z h2]
  · rw [hV ξ z hz]
    exact hb ξ z hz
  · rw [hV ξ z hz, hV ξ z' hz']
    exact hh ξ z hz z' hz'.1 h

/-- Multiplication by a bounded field is compact on compact sets off the marked points. -/
theorem isCompactOperator_restrict (hX : IsMarking X) (hw : IsWeight X C w)
    {F : ℝ → Submodule ℝ (Fin d → ℂ)} {K : Set ℂ} (hK : IsCompact K) (hKs : K ⊆ upperHalf \ X)
    {D : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} (hD : AEStronglyMeasurable D (area X w)) {M : ℝ}
    (hM : ∀ z ∈ K, ‖D z‖ ≤ M)
    (T : sections X w F →L[ℝ] Lp (Fin d → ℂ) 4 ((area X w).restrict K))
    (hT : ∀ ξ, T ξ =ᵐ[(area X w).restrict K] fun z => D z (ξ.1 z).1) : IsCompactOperator T := by
  obtain ⟨v, A, hA, hv⟩ := exists_linear_representative hX hw F
  have hwc : ContinuousOn w K := hw.contDiffOn.continuousOn.mono hKs
  have hXc : ContinuousOn (scale X) K := fun z hz =>
    (contDiffAt_scale hX.1 (hKs hz).2).continuousAt.continuousWithinAt
  obtain ⟨a, ha, hwa⟩ := hK.exists_forall_le' hwc fun z hz => hw.pos z (hKs hz)
  obtain ⟨r, hr, hXr⟩ := hK.exists_forall_le' hXc fun z hz => scale_pos hX.1 (hKs hz).2
  have hvr : ∀ ξ, (fun z => (ξ.1 z).1) =ᵐ[(area X w).restrict K] v ξ := fun ξ =>
    ae_restrict_of_ae (hv ξ).1
  refine isCompactOperator_of_equicontinuous_rep T v D K M (max (A / a) 1) hD.restrict hM
    (ae_restrict_mem hK.measurableSet) (fun ξ => ?_) (fun ξ z hz => ?_) (fun ξ => ?_) (fun ξ => ?_)
    (fun ε hε => ?_) fun ε hε => ⟨K, subset_rfl, hK.measurableSet, hK.totallyBounded, ?_,
      fun z hz hz' => absurd hz hz'⟩
  · filter_upwards [hT ξ, hvr ξ] with z h1 h2
    rw [h1, ← h2]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    rw [div_mul_eq_mul_div, le_div_iff₀' ha]
    exact (mul_le_mul_of_nonneg_right (hwa z hz) (norm_nonneg _)).trans ((hv ξ).2.1 z (hKs hz))
  · refine AEStronglyMeasurable.congr ?_ (hvr ξ)
    exact (continuous_fst.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ξ.1)).restrict
  · rw [← eLpNorm_congr_ae (hvr ξ)]
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      ((eLpNorm_mono fun z => norm_fst_le (ξ.1 z)).trans ?_)
    rw [← Lp.enorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))
  · have hδ : 0 < r * (ε * a / (A + 1)) ^ 2 := by positivity
    refine ⟨min (r / 4) (r * (ε * a / (A + 1)) ^ 2), lt_min (by positivity) hδ,
      fun ξ z hz z' hz' h => ?_⟩
    rw [lt_min_iff, dist_eq_norm] at h
    have h1 := (hv ξ).2.2 z' (hKs hz') z (hKs hz) (by linarith [hXr z' hz'])
    have h2 : √(‖z - z'‖ / scale X z') ≤ ε * a / (A + 1) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [div_le_iff₀' (hr.trans_le (hXr z' hz'))]
      exact h.2.le.trans (mul_le_mul_of_nonneg_right (hXr z' hz') (by positivity))
    have h3 : A * (ε * a / (A + 1)) ≤ ε * a := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hε ha]
    refine le_of_mul_le_mul_left ?_ ha
    calc a * ‖v ξ z - v ξ z'‖ ≤ w z' * ‖v ξ z - v ξ z'‖ := by gcongr; exact hwa z' hz'
      _ ≤ A * √(‖z - z'‖ / scale X z') * ‖ξ‖ := h1
      _ ≤ A * (ε * a / (A + 1)) * ‖ξ‖ := by gcongr
      _ ≤ a * (ε * ‖ξ‖) := by nlinarith [norm_nonneg ξ]
  · rw [Measure.restrict_apply_self, area, withDensity_apply _ hK.measurableSet]
    refine (setLIntegral_lt_top_of_bddAbove (f := fun z => (w z ^ 4 * density X z).toNNReal)
      ((Measure.restrict_le_self _).trans_lt hK.measure_lt_top).ne (hK.bddAbove_image ?_)).ne
    refine continuous_real_toNNReal.comp_continuousOn ((hwc.pow 4).mul ?_)
    exact ((hXc.pow 2).inv₀ fun z hz => (pow_pos (scale_pos hX.1 (hKs hz).2) 2).ne').congr
      fun z hz => density_eq hX.1 (hKs hz).2

/-- **Compactness.**  Operators whose terms of order zero have the same limits near infinity and the
marked points differ by a compact one. -/
theorem isCompactOperator_sub (hX : IsMarking X) (hw : IsWeight X C w)
    (F : ℝ → Submodule ℝ (Fin d → ℂ)) {B B' : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}
    (hB : GLUA.IsBoundedField (area X w) (symbol X B))
    (hB' : GLUA.IsBoundedField (area X w) (symbol X B'))
    (h : ∀ ε > 0, ∃ K ⊆ upperHalf \ X, IsCompact K ∧ ∀ z ∈ upperHalf \ X, z ∉ K →
      scale X z * ‖B z - B' z‖ ≤ ε)
    (hbd : ∃ M, ∀ z ∈ upperHalf \ X, scale X z * ‖B z - B' z‖ ≤ M) :
    IsCompactOperator (operator X w F B - operator X w F B') := by
  obtain ⟨M, hM⟩ := hbd
  have hD : AEStronglyMeasurable (fun z => scale X z • (B z - B' z)) (area X w) := by
    have h1 := ((ContinuousLinearMap.compL ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ))
      (Fin d → ℂ)).flip (.inl ℝ _ _)).continuous.comp_aestronglyMeasurable (hB.1.sub hB'.1)
    refine h1.congr (.of_forall fun z => ?_)
    ext e i
    simp [symbol, smul_sub]
  have hDn : ∀ z ∈ upperHalf \ X, ‖scale X z • (B z - B' z)‖ = scale X z * ‖B z - B' z‖ :=
    fun z hz => by rw [norm_smul, Real.norm_of_nonneg (scale_pos hX.1 hz.2).le]
  have hT : ∀ ξ, (operator X w F B - operator X w F B') ξ =ᵐ[area X w] fun z =>
      (scale X z • (B z - B' z)) (ξ.1 z).1 := fun ξ => by
    rw [operator, dif_pos hB, operator, dif_pos hB', sub_apply]
    refine (Lp.coeFn_sub _ _).trans ?_
    filter_upwards [GLUA.coeFn_pointwiseOperator _ hB ξ.1, GLUA.coeFn_pointwiseOperator _ hB' ξ.1]
      with z h1 h2
    refine (congrArg₂ (· - ·) h1 h2).trans ?_
    simp [symbol, smul_sub]
  generalize operator X w F B - operator X w F B' = T at hT ⊢
  refine isCompactOperator_of_norm_sub_le fun ε hε => ?_
  obtain ⟨K, hKs, hK, hKε⟩ := h ε hε
  obtain ⟨Z, hZ⟩ := exists_extend (E := Fin d → ℂ) (μ := area X w) (p := 4) hK.measurableSet
  let R := LpToLpRestrictCLM ℂ (Fin d → ℂ) ℝ (area X w) 4 K
  have hR : ∀ f, R f =ᵐ[(area X w).restrict K] f := LpToLpRestrictCLM_coeFn ℝ K
  refine ⟨Z.comp (R.comp T), ?_, ?_⟩
  · refine (isCompactOperator_restrict hX hw hK hKs hD (M := M) (fun z hz => ?_) _
      fun ξ => ?_).clm_comp Z
    · exact (hDn z (hKs hz)).trans_le (hM z (hKs hz))
    · exact (hR _).trans (ae_restrict_of_ae (hT ξ))
  · refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun ξ => ?_
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (T ξ) (Z (R (T ξ))), hT ξ, hZ (R (T ξ)),
      (ae_restrict_iff' hK.measurableSet).1 (hR (T ξ)), ae_mem_area X w] with z h1 h2 h3 h4 hz
    refine (congrArg norm h1).trans_le ?_
    rw [Pi.sub_apply, h3]
    by_cases hzK : z ∈ K
    · rw [indicator_of_mem hzK, h4 hzK, sub_self, norm_zero]
      positivity
    · rw [indicator_of_notMem hzK, sub_zero, h2]
      refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((hDn z hz).trans_le (hKε z hz hzK)) (norm_nonneg _))).trans ?_
      exact mul_le_mul_of_nonneg_left (norm_fst_le (ξ.1 z)) hε.le

end ScaledHalfPlane

end
