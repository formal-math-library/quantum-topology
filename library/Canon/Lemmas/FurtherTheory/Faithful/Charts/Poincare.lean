/-
The Poincaré inequality in square mean for equivariant maps of the upper half-plane.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Harmonic

/-!
# The Poincaré inequality for equivariant maps

On a convex compact set the mean square difference of the values of a function is bounded by the
mean square of its derivative.  For a cocompact group of Moebius transformations and a unitary
unitary representation, this bounds the mean square of an equivariant map by that of its derivative,
up to an invariant vector.

## Main results

* `FurtherTheory.Faithful.exists_lintegral_enorm_sub_sq_le`: the inequality on a convex compact set.
* `FurtherTheory.Faithful.exists_lintegral_enorm_sub_sq_le_fderiv`: the inequality for equivariant
  maps.
-/

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge
open scoped ComplexConjugate ContDiff ENNReal NNReal MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {V : Type*} [NormedAddCommGroup V]

section Convex

variable {U K : Set ℂ} {g : ℂ → V}

/-- The square of a mean over the unit interval is at most the mean of the square. -/
theorem sq_lintegral_Ioc_le {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t in Ioc (0 : ℝ) 1, f t) ^ 2 ≤ ∫⁻ t in Ioc (0 : ℝ) 1, f t ^ 2 := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc (0 : ℝ) 1))
    (p := 2) (q := 2) Real.HolderConjugate.two_two hf.aemeasurable
    (g := fun _ => 1) aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_zero, ENNReal.ofReal_one] at h
  calc (∫⁻ t in Ioc (0 : ℝ) 1, f t) ^ 2
      ≤ ((∫⁻ t in Ioc (0 : ℝ) 1, f t ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ 2 := by gcongr
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, f t ^ 2 := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

/-- The means of a function over all segments between two points of a compact set, weighted with
the square of the length, are bounded by the integral of the function. -/
theorem lintegral_lintegral_segment_le (hK : IsCompact K) {H : ℂ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x in K, ∫⁻ y in K, ‖x - y‖ₑ ^ 2 * ∫⁻ t in Ioc (0 : ℝ) 1, H (y + t • (x - y)) ≤
      (∫⁻ v in (fun p : ℂ × ℂ => p.1 - p.2) '' K ×ˢ K, ‖v‖ₑ ^ 2) * ∫⁻ w, H w := by
  set D : Set ℂ := (fun p : ℂ × ℂ => p.1 - p.2) '' K ×ˢ K with hDdef
  have hD : IsCompact D := (hK.prod hK).image (by fun_prop)
  let B : ℂ → ℂ → ℝ≥0∞ := fun x y => K.indicator (fun _ => K.indicator
    (fun y => ‖x - y‖ₑ ^ 2 * ∫⁻ t in Ioc (0 : ℝ) 1, H (y + t • (x - y))) y) x
  have hBm : Measurable (Function.uncurry B) := by
    have : Function.uncurry B = (K ×ˢ K).indicator fun p : ℂ × ℂ =>
        ‖p.1 - p.2‖ₑ ^ 2 * ∫⁻ t in Ioc (0 : ℝ) 1, H (p.2 + t • (p.1 - p.2)) := by
      funext ⟨x, y⟩; by_cases h1 : x ∈ K <;> by_cases h2 : y ∈ K <;>
        simp [B, h1, h2, Function.uncurry]
    rw [this]
    exact (((measurable_fst.sub measurable_snd).enorm.pow_const 2).mul
      (Measurable.lintegral_prod_right'
      (f := fun q : (ℂ × ℂ) × ℝ => H (q.1.2 + q.2 • (q.1.1 - q.1.2)))
      (hH.comp (by fun_prop)))).indicator (hK.measurableSet.prod hK.measurableSet)
  calc _ = ∫⁻ x in K, ∫⁻ y in K, B x y := setLIntegral_congr_fun hK.measurableSet fun x hx =>
        setLIntegral_congr_fun hK.measurableSet fun y hy => by simp [B, hx, hy]
    _ ≤ ∫⁻ x, ∫⁻ y, B x y :=
        (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun x =>
          setLIntegral_le_lintegral _ _)
    _ = ∫⁻ v, ∫⁻ x, B x (x - v) := by
        rw [← lintegral_lintegral_swap (f := fun x v => B x (x - v))
          (hBm.comp (measurable_fst.prodMk (measurable_fst.sub measurable_snd))).aemeasurable]
        exact lintegral_congr fun x => (lintegral_sub_left_eq_self (B x) x).symm
    _ ≤ ∫⁻ v, D.indicator (fun v => ‖v‖ₑ ^ 2) v * ∫⁻ w, H w := lintegral_mono fun v => by
        by_cases hv : v ∈ D
        · rw [indicator_of_mem hv]
          calc ∫⁻ x, B x (x - v)
              ≤ ∫⁻ x, ‖v‖ₑ ^ 2 * ∫⁻ t in Ioc (0 : ℝ) 1, H (x - (1 - t) • v) :=
                lintegral_mono fun x => by
                  by_cases h1 : x ∈ K <;> by_cases h2 : x - v ∈ K <;> simp [B, h1, h2]
                  refine mul_le_mul' le_rfl (le_of_eq (lintegral_congr fun t => congrArg H ?_))
                  ring
            _ = ‖v‖ₑ ^ 2 * ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x, H (x - (1 - t) • v) := by
                rw [lintegral_const_mul' _ _ (by finiteness)]
                congr 1
                exact lintegral_lintegral_swap
                  (f := fun (x : ℂ) (t : ℝ) => H (x - (1 - t) • v))
                  (hH.comp (by fun_prop)).aemeasurable
            _ = ‖v‖ₑ ^ 2 * ∫⁻ w, H w := by simp [lintegral_sub_right_eq_self H]
        · rw [indicator_of_notMem hv, zero_mul]
          refine le_of_eq (lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x => ?_))
          by_cases h1 : x ∈ K <;> by_cases h2 : x - v ∈ K <;> simp [B, h1, h2]
          exact absurd ⟨(x, x - v), ⟨h1, h2⟩, by simp⟩ hv
    _ = _ := by
        rw [lintegral_mul_const _ ((measurable_enorm.pow_const 2).indicator hD.measurableSet),
          lintegral_indicator hD.measurableSet]

variable [NormedSpace ℂ V] [CompleteSpace V]

/-- **The Poincaré inequality in square mean on a convex compact set.** -/
theorem exists_lintegral_enorm_sub_sq_le (hK : IsCompact K) (hKc : Convex ℝ K) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (U : Set ℂ) (g : ℂ → V), IsOpen U → K ⊆ U → ContDiffOn ℝ 1 g U →
      ∫⁻ x in K, ∫⁻ y in K, ‖g x - g y‖ₑ ^ 2 ≤ C * ∫⁻ w in K, ‖fderiv ℝ g w‖ₑ ^ 2 := by
  have hD : IsCompact ((fun p : ℂ × ℂ => p.1 - p.2) '' K ×ˢ K) :=
    (hK.prod hK).image (by fun_prop)
  refine ⟨∫⁻ v in (fun p : ℂ × ℂ => p.1 - p.2) '' K ×ˢ K, ‖v‖ₑ ^ 2,
    (IntegrableOn.setLIntegral_lt_top
      ((continuous_norm.pow 2).continuousOn.integrableOn_compact hD) |>.trans_le'
      (lintegral_mono fun v => by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]; exact le_rfl)).ne,
    fun U g hU hKU hg => ?_⟩
  have hHm : Measurable (K.indicator fun w => ‖fderiv ℝ g w‖ₑ) :=
    (measurable_fderiv ℝ g).enorm.indicator hK.measurableSet
  have e : ∀ w, K.indicator (fun w => ‖fderiv ℝ g w‖ₑ) w ^ 2 =
      K.indicator (fun w => ‖fderiv ℝ g w‖ₑ ^ 2) w := fun w => by
    by_cases hw : w ∈ K <;> simp [hw]
  refine le_trans ?_ ((lintegral_lintegral_segment_le hK (hHm.pow_const 2)).trans_eq ?_)
  · refine setLIntegral_mono_ae' hK.measurableSet (Eventually.of_forall fun x hx =>
      setLIntegral_mono_ae' hK.measurableSet (Eventually.of_forall fun y hy => ?_))
    refine (pow_le_pow_left' (enorm_sub_le_lintegral_segment hU hKc hKU hg hx hy) 2).trans ?_
    rw [mul_pow]
    gcongr
    exact sq_lintegral_Ioc_le (hHm.comp (by fun_prop))
  · simp only [e]
    rw [lintegral_indicator hK.measurableSet]

end Convex

section Equivariant

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {R : Γ →* (V ≃ₗᵢ[ℂ] V)}

/-- Finitely many group elements move every vector by a definite multiple of its distance from the
invariant vectors. -/
theorem exists_enorm_sub_sq_le_sum (R : Γ →* (V ≃ₗᵢ[ℂ] V)) :
    ∃ (S : Finset Γ) (C : ℝ≥0∞), C ≠ ⊤ ∧ ∀ v, ∃ v₀, (∀ γ, R γ v₀ = v₀) ∧
      ‖v - v₀‖ₑ ^ 2 ≤ C * ∑ γ ∈ S, ‖R γ v - v‖ₑ ^ 2 := by
  let V₀ : Submodule ℂ V := ⨅ γ, LinearMap.ker ((R γ).toLinearEquiv.toLinearMap - LinearMap.id)
  have hV₀ : ∀ v, v ∈ V₀ ↔ ∀ γ, R γ v = v := fun v => by
    simp [V₀, Submodule.mem_iInf, sub_eq_zero]
  have hs : IsCompact (Metric.sphere (0 : V) 1 ∩ V₀ᗮ) := by
    have := FiniteDimensional.proper ℂ V
    exact (isCompact_sphere 0 1).inter_right V₀ᗮ.closed_of_finiteDimensional
  obtain ⟨S, hS⟩ := hs.elim_finite_subcover (fun γ : Γ => {v : V | R γ v ≠ v})
    (fun γ => isOpen_ne_fun (R γ).continuous continuous_id) fun v hv => by
      by_contra hn
      simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hn
      have h0 : v = 0 := inner_self_eq_zero.1 (hv.2 v ((hV₀ v).2 hn))
      simp [h0] at hv
  have hc : Continuous fun v => ∑ γ ∈ S, ‖R γ v - v‖ ^ 2 := continuous_finsetSum _ fun γ _ =>
    (((R γ).continuous.sub continuous_id).norm.pow 2)
  obtain ⟨c, hc0, hcS⟩ : ∃ c > 0, ∀ v ∈ Metric.sphere (0 : V) 1 ∩ V₀ᗮ,
      c ≤ ∑ γ ∈ S, ‖R γ v - v‖ ^ 2 := by
    rcases (Metric.sphere (0 : V) 1 ∩ V₀ᗮ).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨v, hv, hmin⟩ := hs.exists_isMinOn hne hc.continuousOn
    refine ⟨_, ?_, fun w hw => hmin hw⟩
    obtain ⟨γ, hγ, hne'⟩ := mem_iUnion₂.1 (hS hv)
    exact Finset.sum_pos' (fun δ _ => sq_nonneg _)
      ⟨γ, hγ, by have := norm_pos_iff.2 (sub_ne_zero.2 hne'); positivity⟩
  refine ⟨S, ENNReal.ofReal c⁻¹, ENNReal.ofReal_ne_top, fun v => ?_⟩
  have hv₀ := (hV₀ _).1 (V₀.starProjection_apply_mem v)
  refine ⟨V₀.starProjection v, hv₀, ?_⟩
  set w := v - V₀.starProjection v with hw
  have hw0 : w ∈ V₀ᗮ := V₀.sub_starProjection_mem_orthogonal v
  have hvw : ∀ γ, R γ v - v = R γ w - w := fun γ => by
    rw [hw, map_sub, hv₀]
    abel
  simp only [hvw]
  have key : ‖w‖ ^ 2 ≤ c⁻¹ * ∑ γ ∈ S, ‖R γ w - w‖ ^ 2 := by
    by_cases hv : w = 0
    · rw [hv]; simp
    have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have h1 := hcS (((‖w‖⁻¹ : ℝ) : ℂ) • w) ⟨by simp [norm_smul, hn], V₀ᗮ.smul_mem _ hw0⟩
    have h2 : ∀ γ, ‖R γ (((‖w‖⁻¹ : ℝ) : ℂ) • w) - ((‖w‖⁻¹ : ℝ) : ℂ) • w‖ ^ 2 =
        (‖w‖ ^ 2)⁻¹ * ‖R γ w - w‖ ^ 2 := fun γ => by
      rw [map_smul, ← smul_sub, norm_smul, mul_pow, Complex.norm_real, norm_inv, norm_norm, inv_pow]
    simp only [h2, ← Finset.mul_sum] at h1
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
    rw [inv_mul_eq_div, le_div_iff₀ hc0]
    linarith
  have e : ∀ w : V, ‖w‖ₑ ^ 2 = ENNReal.ofReal (‖w‖ ^ 2) := fun w => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [e]
  rw [← ENNReal.ofReal_sum_of_nonneg fun γ _ => sq_nonneg _, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal key

omit [FiniteDimensional ℂ V] [InnerProductSpace ℂ V] in
/-- The square of a difference is bounded through a third vector. -/
theorem enorm_sub_sq_le (a b c : V) :
    ‖a - b‖ₑ ^ 2 ≤ 2 * (‖a - c‖ₑ ^ 2 + ‖b - c‖ₑ ^ 2) := by
  have h : ‖a - b‖ ^ 2 ≤ 2 * (‖a - c‖ ^ 2 + ‖b - c‖ ^ 2) := by
    have h1 : ‖a - b‖ ≤ ‖a - c‖ + ‖b - c‖ := by
      rw [norm_sub_rev b c]
      exact norm_sub_le_norm_sub_add_norm_sub a c b
    nlinarith [norm_nonneg (a - b), norm_nonneg (a - c), norm_nonneg (b - c),
      sq_nonneg (‖a - c‖ - ‖b - c‖), pow_le_pow_left₀ (norm_nonneg (a - b)) h1 2]
  have e : ∀ w : V, ‖w‖ₑ ^ 2 = ENNReal.ofReal (‖w‖ ^ 2) := fun w => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [e, e, e, ← ENNReal.ofReal_add (by positivity) (by positivity),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal h

omit [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup V] in
/-- The integral over a compact set of a translated density is bounded by the integral over a set
that contains the translate. -/
theorem exists_setLIntegral_comp_moebius_le (a : SL(2, ℝ)) {L K : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ upperHalfPlaneSet) (hK : MeasurableSet K) (hKU : K ⊆ upperHalfPlaneSet)
    (hLK : ∀ z ∈ L, moebius a z ∈ K) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ F : ℂ → ℝ≥0∞, ∫⁻ z in L, F (moebius a z) ≤ C * ∫⁻ z in K, F z := by
  have hd : ContinuousOn (fun z => ‖deriv (moebius a) z‖ ^ 2) L :=
    ((((differentiableOn_halfPlane_moebius a).analyticOnNhd
      isOpen_upperHalfPlaneSet).deriv.continuousOn.norm.pow 2)).mono hLU
  have hpos : ∀ z ∈ upperHalfPlaneSet, 0 < ‖deriv (moebius a) z‖ ^ 2 := fun z hz => by
    rw [(hasDerivAt_moebius a hz).deriv]
    have := norm_pos_iff.2 (inv_ne_zero (pow_ne_zero 2 (denom_moebius_ne_zero a hz)))
    positivity
  obtain ⟨c, hc0, hc⟩ : ∃ c > 0, ∀ z ∈ L, c ≤ ‖deriv (moebius a) z‖ ^ 2 := by
    rcases L.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    obtain ⟨z, hz, hmin⟩ := hL.exists_isMinOn hne hd
    exact ⟨_, hpos z (hLU hz), fun w hw => hmin hw⟩
  refine ⟨ENNReal.ofReal c⁻¹, ENNReal.ofReal_ne_top, fun F => ?_⟩
  have h := setLIntegral_comp_moebius a (K.indicator F)
  rw [setLIntegral_indicator hK, inter_eq_left.2 hKU] at h
  rw [← h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono_ae' hL.measurableSet (Eventually.of_forall fun z hz => ?_)).trans
    (lintegral_mono_set hLU)
  rw [indicator_of_mem (hLK z hz), ← mul_assoc]
  refine le_mul_of_one_le_left' ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.one_le_ofReal, inv_mul_eq_div, one_le_div hc0]
  exact hc z hz

/-- **The Poincaré inequality for equivariant maps**: up to an invariant vector the mean square of
such a map is bounded by that of its derivative. -/
theorem exists_lintegral_enorm_sub_sq_le_fderiv (R : Γ →* (V ≃ₗᵢ[ℂ] V)) {L : Set ℂ}
    (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet) :
    ∃ (K : Set ℂ) (C : ℝ≥0∞), IsCompact K ∧ K ⊆ upperHalfPlaneSet ∧ C ≠ ⊤ ∧ ∀ φ : ℂ → V,
      IsAffineEquivariant ι R 0 φ → ContDiffOn ℝ 1 φ upperHalfPlaneSet →
        ∃ v, (∀ γ, R γ v = v) ∧
          ∫⁻ z in L, ‖φ z - v‖ₑ ^ 2 ≤ C * ∫⁻ z in K, ‖fderiv ℝ φ z‖ₑ ^ 2 := by
  obtain ⟨S, C₀, hC₀, hS⟩ := exists_enorm_sub_sq_le_sum R
  have hB : Metric.closedBall I (1 / 2) ⊆ upperHalfPlaneSet := fun z hz => by
    have h1 := (abs_im_le_norm (z - I)).trans (mem_closedBall_iff_norm.1 hz)
    rw [sub_im, I_im, abs_le] at h1
    exact show 0 < z.im by linarith [h1.1]
  set L' := L ∪ Metric.closedBall I (1 / 2) with hL'
  have hL'c : IsCompact L' := hL.union (isCompact_closedBall _ _)
  have hL'U : L' ⊆ upperHalfPlaneSet := union_subset hLU hB
  have hvol : volume L' ≠ 0 ∧ volume L' ≠ ⊤ :=
    ⟨((Metric.measure_closedBall_pos volume I (by norm_num)).trans_le
      (measure_mono subset_union_right)).ne', hL'c.measure_ne_top⟩
  obtain ⟨K, hK, hKc, hKU, hsub⟩ := exists_convex_compact
    (hL'c.union (S.isCompact_biUnion fun γ _ => hL'c.image_of_continuousOn
      ((contDiffOn_moebius (ι γ)).continuousOn.mono hL'U)))
    (union_subset hL'U (iUnion₂_subset fun γ _ => image_subset_iff.2 fun z hz =>
      moebius_mem _ (hL'U hz)))
  have hLK : L' ⊆ K := subset_union_left.trans hsub
  have hγK : ∀ γ ∈ S, ∀ z ∈ L', moebius (ι γ) z ∈ K := fun γ hγ z hz =>
    hsub (Or.inr (mem_iUnion₂.2 ⟨γ, hγ, z, hz, rfl⟩))
  have hex : ∀ γ : Γ, ∃ J : ℝ≥0∞, J ≠ ⊤ ∧ (γ ∈ S → ∀ F : ℂ → ℝ≥0∞,
      ∫⁻ z in L', F (moebius (ι γ) z) ≤ J * ∫⁻ z in K, F z) := fun γ => by
    by_cases hγ : γ ∈ S
    · obtain ⟨J, hJ, hle⟩ := exists_setLIntegral_comp_moebius_le (ι γ) hL'c hL'U hK.measurableSet
        hKU (hγK γ hγ)
      exact ⟨J, hJ, fun _ => hle⟩
    · exact ⟨0, ENNReal.zero_ne_top, fun h => absurd h hγ⟩
  choose J hJ hJle using hex
  obtain ⟨C₁, hC₁, hP⟩ := exists_lintegral_enorm_sub_sq_le (V := V) hK hKc
  refine ⟨K, (volume L')⁻¹ * (2 * ((1 + C₀ * ∑ γ ∈ S, 2 * (J γ + 1)) * C₁)), hK, hKU, ?_,
    fun φ hφ hd => ?_⟩
  · refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hvol.1) (ENNReal.mul_ne_top (by norm_num)
      (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨by norm_num, ENNReal.mul_ne_top hC₀
        (ENNReal.sum_ne_top.2 fun γ _ => ?_)⟩) hC₁))
    finiteness [hJ γ]
  set μ := volume.restrict L' with hμ
  -- the mean square difference of a translated value and a value
  let q : Γ → ℂ × ℂ → ℝ≥0∞ := fun γ p => ‖φ (moebius (ι γ) p.1) - φ p.2‖ₑ ^ 2
  set D := ∫⁻ x in K, ∫⁻ y in K, ‖φ x - φ y‖ₑ ^ 2 with hD
  have hm : ∀ γ, AEMeasurable (q γ) (μ.prod μ) := fun γ => by
    rw [hμ, Measure.prod_restrict]
    refine AEMeasurable.pow_const (ContinuousOn.aemeasurable ?_
      (hL'c.measurableSet.prod hL'c.measurableSet)) 2
    refine ContinuousOn.enorm (ContinuousOn.sub (hd.continuousOn.comp
      ((contDiffOn_moebius _).continuousOn.comp continuousOn_fst fun p hp => hL'U hp.1)
      fun p hp => moebius_mem _ (hL'U hp.1)) (hd.continuousOn.comp continuousOn_snd fun p hp =>
        hL'U hp.2))
  have hone : ∀ γ ∈ S, ∫⁻ p, q γ p ∂μ.prod μ ≤ J γ * D := fun γ hγ => by
    rw [lintegral_prod _ (hm _)]
    exact (lintegral_mono fun x => lintegral_mono_set hLK).trans
      (hJle γ hγ fun x => ∫⁻ y in K, ‖φ x - φ y‖ₑ ^ 2)
  have hq1 : ∀ x ∈ L', ∀ y, q 1 (x, y) = ‖φ x - φ y‖ₑ ^ 2 := fun x hx y => by
    simp only [q, map_one, moebius_one (hL'U hx)]
  have hid : ∫⁻ p, q 1 p ∂μ.prod μ ≤ D := by
    rw [lintegral_prod _ (hm _)]
    refine le_trans (setLIntegral_mono_ae' hL'c.measurableSet (Eventually.of_forall fun x hx => ?_))
      (lintegral_mono_set hLK)
    simp only [hq1 x hx]
    exact lintegral_mono_set hLK
  -- the density that bounds the distance from an invariant vector
  let B : ℂ × ℂ → ℝ≥0∞ := fun p => 2 * (q 1 p + C₀ * ∑ γ ∈ S, 2 * (q γ p + q 1 p))
  have hm2 : ∀ γ, AEMeasurable (fun p => 2 * (q γ p + q 1 p)) (μ.prod μ) := fun γ =>
    ((hm γ).add (hm 1)).const_mul 2
  have hBm : AEMeasurable B (μ.prod μ) := ((hm 1).add ((Finset.aemeasurable_fun_sum _ fun γ _ =>
    hm2 γ).const_mul C₀)).const_mul 2
  have hBint : ∫⁻ p, B p ∂μ.prod μ ≤
      2 * ((1 + C₀ * ∑ γ ∈ S, 2 * (J γ + 1)) * C₁) * ∫⁻ z in K, ‖fderiv ℝ φ z‖ₑ ^ 2 := by
    calc ∫⁻ p, B p ∂μ.prod μ = 2 * (∫⁻ p, q 1 p ∂μ.prod μ + C₀ * ∑ γ ∈ S,
          2 * (∫⁻ p, q γ p ∂μ.prod μ + ∫⁻ p, q 1 p ∂μ.prod μ)) := by
          rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left' (hm 1),
            lintegral_const_mul' _ _ hC₀,
            lintegral_finsetSum' _ fun γ _ => hm2 γ]
          refine congrArg (fun t => 2 * (∫⁻ p, q 1 p ∂μ.prod μ + C₀ * t))
            (Finset.sum_congr rfl fun γ _ => ?_)
          rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left' (hm _)]
      _ ≤ 2 * (D + C₀ * ∑ γ ∈ S, 2 * (J γ * D + D)) := by
          gcongr with γ hγ
          exact hone γ hγ
      _ = 2 * ((1 + C₀ * ∑ γ ∈ S, 2 * (J γ + 1)) * D) := by
          congr 1
          rw [add_mul, one_mul, mul_assoc, Finset.sum_mul]
          simp only [add_mul, mul_assoc, one_mul]
      _ ≤ 2 * ((1 + C₀ * ∑ γ ∈ S, 2 * (J γ + 1)) * (C₁ * ∫⁻ z in K, ‖fderiv ℝ φ z‖ₑ ^ 2)) := by
          gcongr
          exact hP _ φ isOpen_upperHalfPlaneSet hKU hd
      _ = _ := by simp only [mul_assoc]
  obtain ⟨x, hx, hle⟩ := exists_le_setLAverage hvol.1 hvol.2 hBm.lintegral_prod_right'
  obtain ⟨v, hv, hvS⟩ := hS (φ x)
  refine ⟨v, hv, ?_⟩
  calc ∫⁻ y in L, ‖φ y - v‖ₑ ^ 2
      ≤ ∫⁻ y in L', ‖φ y - v‖ₑ ^ 2 := lintegral_mono_set subset_union_left
    _ ≤ ∫⁻ y, B (x, y) ∂μ := by
        refine setLIntegral_mono_ae' hL'c.measurableSet (Eventually.of_forall fun y hy => ?_)
        refine (enorm_sub_sq_le (φ y) v (φ x)).trans ?_
        simp only [B, hq1 x hx]
        rw [← edist_eq_enorm_sub, edist_comm, edist_eq_enorm_sub, ← edist_eq_enorm_sub v,
          edist_comm, edist_eq_enorm_sub]
        gcongr
        refine hvS.trans ?_
        gcongr with γ hγ
        have e := hφ γ x (hL'U hx)
        rw [Pi.zero_apply, zero_add] at e
        rw [← e]
        exact enorm_sub_sq_le _ _ _
    _ ≤ (volume L')⁻¹ * ∫⁻ p, B p ∂μ.prod μ := by
        rw [setLAverage_eq, ← lintegral_prod _ hBm, ENNReal.div_eq_inv_mul] at hle
        exact hle
    _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul' le_rfl hBint

/-- **The Poincaré inequality for equivariant maps**, without invariant vectors. -/
theorem exists_lintegral_enorm_sq_le (hR : ∀ v, (∀ γ, R γ v = v) → v = 0) {L : Set ℂ}
    (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet) :
    ∃ (K : Set ℂ) (C : ℝ≥0∞), IsCompact K ∧ K ⊆ upperHalfPlaneSet ∧ C ≠ ⊤ ∧ ∀ φ : ℂ → V,
      IsAffineEquivariant ι R 0 φ → ContDiffOn ℝ 1 φ upperHalfPlaneSet →
        ∫⁻ z in L, ‖φ z‖ₑ ^ 2 ≤ C * ∫⁻ z in K, ‖fderiv ℝ φ z‖ₑ ^ 2 := by
  obtain ⟨K, C, hK, hKU, hC, h⟩ := exists_lintegral_enorm_sub_sq_le_fderiv (ι := ι) R hL hLU
  refine ⟨K, C, hK, hKU, hC, fun φ hφ hd => ?_⟩
  obtain ⟨v, hv, hle⟩ := h φ hφ hd
  simpa only [hR v hv, sub_zero] using hle

end Equivariant

end FurtherTheory.Faithful
