/-
Completeness of the weighted spaces of sections over the cylinder on the 3-sphere.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.Riemannian

/-!
# Completeness of the weighted spaces

Square integrable sections that form a Cauchy sequence in the space `exp(-ε t) L²` have a limit
there.

## Main results

* `SingularInstanton.SobolevData.IsQuadratic.exists_tendsto`: completeness.
* `SingularInstanton.SobolevData.IsQuadratic.eq_zero_of_normSq_eq_zero`: the norm is definite.
-/

open scoped Quaternion ContDiff ENNReal NNReal Topology
open MeasureTheory Filter

noncomputable section

namespace SingularInstanton

namespace SobolevData

variable {S : SobolevData} {N : PairPath → ℝ → ℍ[ℝ] → ℝ} {ε : ℝ}

/-- The part of a Riemannian metric is open in the cylinder. -/
theorem IsRiemannian.isOpenPart {G : Gram4} (hS : S.IsRiemannian G) : S.IsOpenPart where
  norm_eq_one t x hx := (hS.2.1 t x hx).1
  exists_isOpen := ⟨_, hS.1, fun t x hx => by
    rw [Set.mem_ofPred_eq, hx, inv_one, one_smul]⟩

/-- Countably many compact sets cover the open part. -/
theorem IsOpenPart.exists_isCompact_cover (hS : S.IsOpenPart) :
    ∃ K : ℕ × ℕ → Set (ℝ × ℍ[ℝ]), (∀ i, IsCompact (K i)) ∧ (∀ i, ∀ q ∈ K i, q.2 ∈ S.slice q.1) ∧
      ∀ t, ∀ x ∈ S.slice t, ∃ i, (t, x) ∈ K i := by
  obtain ⟨U, hU, hUS⟩ := hS.exists_isOpen
  obtain ⟨F, hF, hFU, hF', -⟩ := hU.exists_iUnion_isClosed
  have h1 : IsClosed {q : ℝ × ℍ[ℝ] | ‖q.2‖ = 1} := isClosed_eq continuous_snd.norm continuous_const
  refine ⟨fun i => compactCovering (ℝ × ℍ[ℝ]) i.1 ∩ (F i.2 ∩ {q | ‖q.2‖ = 1}),
    fun i => (isCompact_compactCovering _ _).inter_right ((hF _).inter h1),
    fun i q hq => (hUS _ _ hq.2.2).2 (hFU _ hq.2.1), fun t x hx => ?_⟩
  have hn := hS.norm_eq_one t x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ((iUnion_compactCovering (ℝ × ℍ[ℝ])).ge (Set.mem_univ (t, x)))
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hF'.ge ((hUS t x hn).1 hx))
  exact ⟨(i, j), hi, hj, hn⟩

namespace IsQuadratic

variable (h : S.IsQuadratic N)
include h

/-- A sequence that is Cauchy fast enough in the weighted norm converges almost everywhere. -/
theorem ae_exists_tendsto (hS : S.IsOpenPart) {a : ℕ → SectionClass}
    (ha : ∀ n, S.IsSupported (a n))
    (hc : ∀ k n m : ℕ, k ≤ n → k ≤ m → S.normSq N ε (a n - a m) ≤ (2⁻¹ ^ k) ^ 2) :
    ∀ᵐ p ∂cylinderMeasure, ∃ v, Tendsto (fun n => a n p) atTop (𝓝 v) := by
  obtain ⟨K, hK, hKS, hKU⟩ := hS.exists_isCompact_cover
  have h1 : ∀ i, ∀ᵐ p ∂cylinderMeasure, (p.1, toQuaternion p.2) ∈ K i →
      ∃ v, Tendsto (fun n => a n p) atTop (𝓝 v) := by
    intro i
    obtain ⟨C, hC⟩ := exists_bound_norm h ε (hK i) (hKS i)
    refine (ae_restrict_iff' (isCompact_preimage (hK i)).measurableSet).1 ?_
    refine Lp.ae_tendsto_of_cauchy_eLpNorm (p := 2) (fun n => (a n).aestronglyMeasurable.restrict)
      one_le_two (B := fun k => (C + 1) ^ (1 / 2 : ℝ) * 2⁻¹ ^ k) ?_ fun k n m hn hm => ?_
    · rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      finiteness
    · rw [eLpNorm_congr_ae (ae_restrict_of_ae (AEEqFun.coeFn_sub (a n) (a m)).symm),
        eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
        show (2⁻¹ : ℝ≥0∞) ^ k = ((2⁻¹ ^ k) ^ 2) ^ (1 / 2 : ℝ) by
          rw [← ENNReal.rpow_natCast_mul]; norm_num,
        ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      refine ENNReal.rpow_lt_rpow ?_ (by norm_num)
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
      refine ((hC _).trans (mul_le_mul_right (hc k n m hn hm) _)).trans_lt
        (ENNReal.mul_lt_mul_left (by simp) (by simp) ?_)
      exact ENNReal.lt_add_right ENNReal.coe_ne_top one_ne_zero
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 ha] with p hp h0
  by_cases hpS : toQuaternion p.2 ∈ S.slice p.1
  · obtain ⟨i, hi⟩ := hKU _ _ hpS
    exact hp i hi
  · exact ⟨0, tendsto_const_nhds.congr fun n => (h0 n hpS).symm⟩

/-- The integrand of the square of the weighted norm is measurable. -/
theorem aemeasurable_exp_mul {u : SectionClass} (hu : S.IsSupported u) (ε : ℝ) :
    AEMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
      ENNReal.ofReal (Real.exp (2 * ε * p.1) * S.energy N (ofClass u) p)) cylinderMeasure :=
  ((by fun_prop : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
    Real.exp (2 * ε * p.1)).aemeasurable.mul (h.aemeasurable u hu)).ennreal_ofReal

/-- A square integrable section with norm zero vanishes. -/
theorem eq_zero_of_normSq_eq_zero {w : SectionClass} (hw : S.IsSupported w)
    (h0 : S.normSq N ε w = 0) : w = 0 := by
  rw [normSq_eq, lintegral_eq_zero_iff' (h.aemeasurable_exp_mul hw ε)] at h0
  refine AEEqFun.ext ?_
  filter_upwards [h0, hw, AEEqFun.coeFn_zero (α := ℝ × EuclideanSpace ℝ (Fin 4))
    (β := ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) (μ := cylinderMeasure)] with p h1 h2 h3
  rw [h3, Pi.zero_apply]
  by_contra hne
  have hp : toQuaternion p.2 ∈ S.slice p.1 := by_contra fun hp => hne (h2 hp)
  obtain ⟨c, hc, _, hC⟩ := h.bounds {(p.1, toQuaternion p.2)} isCompact_singleton
    (by rintro _ rfl; exact hp)
  have h4 := (hC (ofClass w) p rfl).1
  rw [valueAt_ofClass] at h4
  exact (mul_pos (Real.exp_pos _) ((mul_pos hc (pow_pos (norm_pos_iff.2 hne) 2)).trans_le
    h4)).not_ge (ENNReal.ofReal_eq_zero.1 h1)

/-- The weighted norm of a limit almost everywhere. -/
theorem normSq_le_liminf {b : ℕ → SectionClass} {w : SectionClass} (hb : ∀ k, S.IsSupported (b k))
    (hw : ∀ᵐ p ∂cylinderMeasure, Tendsto (fun k => b k p) atTop (𝓝 (w p))) :
    S.normSq N ε w ≤ liminf (fun k => 2 * S.normSq N ε (b k)) atTop := by
  simp_rw [normSq_eq, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine (lintegral_mono_ae ?_).trans (lintegral_liminf_le' fun k =>
    (h.aemeasurable_exp_mul (hb k) ε).const_mul 2)
  filter_upwards [hw, ae_all_iff.2 hb] with p h1 h2
  by_cases hp : toQuaternion p.2 ∈ S.slice p.1
  · obtain ⟨_, _, C, hC⟩ := h.bounds {(p.1, toQuaternion p.2)} isCompact_singleton
      (by rintro _ rfl; exact hp)
    have e0 := Real.exp_pos (2 * ε * p.1)
    have h3 : Tendsto (fun k => Real.exp (2 * ε * p.1) * S.energy N (ofClass w - ofClass (b k)) p)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun k => mul_nonneg e0.le (h.nonneg _ p hp))
        (fun k => mul_le_mul_of_nonneg_left (hC _ p rfl).2 e0.le) ?_
      have e := ((((tendsto_const_nhds (x := w p)).sub h1).norm.pow 2).const_mul C).const_mul
        (Real.exp (2 * ε * p.1))
      rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero] at e
      refine e.congr fun k => ?_
      rw [show valueAt (ofClass w - ofClass (b k)) p = valueAt (ofClass w) p -
        valueAt (ofClass (b k)) p from rfl, valueAt_ofClass, valueAt_ofClass]
    have h4 := ENNReal.Tendsto.const_mul (a := 2) (ENNReal.tendsto_ofReal h3)
      (Or.inr ENNReal.ofNat_ne_top)
    rw [ENNReal.ofReal_zero, mul_zero] at h4
    refine le_of_le_of_eq (le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun k => ?_))
      (ENNReal.liminf_add_of_right_tendsto_zero h4 _)
    have h5 := h.add_le (ofClass (b k)) (ofClass w - ofClass (b k)) p hp
    rw [add_sub_cancel] at h5
    have h6 := h.nonneg (ofClass (b k)) p hp
    rw [← ENNReal.ofReal_ofNat 2, Pi.add_apply, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (mul_nonneg zero_le_two
        (mul_nonneg e0.le (h.nonneg _ p hp)))]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [mul_le_mul_of_nonneg_left h5 e0.le]
  · have e : w p = 0 := tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun k => (h2 k hp).symm)
    rw [h.congr (w := 0) (by rw [valueAt_ofClass, e]; rfl), h.zero, mul_zero, ENNReal.ofReal_zero]
    exact bot_le

/-- The weighted space of square integrable sections is complete. -/
theorem exists_tendsto (hS : S.IsOpenPart) {a : ℕ → SectionClass}
    (ha : ∀ n, a n ∈ S.squareIntegrable N ε)
    (hc : Tendsto (fun n : ℕ × ℕ => S.normSq N ε (a n.1 - a n.2)) atTop (𝓝 0)) :
    ∃ u ∈ S.squareIntegrable N ε, Tendsto (fun n => S.normSq N ε (a n - u)) atTop (𝓝 0) := by
  have hc' : ∀ δ > 0, ∃ M, ∀ n ≥ M, ∀ m ≥ M, S.normSq N ε (a n - a m) ≤ δ := fun δ hδ => by
    obtain ⟨M, hM⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 hc δ hδ)
    exact ⟨max M.1 M.2, fun n hn m hm => hM (n, m) ⟨(le_max_left _ _).trans hn,
      (le_max_right _ _).trans hm⟩⟩
  obtain ⟨φ, hφ, hφ'⟩ := extraction_forall_of_eventually' (P := fun k l => ∀ n ≥ l, ∀ m ≥ l,
    S.normSq N ε (a n - a m) ≤ (2⁻¹ ^ k) ^ 2) fun k => by
      obtain ⟨M, hM⟩ := hc' ((2⁻¹ ^ k) ^ 2) (ENNReal.pow_pos (ENNReal.pow_pos (by simp) k) 2)
      exact ⟨M, fun l hl n hn m hm => hM n (hl.trans hn) m (hl.trans hm)⟩
  obtain ⟨f, hf, hf'⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae
    (fun k => (a (φ k)).aestronglyMeasurable) (h.ae_exists_tendsto hS (a := fun k => a (φ k))
      (fun k => isSupported_of_mem (ha _)) fun k n m hn hm =>
        hφ' k _ (hφ.monotone hn) _ (hφ.monotone hm))
  set u : SectionClass := AEEqFun.mk f hf.aestronglyMeasurable
  have hu : ∀ᵐ p ∂cylinderMeasure, Tendsto (fun k => a (φ k) p) atTop (𝓝 (u p)) := by
    filter_upwards [hf', AEEqFun.coeFn_mk f hf.aestronglyMeasurable] with p h1 h2
    rwa [h2]
  have h1 : Tendsto (fun n => S.normSq N ε (a n - u)) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
    obtain ⟨M, hM⟩ := hc' (δ / 2) (ENNReal.half_pos hδ.ne')
    refine eventually_atTop.2 ⟨M, fun n hn => ?_⟩
    refine (h.normSq_le_liminf (b := fun k => a n - a (φ k))
      (fun k => (isSupported_of_mem (ha n)).sub (isSupported_of_mem (ha _))) ?_).trans
        ((liminf_le_liminf (v := fun _ => δ) ?_).trans (liminf_const δ).le)
    · filter_upwards [hu, AEEqFun.coeFn_sub (a n) u,
        ae_all_iff.2 fun k => AEEqFun.coeFn_sub (a n) (a (φ k))] with p h2 h3 h4
      rw [h3]
      exact (tendsto_const_nhds.sub h2).congr fun k => (h4 k).symm
    · refine eventually_atTop.2 ⟨M, fun k hk => ?_⟩
      refine (mul_le_mul_right (hM n hn _ (hk.trans (hφ.le_apply))) 2).trans_eq ?_
      exact ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top
  have h2 : ∀ᵐ p ∂cylinderMeasure, (u p).1.re = 0 ∧ (∀ i, ((u p).2 i).re = 0) ∧
      (toQuaternion p.2 ∉ S.slice p.1 → u p = 0) := by
    filter_upwards [hu, ae_all_iff.2 fun k => (ha (φ k)).1] with p h2 h3
    have e1 : Continuous fun v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) => v.1.re :=
      Quaternion.continuous_re.comp continuous_fst
    have e2 : ∀ i, Continuous fun v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) => (v.2 i).re := fun i =>
      Quaternion.continuous_re.comp ((continuous_apply i).comp continuous_snd)
    exact ⟨tendsto_nhds_unique ((e1.tendsto _).comp h2)
        (tendsto_const_nhds.congr fun k => (h3 k).1.symm),
      fun i => tendsto_nhds_unique (((e2 i).tendsto _).comp h2)
        (tendsto_const_nhds.congr fun k => ((h3 k).2.1 i).symm),
      fun hp => tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun k => ((h3 k).2.2 hp).symm)⟩
  refine ⟨u, ⟨h2, ?_⟩, h1⟩
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  have h3 := h.normSq_add_smul_le (isSupported_of_mem (ha n))
    ((isSupported_of_mem (ha n)).sub (h2.mono fun _ hp => hp.2.2)) (-1) ε
  rw [show a n + (-1 : ℝ) • (a n - u) = u by module] at h3
  exact h3.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ha n).2,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hn⟩)

end IsQuadratic

end SobolevData

end SingularInstanton
