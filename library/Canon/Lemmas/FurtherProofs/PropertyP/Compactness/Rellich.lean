/-
Compactness in L² and L⁴ along ultrafilters.
-/
import Canon.Lemmas.Analysis.BoxRellich
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Hardy
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.MorreyGauge

/-!
# Compactness along ultrafilters

A family of functions on a ball in `ℝ⁴` whose squares and derivatives have bounded integrals is
Cauchy in `L²` on a smaller ball along every ultrafilter. If the fifth powers are bounded too, it is
Cauchy in `L⁴`.

## Main results

* `FurtherProofs.PropertyP.exists_forall_le_of_seq`: totally bounded families are Cauchy.
* `FurtherProofs.PropertyP.exists_forall_eLpNorm_two_le`: in `L²`.
* `FurtherProofs.PropertyP.exists_forall_eLpNorm_four_le`: in `L⁴`.
-/

open MeasureTheory Metric Set Filter
open scoped ContDiff ENNReal Topology

noncomputable section

namespace FurtherProofs.PropertyP

open Local

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

/-- **Totally bounded families are Cauchy along ultrafilters**: if every sequence of members has two
that are close, then all members in some set of the ultrafilter are close to each other. -/
theorem exists_forall_le_of_seq {κ : Type*} {l : Ultrafilter κ} {d : κ → κ → ℝ≥0∞} {S : Set κ}
    (hS : S ∈ l) (hs : ∀ m n, d m n = d n m)
    (ht : ∀ k ∈ S, ∀ m ∈ S, ∀ n ∈ S, d k n ≤ d k m + d m n) {ε : ℝ≥0∞}
    (h : ∀ f : ℕ → κ, (∀ n, f n ∈ S) → ∃ m n, m < n ∧ d (f m) (f n) ≤ ε) :
    ∃ s ∈ l, ∀ m ∈ s, ∀ n ∈ s, d m n ≤ ε + ε := by
  by_contra! hn
  obtain ⟨f, hf, hff⟩ := exists_seq_of_forall_finset_exists (fun n => n ∈ S)
    (fun m n => ε < d m n) fun t htS => by
      by_contra! h1
      have h2 : (⋃ m ∈ t, {n | n ∈ S ∧ d m n ≤ ε}) ∈ l := mem_of_superset hS fun n hn => by
        obtain ⟨m, hm, hmn⟩ := h1 n hn
        exact mem_iUnion₂.2 ⟨m, hm, hn, hmn⟩
      obtain ⟨m, hmt, hm⟩ := (Ultrafilter.finite_biUnion_mem_iff t.finite_toSet).1 h2
      obtain ⟨k, hk, n, hn, hkn⟩ := hn _ hm
      refine hkn.not_ge ((ht k hk.1 m (htS m hmt) n hn.1).trans (add_le_add ?_ hn.2))
      rw [hs]
      exact hk.2
  obtain ⟨m, n, hmn, h1⟩ := h f hf
  exact (hff m n hmn).not_ge h1

/-- The norm in `L⁴` is bounded by those in `L²` and `L⁵`. -/
theorem eLpNorm_four_le_two_five {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {ν : Measure X} {f : X → V} (hf : AEStronglyMeasurable f ν) :
    eLpNorm f 4 ν ≤ eLpNorm f 2 ν ^ (1 / 6 : ℝ) * eLpNorm f 5 ν ^ (5 / 6 : ℝ) := by
  have hpq : (3 : ℝ).HolderConjugate (3 / 2) := Real.holderConjugate_iff.2 (by norm_num)
  have hol := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq
    (f := fun x => ‖f x‖ₑ ^ (2 / 3 : ℝ)) (g := fun x => ‖f x‖ₑ ^ (10 / 3 : ℝ))
    (hf.enorm.pow_const _) (hf.enorm.pow_const _)
  simp only [← ENNReal.rpow_mul, Pi.mul_apply] at hol
  have hl : ∀ x, ‖f x‖ₑ ^ (4 : ℝ) = ‖f x‖ₑ ^ (2 / 3 : ℝ) * ‖f x‖ₑ ^ (10 / 3 : ℝ) := fun x => by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal (show (4 : ℝ≥0∞) ≠ 0 by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (show (2 : ℝ≥0∞) ≠ 0 by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (show (5 : ℝ≥0∞) ≠ 0 by norm_num) (by norm_num),
    ENNReal.toReal_ofNat, hl, ← ENNReal.rpow_mul]
  refine (ENNReal.rpow_le_rpow hol (by norm_num)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  refine le_of_eq ?_
  norm_num

set_option maxSynthPendingDepth 3 in
/-- **Rellich along ultrafilters.**  A family of functions with bounded squares of values and
derivatives on a ball is Cauchy in `L²` on a smaller ball along every ultrafilter. -/
theorem exists_forall_eLpNorm_two_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {κ : Type*} {l : Ultrafilter κ} {a : κ → E₄ → V} {R C : ℝ} (hR : 0 < R)
    (ha : ∀ᶠ n in l, ContDiffOn ℝ 1 (a n) (ball 0 R) ∧
      IntegrableOn (fun x => ‖a n x‖ ^ 2) (ball 0 R) ∧ IntegrableOn (gradSq (a n)) (ball 0 R) ∧
        ∫ x in ball 0 R, (‖a n x‖ ^ 2 + gradSq (a n) x) ≤ C) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ s ∈ l, ∀ m ∈ s, ∀ n ∈ s, eLpNorm (a m - a n) 2 (volume.restrict (ball 0 (R / 4))) ≤ ε := by
  -- the box
  let L : (Fin 4 → ℝ) →L[ℝ] E₄ := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm
  have hL : ∀ y, L y = WithLp.toLp 2 y := fun y => rfl
  have hLn : ∀ y, ‖L y‖ ≤ 2 * ‖y‖ := fun y => by
    rw [hL, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc ∑ i, ‖y i‖ ^ 2 ≤ ∑ _i : Fin 4, ‖y‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y i) 2
      _ = (2 * ‖y‖) ^ 2 := by simp; ring
  have hLop : ‖L‖ ≤ 2 := L.opNorm_le_bound zero_le_two hLn
  set c : Fin 4 → ℝ := fun _ => R / 4 with hc
  have hbox : Icc (-c) c ⊆ L ⁻¹' ball (0 : E₄) R := fun y hy => by
    have h1 : ‖y‖ ≤ R / 4 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      abs_le.2 ⟨hy.1 i, hy.2 i⟩
    rw [mem_preimage, mem_ball_zero_iff]
    linarith [hLn y]
  set S := {n | ContDiffOn ℝ 1 (a n) (ball 0 R) ∧
      IntegrableOn (fun x => ‖a n x‖ ^ 2) (ball 0 R) ∧ IntegrableOn (gradSq (a n)) (ball 0 R) ∧
        ∫ x in ball 0 R, (‖a n x‖ ^ 2 + gradSq (a n) x) ≤ C}
  have hmeas : ∀ n ∈ S, AEStronglyMeasurable (a n) (volume.restrict (ball 0 (R / 4))) :=
    fun n hn => (hn.1.continuousOn.mono (ball_subset_ball (by linarith))).aestronglyMeasurable
      measurableSet_ball
  have hε2 : ε / 2 + ε / 2 = ε := ENNReal.add_halves ε
  rw [← hε2]
  refine exists_forall_le_of_seq (d := fun m n => eLpNorm (a m - a n) 2
    (volume.restrict (ball 0 (R / 4)))) (S := S) ha (fun m n => eLpNorm_sub_comm _ _ _ _)
    (fun k hk m hm n hn => ?_) fun f hf => ?_
  · have h1 := eLpNorm_add_le ((hmeas k hk).sub (hmeas m hm)) ((hmeas m hm).sub (hmeas n hn))
      (p := 2) one_le_two
    rwa [sub_add_sub_cancel] at h1
  -- the estimates on the box
  have hmp : MeasurePreserving L := PiLp.volume_preserving_toLp (Fin 4)
  have hemb : MeasurableEmbedding L := (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableEmbedding
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ^ (1 / 2 : ℝ) ≤ ε / 2 := by
    obtain ⟨r, hr, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (ENNReal.half_pos hε.ne')
    have hr0 : 0 < r := ENNReal.coe_pos.1 hr
    refine ⟨(r : ℝ) ^ 2, by positivity, le_trans (le_of_eq ?_) hr2.le⟩
    rw [ENNReal.ofReal_pow r.coe_nonneg, ENNReal.ofReal_coe_nnreal, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul]
    norm_num
  obtain ⟨δ, hδ, hδε⟩ := hδ
  have hbd : ∀ n ∈ S, ∫ x in Icc (-c) c, ‖a n (L x)‖ ^ 2 ≤ 4 * C ∧
      ∫ x in Icc (-c) c, ‖fderiv ℝ (fun y => a n (L y)) x‖ ^ 2 ≤ 4 * C := by
    intro n hn
    obtain ⟨h1, h2, h3, h4⟩ := hn
    have h5 : ∀ g : E₄ → ℝ, (∀ x, 0 ≤ g x) → IntegrableOn g (ball 0 R) →
        IntegrableOn (fun y => g (L y)) (Icc (-c) c) ∧
          ∫ y in Icc (-c) c, g (L y) ≤ ∫ x in ball 0 R, g x := fun g hg hgi => by
      have h6 : IntegrableOn (fun y => g (L y)) (L ⁻¹' ball 0 R) :=
        (hmp.integrableOn_comp_preimage hemb).2 hgi
      refine ⟨h6.mono_set hbox, ?_⟩
      rw [← hmp.setIntegral_preimage_emb hemb g]
      exact setIntegral_mono_set h6 (ae_of_all _ fun y => hg _) hbox.eventuallyLE
    have h6 := integral_add h2 h3
    have h7 : 0 ≤ ∫ x in ball 0 R, ‖a n x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
    have h8 : 0 ≤ ∫ x in ball 0 R, gradSq (a n) x := integral_nonneg fun x => gradSq_nonneg _ x
    have h9 := h5 _ (fun x => sq_nonneg _) h2
    have h10 := h5 _ (gradSq_nonneg _) h3
    refine ⟨by linarith [h9.2], ?_⟩
    calc ∫ x in Icc (-c) c, ‖fderiv ℝ (fun y => a n (L y)) x‖ ^ 2
        ≤ ∫ x in Icc (-c) c, 4 * gradSq (a n) (L x) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (h10.1.const_mul 4) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
          have hd : DifferentiableAt ℝ (a n) (L y) :=
            (h1.contDiffAt (isOpen_ball.mem_nhds (hbox hy))).differentiableAt one_ne_zero
          have h11 := (hd.hasFDerivAt.comp y L.hasFDerivAt).fderiv
          have h12 : ‖fderiv ℝ (fun y => a n (L y)) y‖ ≤ ‖fderiv ℝ (a n) (L y)‖ * 2 := by
            refine (le_of_eq (congrArg norm h11)).trans ?_
            exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left hLop (norm_nonneg _))
          calc _ ≤ (‖fderiv ℝ (a n) (L y)‖ * 2) ^ 2 := by gcongr
            _ = 4 * ‖fderiv ℝ (a n) (L y)‖ ^ 2 := by ring
            _ ≤ _ := by
              gcongr
              exact norm_sq_le_sum_single _
      _ = 4 * ∫ x in Icc (-c) c, gradSq (a n) (L x) := integral_const_mul _ _
      _ ≤ 4 * C := by linarith [h10.2]
  obtain ⟨φ, hφ, hcauchy⟩ := BoxRellich.exists_subseq_l2_cauchy (ι := Unit) (a := fun _ => -c)
    (b := fun _ => c) (f := fun _ n y => a (f n) (L y)) (C := fun _ => 4 * C)
    (fun _ k => by simp only [hc, Pi.neg_apply]; linarith)
    (fun _ => Eventually.of_forall fun n => ⟨L ⁻¹' ball 0 R, isOpen_ball.preimage L.continuous,
      hbox, (hf n).1.comp L.contDiff.contDiffOn fun y hy => hy⟩)
    fun _ => Eventually.of_forall fun n => hbd _ (hf n)
  obtain ⟨N, hN⟩ := hcauchy () δ hδ
  refine ⟨φ N, φ (N + 1), hφ (Nat.lt_succ_self N), ?_⟩
  refine le_trans ?_ hδε
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  set g : E₄ → V := a (f (φ N)) - a (f (φ (N + 1))) with hg
  have hgc : ContinuousOn (fun y => g (L y)) (Icc (-c) c) :=
    (((hf (φ N)).1.continuousOn.sub (hf (φ (N + 1))).1.continuousOn)).comp L.continuous.continuousOn
      hbox
  have hball : L ⁻¹' ball 0 (R / 4) ⊆ Icc (-c) c := fun y hy => by
    have h1 : ∀ i, |y i| ≤ R / 4 := fun i => (PiLp.norm_apply_le (L y) i).trans
      (mem_ball_zero_iff.1 hy).le
    exact ⟨fun i => (abs_le.1 (h1 i)).1, fun i => (abs_le.1 (h1 i)).2⟩
  calc ∫⁻ x in ball 0 (R / 4), ‖g x‖ₑ ^ (2 : ℝ)
      = ∫⁻ y in L ⁻¹' ball 0 (R / 4), ‖g (L y)‖ₑ ^ (2 : ℝ) :=
        (hmp.setLIntegral_comp_preimage_emb hemb (fun x => ‖g x‖ₑ ^ (2 : ℝ)) _).symm
    _ ≤ ∫⁻ y in Icc (-c) c, ‖g (L y)‖ₑ ^ (2 : ℝ) := lintegral_mono_set hball
    _ = ENNReal.ofReal (∫ y in Icc (-c) c, ‖g (L y)‖ ^ 2) := by
        have h1 : IntegrableOn (fun y => ‖g (L y)‖ ^ 2) (Icc (-c) c) :=
          (hgc.norm.pow 2).integrableOn_compact isCompact_Icc
        rw [ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun y => sq_nonneg _)]
        refine lintegral_congr fun y => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hN N le_rfl (N + 1) (Nat.le_succ N))

/-- **The same in `L⁴`**, if the fifth powers are bounded too. -/
theorem exists_forall_eLpNorm_four_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {κ : Type*} {l : Ultrafilter κ} {a : κ → E₄ → V} {R C : ℝ} (hR : 0 < R)
    (ha : ∀ᶠ n in l, ContDiffOn ℝ 1 (a n) (ball 0 R) ∧
      IntegrableOn (fun x => ‖a n x‖ ^ 2) (ball 0 R) ∧ IntegrableOn (gradSq (a n)) (ball 0 R) ∧
        ∫ x in ball 0 R, (‖a n x‖ ^ 2 + gradSq (a n) x) ≤ C) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h5 : ∀ᶠ n in l, ∫⁻ x in ball 0 (R / 4), ‖a n x‖ₑ ^ 5 ≤ K) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ s ∈ l, ∀ m ∈ s, ∀ n ∈ s, eLpNorm (a m - a n) 2 (volume.restrict (ball 0 (R / 4))) ≤ ε ∧
      eLpNorm (a m - a n) 4 (volume.restrict (ball 0 (R / 4))) ≤ ε := by
  set ν := volume.restrict (ball (0 : E₄) (R / 4))
  set B := (K ^ (1 / 5 : ℝ) + K ^ (1 / 5 : ℝ)) ^ (5 / 6 : ℝ) with hB
  have hK5 : K ^ (1 / 5 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK
  have hBt : B ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.add_ne_top.2 ⟨hK5, hK5⟩)
  have hδ : 0 < min ε ((ε / B) ^ (6 : ℝ)) :=
    lt_min hε (ENNReal.rpow_pos_of_nonneg (ENNReal.div_pos hε.ne' hBt) (by norm_num))
  obtain ⟨s, hs, hs2⟩ := exists_forall_eLpNorm_two_le hR ha hδ
  refine ⟨_, inter_mem hs (inter_mem ha h5), fun m hm n hn => ?_⟩
  have h2 := hs2 m hm.1 n hn.1
  refine ⟨h2.trans (min_le_left _ _), ?_⟩
  have hmeas : ∀ k, ContDiffOn ℝ 1 (a k) (ball 0 R) → AEStronglyMeasurable (a k) ν :=
    fun k hk => (hk.continuousOn.mono (ball_subset_ball (by linarith))).aestronglyMeasurable
      measurableSet_ball
  have hfive : ∀ k, ∫⁻ x in ball 0 (R / 4), ‖a k x‖ₑ ^ 5 ≤ K →
      eLpNorm (a k) 5 ν ≤ K ^ (1 / 5 : ℝ) := fun k hk => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    refine ENNReal.rpow_le_rpow (le_trans (le_of_eq ?_) hk) (by norm_num)
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.rpow_natCast]
    norm_num
  have hm' := hmeas m hm.2.1.1
  have hn' := hmeas n hn.2.1.1
  calc eLpNorm (a m - a n) 4 ν
      ≤ eLpNorm (a m - a n) 2 ν ^ (1 / 6 : ℝ) * eLpNorm (a m - a n) 5 ν ^ (5 / 6 : ℝ) :=
        eLpNorm_four_le_two_five (hm'.sub hn')
    _ ≤ ((ε / B) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) * B := by
        refine mul_le_mul' (ENNReal.rpow_le_rpow (h2.trans (min_le_right _ _)) (by norm_num))
          (ENNReal.rpow_le_rpow ((eLpNorm_sub_le hm' hn' (by norm_num)).trans
            (add_le_add (hfive m hm.2.2) (hfive n hn.2.2))) (by norm_num))
    _ = B * (ε / B) := by
        rw [← ENNReal.rpow_mul, mul_comm B]
        norm_num
    _ ≤ ε := ENNReal.mul_div_le

end FurtherProofs.PropertyP
