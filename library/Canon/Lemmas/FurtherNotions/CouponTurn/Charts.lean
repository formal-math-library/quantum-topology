import Canon.Lemmas.FurtherNotions.CouponTurn.SquareMaps
import Canon.Lemmas.RibbonGraph.Tail.Step
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Paths of changes of parameters that keep a coupon climbing

A coupon of a ribbon diagram is a square on which the height grows from the bottom base to the top
base.  A change of parameters `ρ` may spoil this.  In terms of the inverse `(a, b)` of `ρ` the
condition is linear in the function `a` and does not involve `b`, so one of the two coordinates can
be changed at a time, along a straight path.

## Main definitions

* `FurtherNotions.CouponTurn.IsChart`: coordinates on the unit square in which a coupon climbs.

## Main results

* `FurtherNotions.CouponTurn.IsChart.exists_middle`: a second coordinate for two charts.
* `FurtherNotions.CouponTurn.IsSquareMap.exists_path`: a change of parameters after which the coupon
  still climbs is the end of a smooth path of such changes.
-/

open Set Function Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.CouponTurn

variable {a b a' b' h : ℝ × ℝ → ℝ} {ρ : ℝ × ℝ → ℝ × ℝ} {q : ℝ × ℝ}

/-- A smooth cut-off at zero that grows slowly: its derivative times the parameter is small. -/
theorem exists_slow_cutoff {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ l : ℝ → ℝ, ContDiff ℝ ∞ l ∧ (∀ᶠ s in 𝓝 0, l s = 0) ∧ (∀ s, δ ≤ s → l s = 1) ∧
      (∀ s, 0 ≤ l s) ∧ ∀ s, 0 ≤ s → |s * deriv l s| ≤ ε := by
  obtain ⟨M, hM, hMd⟩ := exists_deriv_smoothStep_le
  obtain ⟨p, ⟨hp1, hp2⟩, hp⟩ : ∃ p : ℝ, (2 / 3 < δ ^ p ∧ p * (3 * M) < ε) ∧ 0 < p := by
    have h1 : ∀ᶠ p : ℝ in 𝓝 0, 2 / 3 < δ ^ p :=
      (Real.continuous_const_rpow hδ.ne').continuousAt.eventually_const_lt (by norm_num)
    have h2 : ∀ᶠ p : ℝ in 𝓝 0, p * (3 * M) < ε :=
      (continuous_id.mul continuous_const).continuousAt.eventually_lt_const (by simpa using hε)
    exact ((h1.and h2).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin :
      ∀ᶠ p in 𝓝[>] (0 : ℝ), _).exists
  have h3 : (1 / 3 : ℝ) < 2 / 3 := by norm_num
  have h0 : ∀ᶠ s : ℝ in 𝓝 0, smoothStep (1 / 3) (2 / 3) (s ^ p) = 0 := by
    have h1 := (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).eventually_lt_const
      (u := 1 / 3) (by norm_num [Real.zero_rpow hp.ne'])
    exact h1.mono fun s hs => smoothStep_of_le h3 hs.le
  refine ⟨fun s => smoothStep (1 / 3) (2 / 3) (s ^ p), ?_, h0, fun s hs =>
    smoothStep_of_ge h3 (hp1.le.trans (Real.rpow_le_rpow hδ.le hs hp.le)),
    fun s => smoothStep_nonneg _ _ _, fun s hs => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun s => ?_
    rcases eq_or_ne s 0 with rfl | hs
    · exact contDiffAt_const.congr_of_eventuallyEq h0
    · exact (contDiff_smoothStep _ _).contDiffAt.comp s (Real.contDiffAt_rpow_const_of_ne hs)
  · rcases hs.eq_or_lt with rfl | hs
    · simpa using hε.le
    · have hd := ((contDiff_smoothStep (1 / 3) (2 / 3)).differentiable (by simp)
        (s ^ p)).hasDerivAt.comp s (Real.hasDerivAt_rpow_const (p := p) (Or.inl hs.ne'))
      have e : s * deriv (fun s => smoothStep (1 / 3) (2 / 3) (s ^ p)) s =
          p * (s ^ p * deriv (smoothStep (1 / 3) (2 / 3)) (s ^ p)) := by
        rw [show deriv (fun s => smoothStep (1 / 3) (2 / 3) (s ^ p)) s = _ from hd.deriv,
          Real.rpow_sub_one hs.ne']
        field_simp
      rw [e, abs_mul, abs_of_pos hp]
      have hsp := Real.rpow_pos_of_pos hs p
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hp.le) hp2.le
      rcases le_or_gt (s ^ p) (2 / 3) with h | h
      · have h1 := hMd (1 / 3) (2 / 3) (s ^ p) h3
        rw [abs_mul, abs_of_pos hsp]
        norm_num at h1 ⊢
        nlinarith [abs_nonneg (deriv (smoothStep (1 / 3) (2 / 3)) (s ^ p))]
      · rw [deriv_smoothStep_of_gt h3 h, mul_zero, abs_zero]
        positivity

/-- Coordinates `(a, b)` on the unit square in which a coupon with the height function `h` climbs:
the height grows in the direction in which `b` grows and `a` is constant. -/
structure IsChart (h a b : ℝ × ℝ → ℝ) : Prop where
  isSquareMap : IsSquareMap fun q => (a q, b q)
  climb : ∀ q ∈ unitSquare, 0 < jac a h q

namespace IsChart

/-- The Jacobian determinant of a chart is positive. -/
theorem jac_pos (H : IsChart h a b) (hq : q ∈ unitSquare) : 0 < jac a b q :=
  H.isSquareMap.jac_pos q hq

/-- The first coordinate of a chart is smooth. -/
theorem smooth_fst (H : IsChart h a b) : ContDiff ℝ ∞ a :=
  H.isSquareMap.smooth.fst

/-- The second coordinate of a chart is smooth. -/
theorem smooth_snd (H : IsChart h a b) : ContDiff ℝ ∞ b :=
  H.isSquareMap.smooth.snd

/-- The first coordinate of a chart on the two sides of the square. -/
theorem fst_iff (H : IsChart h a b) (hq : q ∈ unitSquare) :
    (a q = 0 ↔ q.1 = 0) ∧ (a q = 1 ↔ q.1 = 1) :=
  H.isSquareMap.fst_iff q hq

/-- The second coordinate of a chart on the two bases of the square. -/
theorem snd_iff (H : IsChart h a b) (hq : q ∈ unitSquare) :
    (b q = 0 ↔ q.2 = 0) ∧ (b q = 1 ↔ q.2 = 1) :=
  H.isSquareMap.snd_iff q hq

/-- The charts between two charts with the same first coordinate. -/
theorem between_snd (H : IsChart h a b) (H' : IsChart h a b') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsChart h a fun q => (1 - t) * b q + t * b' q := by
  refine ⟨H.isSquareMap.of_snd ((contDiff_const.mul H.smooth_snd).add
    (contDiff_const.mul H'.smooth_snd)) (fun q hq => ?_) (fun q hq e => ?_) fun q hq e => ?_,
    H.climb⟩
  · rw [jac_combination (H.smooth_snd.differentiable (by simp) q)
      (H'.smooth_snd.differentiable (by simp) q)]
    have h1 := H.jac_pos hq
    have h2 := H'.jac_pos hq
    nlinarith [ht.1, ht.2, mul_nonneg (sub_nonneg.2 ht.2) h1.le, mul_nonneg ht.1 h2.le]
  · rw [(H.snd_iff hq).1.2 e, (H'.snd_iff hq).1.2 e]
    ring
  · rw [(H.snd_iff hq).2.2 e, (H'.snd_iff hq).2.2 e]
    ring

/-- The charts between two charts with the same second coordinate. -/
theorem between_fst (H : IsChart h a b) (H' : IsChart h a' b) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : IsChart h (fun q => (1 - t) * a q + t * a' q) b := by
  have hpos : ∀ {c : ℝ × ℝ → ℝ} {q}, 0 < jac a c q → 0 < jac a' c q →
      0 < jac (fun q => (1 - t) * a q + t * a' q) c q := fun {c q} h1 h2 => by
    rw [jac_swap c, jac_combination (H.smooth_fst.differentiable (by simp) q)
      (H'.smooth_fst.differentiable (by simp) q), jac_swap a, jac_swap a']
    nlinarith [ht.1, ht.2, mul_nonneg (sub_nonneg.2 ht.2) h1.le, mul_nonneg ht.1 h2.le]
  refine ⟨H.isSquareMap.of_fst ((contDiff_const.mul H.smooth_fst).add
    (contDiff_const.mul H'.smooth_fst)) (fun q hq => hpos (H.jac_pos hq) (H'.jac_pos hq))
    (fun q hq e => ?_) fun q hq e => ?_, fun q hq => hpos (H.climb q hq) (H'.climb q hq)⟩
  · rw [(H.fst_iff hq).1.2 e, (H'.fst_iff hq).1.2 e]
    ring
  · rw [(H.fst_iff hq).2.2 e, (H'.fst_iff hq).2.2 e]
    ring

/-- **A second coordinate for both charts**, which is the old one near the bases. -/
theorem exists_middle (H : IsChart h a b) (hh : ContDiff ℝ ∞ h)
    (h0 : IsChart h Prod.fst Prod.snd) : ∃ B, IsChart h Prod.fst B ∧ IsChart h a B ∧
      ∀ q ∈ unitSquare, q.2 = 0 ∨ q.2 = 1 → ∀ᶠ p in 𝓝 q, B p = p.2 := by
  set ψ : ℝ × ℝ → ℝ := fun q => q.2 * (1 - q.2)
  have hψ : ContDiff ℝ ∞ ψ := contDiff_snd.mul (contDiff_const.sub contDiff_snd)
  have hψ0 : ∀ q ∈ unitSquare, 0 ≤ ψ q := fun q hq => mul_nonneg hq.2.1 (sub_nonneg.2 hq.2.2)
  have hc : Continuous fun q => fderiv ℝ a q (1, 0) :=
    (H.smooth_fst.continuous_fderiv (by simp)).clm_apply continuous_const
  set Z : Set (ℝ × ℝ) := unitSquare ∩ {q | fderiv ℝ a q (1, 0) ≤ 0}
  have hZ : IsCompact Z :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le hc continuous_const)
  have hψZ : ∀ q ∈ Z, 0 < ψ q := fun q hq => by
    refine lt_of_le_of_ne (hψ0 q hq.1) fun e => ?_
    have h1 := (H.isSquareMap.base hq.1
      ((mul_eq_zero.1 e.symm).imp_right fun e => by linarith)).2.1
    rw [(H.smooth_fst.differentiable (by simp) q).fderiv_prodMk
      (H.smooth_snd.differentiable (by simp) q)] at h1
    exact hq.2.not_gt h1
  -- a weight that makes the height outweigh the second coordinate
  obtain ⟨K, hK0, hK⟩ : ∃ K > (0 : ℝ), ∀ q ∈ unitSquare,
      0 < fderiv ℝ a q (1, 0) + K * ψ q * jac a h q := by
    have hj := continuous_jac H.smooth_fst hh
    have hpos : ∀ q ∈ Z, 0 < ψ q * jac a h q := fun q hq => mul_pos (hψZ q hq) (H.climb q hq.1)
    obtain ⟨M, hM⟩ := (hZ.image_of_continuousOn (f := fun q =>
      -fderiv ℝ a q (1, 0) / (ψ q * jac a h q)) (hc.neg.continuousOn.div
        (hψ.continuous.mul hj).continuousOn fun q hq => (hpos q hq).ne')).bddAbove
    refine ⟨max M 0 + 1, by positivity, fun q hq => ?_⟩
    by_cases hqZ : fderiv ℝ a q (1, 0) ≤ 0
    · have h1 := hpos q ⟨hq, hqZ⟩
      have h2 := (div_le_iff₀ h1).1 (hM ⟨q, ⟨hq, hqZ⟩, rfl⟩)
      nlinarith [mul_le_mul_of_nonneg_right (le_max_left M 0) h1.le]
    · exact add_pos_of_pos_of_nonneg (not_le.1 hqZ)
        (mul_nonneg (mul_nonneg (by positivity) (hψ0 q hq)) (H.climb q hq).le)
  -- the height, cut off near the bases
  obtain ⟨δ, hδ, hδZ⟩ := hZ.exists_forall_le' hψ.continuous.continuousOn hψZ
  obtain ⟨m, hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := unitSquare) hh.continuous.continuousOn
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm (0, 0) (by simp [unitSquare]))
  obtain ⟨l, hl, hl0, hl1, hln, hld⟩ := exists_slow_cutoff (half_pos hδ)
    (show 0 < (K * m + 1)⁻¹ by positivity)
  set g : ℝ × ℝ → ℝ := fun q => l (ψ q) * h q with hg_def
  have hg : ContDiff ℝ ∞ g := (hl.comp hψ).mul hh
  have hgd : ∀ q w, fderiv ℝ g q w =
      l (ψ q) * fderiv ℝ h q w + h q * (deriv l (ψ q) * ((1 - 2 * q.2) * w.2)) := fun q w => by
    have h1 : HasFDerivAt ψ _ q := (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).mul
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_sub 1)
    have h2 := ((hl.differentiable (by simp) (ψ q)).hasDerivAt.comp_hasFDerivAt q h1).mul
      (hh.differentiable (by simp) q).hasFDerivAt
    rw [show fderiv ℝ g q = _ from h2.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, neg_apply, ContinuousLinearMap.coe_snd']
    simp only [Function.comp_apply]
    ring
  have hcut : ∀ {c : ℝ × ℝ → ℝ}, ∀ q ∈ unitSquare, 0 ≤ jac c h q →
      (0 < fderiv ℝ c q (1, 0) ∨ δ ≤ ψ q ∧ 0 < fderiv ℝ c q (1, 0) + K * ψ q * jac c h q) →
      0 < fderiv ℝ c q (1, 0) + K * ψ q * jac c g q := fun {c} q hq hj hc => by
    have e : fderiv ℝ c q (1, 0) + K * ψ q * jac c g q = fderiv ℝ c q (1, 0) *
        (1 + K * h q * (ψ q * deriv l (ψ q)) * (1 - 2 * q.2)) + K * ψ q * l (ψ q) * jac c h q := by
      simp only [jac, hgd]
      ring
    rcases hc with hc | ⟨hδq, hc⟩
    · rw [e]
      refine add_pos_of_pos_of_nonneg (mul_pos hc ?_)
        (mul_nonneg (mul_nonneg (mul_nonneg hK0.le (hψ0 q hq)) (hln _)) hj)
      have h1 : |K * h q * (ψ q * deriv l (ψ q)) * (1 - 2 * q.2)| < 1 := by
        have h2 := hm q hq
        have h3 := hld _ (hψ0 q hq)
        have h4 : |1 - 2 * q.2| ≤ 1 := abs_le.2 ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hK0]
        rw [Real.norm_eq_abs] at h2
        calc K * |h q| * |ψ q * deriv l (ψ q)| * |1 - 2 * q.2|
            ≤ K * m * (K * m + 1)⁻¹ * 1 := by gcongr
          _ < 1 := by
            rw [mul_one, ← div_eq_mul_inv, div_lt_one (by positivity)]
            linarith
      linarith [(abs_lt.1 h1).1]
    · have h1 : deriv l (ψ q) = 0 := by
        have : l =ᶠ[𝓝 (ψ q)] fun _ => 1 := by
          filter_upwards [lt_mem_nhds (show δ / 2 < ψ q by linarith)] with s hs
          exact hl1 s hs.le
        rw [this.deriv_eq, deriv_const]
      rw [e, h1, hl1 _ (by linarith)]
      simpa using hc
  set E : ℝ × ℝ → ℝ := fun q => Real.exp (K * g q)
  set N : ℝ × ℝ → ℝ := fun q => q.2 * E q
  set D : ℝ × ℝ → ℝ := fun q => N q + (1 - q.2)
  have hE : ContDiff ℝ ∞ E := (contDiff_const.mul hg).exp
  have hN : ContDiff ℝ ∞ N := contDiff_snd.mul hE
  have hD : ContDiff ℝ ∞ D := hN.add (contDiff_const.sub contDiff_snd)
  have hDpos : ∀ q ∈ unitSquare, 0 < D q := fun q hq => by
    rcases hq.2.1.eq_or_lt with e | e
    · simp [D, N, ← e]
    · exact add_pos_of_pos_of_nonneg (mul_pos e (Real.exp_pos _)) (sub_nonneg.2 hq.2.2)
  obtain ⟨B, hB, hBq⟩ := exists_contDiff_eventuallyEq (K := unitSquare) (U := {q | 0 < D q})
    (f := fun q => N q / D q) (isCompact_Icc.prod isCompact_Icc)
    (isOpen_lt continuous_const hD.continuous) hDpos
    (hN.contDiffOn.div hD.contDiffOn fun q hq => (ne_of_gt hq))
  have hder : ∀ q ∈ unitSquare, ∃ c > 0, ∀ w, fderiv ℝ B q w =
      c * (K * ψ q * fderiv ℝ g q w + w.2) := fun q hq => by
    have hE' : HasFDerivAt E (E q • K • fderiv ℝ g q) q :=
      ((hg.differentiable (by simp) q).hasFDerivAt.const_mul K).exp
    have hN' : HasFDerivAt N _ q := hasFDerivAt_snd.mul hE'
    have hD' : HasFDerivAt D _ q := hN'.add ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_sub 1)
    have hBD : (fun p => B p * D p) =ᶠ[𝓝 q] N := by
      filter_upwards [hBq q hq, (isOpen_lt continuous_const hD.continuous).mem_nhds (hDpos q hq)]
        with p hp hp'
      rw [hp, div_mul_cancel₀ _ (ne_of_gt hp')]
    have h1 := ((hB.differentiable (by simp) q).hasFDerivAt.mul hD').unique
      (hN'.congr_of_eventuallyEq hBD)
    refine ⟨E q / D q ^ 2, div_pos (Real.exp_pos _) (pow_pos (hDpos q hq) 2), fun w => ?_⟩
    have h2 := DFunLike.congr_fun h1 w
    have h3 : B q * D q = N q := hBD.self_of_nhds
    simp only [add_apply, smul_apply, smul_eq_mul, neg_apply, ContinuousLinearMap.coe_snd'] at h2
    have h4 : D q = N q + (1 - q.2) := rfl
    have h5 : N q = q.2 * E q := rfl
    have h6 : ψ q = q.2 * (1 - q.2) := rfl
    rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 (hDpos q hq).ne')]
    set H' := fderiv ℝ g q w
    linear_combination D q * h2 - (q.2 * (E q * (K * H')) + E q * w.2 - w.2) * h3 +
      (q.2 * (E q * (K * H')) + E q * w.2) * h4 + w.2 * h5 - E q * K * H' * h6
  have hjac : ∀ {c : ℝ × ℝ → ℝ}, ∀ q ∈ unitSquare,
      0 < fderiv ℝ c q (1, 0) + K * ψ q * jac c g q → 0 < jac c B q := fun {c} q hq hc => by
    obtain ⟨m, hm, hBm⟩ := hder q hq
    have e : jac c B q = m * (fderiv ℝ c q (1, 0) + K * ψ q * jac c g q) := by
      simp only [jac, hBm]
      ring
    exact e ▸ mul_pos hm hc
  have hbase : ∀ q ∈ unitSquare, q.2 = 0 ∨ q.2 = 1 → ∀ᶠ p in 𝓝 q, B p = p.2 := fun q hq e => by
    have h1 : ψ q = 0 := by rcases e with e | e <;> simp [ψ, e]
    have h2 : ∀ᶠ p in 𝓝 q, l (ψ p) = 0 :=
      hψ.continuous.continuousAt.tendsto.eventually (show ∀ᶠ s in 𝓝 (ψ q), l s = 0 from
        h1 ▸ hl0)
    filter_upwards [hBq q hq, h2] with p hp hp2
    simp [hp, N, D, E, g, hp2]
  refine ⟨B, ⟨h0.isSquareMap.of_snd hB (fun q hq => hjac q hq (hcut q hq (h0.climb q hq).le
      (Or.inl ?_))) (fun q hq e => (hbase q hq (Or.inl e)).self_of_nhds.trans e)
      fun q hq e => (hbase q hq (Or.inr e)).self_of_nhds.trans e, h0.climb⟩,
    ⟨H.isSquareMap.of_snd hB (fun q hq => hjac q hq (hcut q hq (H.climb q hq).le ?_))
      (fun q hq e => (hbase q hq (Or.inl e)).self_of_nhds.trans e)
      fun q hq e => (hbase q hq (Or.inr e)).self_of_nhds.trans e, H.climb⟩, hbase⟩
  · simp [fderiv_fst]
  · by_cases hqZ : fderiv ℝ a q (1, 0) ≤ 0
    · exact Or.inr ⟨hδZ q ⟨hq, hqZ⟩, hK q hq⟩
    · exact Or.inl (not_le.1 hqZ)

/-- **A smooth path of charts** from the given coordinates to a chart. Near the bases it stands
still where the two are equal. -/
theorem exists_path (H : IsChart h a b) (hh : ContDiff ℝ ∞ h) (h0 : IsChart h Prod.fst Prod.snd) :
    ∃ X Y : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ Y ∧
      (∀ q, X (0, q) = q.1 ∧ Y (0, q) = q.2 ∧ X (1, q) = a q ∧ Y (1, q) = b q) ∧
      (∀ t, IsChart h (fun q => X (t, q)) fun q => Y (t, q)) ∧
      ∀ q ∈ unitSquare, q.2 = 0 ∨ q.2 = 1 → ∀ᶠ p in 𝓝 q, a p = p.1 → b p = p.2 →
        ∀ t, X (t, p) = p.1 ∧ Y (t, p) = p.2 := by
  obtain ⟨m, h1, h2, h3⟩ := H.exists_middle hh h0
  have hs : ∀ u v t, smoothStep u v t ∈ Icc (0 : ℝ) 1 := fun u v t =>
    ⟨smoothStep_nonneg u v t, smoothStep_le_one u v t⟩
  have hX := H.smooth_fst
  have hY := H.smooth_snd
  have hm := h1.smooth_snd
  have hss := fun u v => contDiff_smoothStep u v
  refine ⟨fun x => (1 - smoothStep 1 2 (3 * x.1)) * x.2.1 + smoothStep 1 2 (3 * x.1) * a x.2,
    fun x => (1 - smoothStep 0 1 (3 * x.1)) * x.2.2 + smoothStep 0 1 (3 * x.1) *
      ((1 - smoothStep 2 3 (3 * x.1)) * m x.2 + smoothStep 2 3 (3 * x.1) * b x.2), ?_, ?_, ?_, ?_,
    fun q hq hq' => (h3 q hq hq').mono fun p hp ha hb t => ?_⟩
  · fun_prop
  · fun_prop
  · intro q
    have e0 : ∀ u v, 0 ≤ u → u < v → smoothStep u v (3 * 0) = 0 := fun u v hu h =>
      smoothStep_of_le h (by linarith)
    have e1 : ∀ u v, v ≤ 3 → u < v → smoothStep u v (3 * 1) = 1 := fun u v hv h =>
      smoothStep_of_ge h (by linarith)
    simp only [e0 1 2 (by norm_num) (by norm_num), e0 0 1 le_rfl one_pos,
      e1 1 2 (by norm_num) (by norm_num), e1 0 1 (by norm_num) one_pos, e1 2 3 le_rfl (by norm_num)]
    simp
  · intro t
    rcases le_total (3 * t) 1 with ht | ht
    · simp only [smoothStep_of_le one_lt_two ht]
      simpa [smoothStep_of_le (show (2 : ℝ) < 3 by norm_num) (ht.trans one_le_two)]
        using h0.between_snd h1 (hs 0 1 (3 * t))
    · simp only [smoothStep_of_ge one_pos ht]
      rcases le_total (3 * t) 2 with ht' | ht'
      · simpa [smoothStep_of_le (show (2 : ℝ) < 3 by norm_num) ht']
          using h1.between_fst h2 (hs 1 2 (3 * t))
      · simpa [smoothStep_of_ge one_lt_two ht'] using h2.between_snd H (hs 2 3 (3 * t))
  · simp only [ha, hb, hp]
    exact ⟨by ring, by ring⟩

end IsChart

/-- **A change of parameters after which the coupon still climbs** is the end of a smooth path of
such changes, which begins with the given parameters. Near the bases the parameters stay the same
along the path if they do at its end. -/
theorem IsSquareMap.exists_path (H : IsSquareMap ρ) (hh : ContDiff ℝ ∞ h)
    (h0 : ∀ q ∈ unitSquare, 0 < fderiv ℝ h q (0, 1))
    (h1 : ∀ q ∈ unitSquare, 0 < fderiv ℝ (fun p => h (ρ p)) q (0, 1)) :
    ∃ R : ℝ × ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ R ∧ (∀ q ∈ unitSquare, R (0, q) = q ∧ R (1, q) = ρ q) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, IsSquareMap (fun q => R (t, q)) ∧
        ∀ q ∈ unitSquare, 0 < fderiv ℝ (fun p => h (R (t, p))) q (0, 1)) ∧
      ∀ q ∈ unitSquare, q.2 = 0 ∨ q.2 = 1 → ∀ᶠ p in 𝓝[unitSquare] q, ρ p = p →
        ∀ t ∈ Icc (0 : ℝ) 1, R (t, p) = p := by
  obtain ⟨g, G, hg⟩ := H.exists_inverse
  have hc : IsChart h (fun q => (g q).1) fun q => (g q).2 := ⟨G, fun q hq => by
    rw [G.jac_eq H.smooth (fun q hq => (hg q hq).2) hh hq]
    exact mul_pos (h1 _ (G.bijOn.mapsTo hq)) (G.jac_pos q hq)⟩
  have hid : IsChart h Prod.fst Prod.snd :=
    ⟨isSquareMap_id, fun q hq => by simpa [jac, fderiv_fst] using h0 q hq⟩
  obtain ⟨X, Y, hX, hY, hXY, K, hstill⟩ := hc.exists_path hh hid
  obtain ⟨L, hL, hLK⟩ := exists_leftInverse (f := fun x : ℝ × ℝ × ℝ => (x.1, X x, Y x))
    (K := Icc (0 : ℝ) 1 ×ˢ unitSquare) (contDiff_fst.prodMk (hX.prodMk hY))
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) (fun x hx y hy e => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have hx' : x = (x.1, x.2) := rfl
      rw [hx', e1] at e2
      exact Prod.ext e1 ((K y.1).isSquareMap.bijOn.injOn hx.2 hy.2 e2)) fun x hx => by
      have hd : ∀ {C : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ ∞ C →
          fderiv ℝ (fun q => C (x.1, q)) x.2 = (fderiv ℝ C x).comp (.inr ℝ ℝ (ℝ × ℝ)) := fun hC =>
        (HasFDerivAt.comp (g := _) x.2 (hC.differentiable (by simp) (x.1, x.2)).hasFDerivAt
          (hasFDerivAt_prodMk_right x.1 x.2)).fderiv
      have h2 := (K x.1).smooth_fst.differentiable (by simp) x.2
      have h3 := (K x.1).smooth_snd.differentiable (by simp) x.2
      have hi := (injective_fderiv_pair_iff h2 h3).2 ((K x.1).jac_pos hx.2).ne'
      rw [h2.fderiv_prodMk h3, hd hX, hd hY] at hi
      rw [(hasFDerivAt_fst.prodMk ((hX.differentiable (by simp) x).hasFDerivAt.prodMk
        (hY.differentiable (by simp) x).hasFDerivAt)).fderiv]
      refine (injective_iff_map_eq_zero _).2 ?_
      rintro ⟨t, w⟩ hv
      obtain ⟨rfl : t = 0, h1⟩ := Prod.mk_eq_zero.1 hv
      exact Prod.ext rfl ((injective_iff_map_eq_zero _).1 hi w h1)
  have hR : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, (L (t, X (t, q), Y (t, q))).2 = q :=
    fun t ht q hq => congrArg Prod.snd (hLK (t, q) ⟨ht, hq⟩)
  refine ⟨fun x => (L x).2, hL.snd, fun q hq => ⟨?_, ?_⟩, fun t ht => ?_, fun q hq hq' => ?_⟩
  · have h2 := hR 0 (by simp) q hq
    rwa [(hXY q).1, (hXY q).2.1] at h2
  · have h2 := hR 1 (by simp) (ρ q) (H.bijOn.mapsTo hq)
    rwa [(hXY _).2.2.1, (hXY _).2.2.2, (hg q hq).1] at h2
  · have hs : ContDiff ℝ ∞ fun q => (L (t, q)).2 := hL.snd.comp (contDiff_prodMk_right t)
    refine ⟨(K t).isSquareMap.of_inverse hs (hR t ht), fun p hp => ?_⟩
    obtain ⟨q, hq, rfl⟩ := (K t).isSquareMap.bijOn.surjOn hp
    have h2 := (K t).isSquareMap.jac_eq hs (hR t ht) hh hq
    exact pos_of_mul_pos_left (h2 ▸ (K t).climb q hq) ((K t).jac_pos hq).le
  · filter_upwards [nhdsWithin_le_nhds (hstill q hq hq'), self_mem_nhdsWithin] with p hp hpq e t ht
    have h2 : g p = p := by rw [← e, (hg p hpq).1, e]
    obtain ⟨e1, e2⟩ := hp (by rw [h2]) (by rw [h2]) t
    have h3 := hR t ht p hpq
    rwa [e1, e2] at h3

end FurtherNotions.CouponTurn

end
