/-
A complex frame of the strip for a field of complex structures with limits at the ends.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeFill
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeTrivialisation
import Canon.Lemmas.FloerAnalysis.TR.IndexBridge.Frame

/-!
# Complex frames of fields of complex structures

A smooth field `K` of complex structures of `ℂ^d` on the strip, with limits at both ends, is
`Θ ∘ i ∘ Θ⁻¹` for a smooth field `Θ` of invertible maps, whose limits can be prescribed up to a
constant complex linear map at the right end.

## Main result

* `SeidelSmith.StripIndex.exists_intertwiner`
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped ContDiff Topology

noncomputable section

namespace SeidelSmith.StripIndex

variable {d : ℕ}

/-- A map near the identity is invertible. -/
theorem isUnit_one_add {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : ‖A‖ < 1) : IsUnit (1 + A) := by
  have h' : ‖-A‖ < 1 := by rwa [norm_neg]
  simpa using (Units.oneSub (-A) h').isUnit

/-- The turn of near structures is near the identity. -/
theorem norm_turn_sub_one_le {A' A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : A * A = -1) :
    ‖turn A' A - 1‖ ≤ 2⁻¹ * (‖A' - A‖ * ‖A‖) := by
  have e : turn A' A - 1 = -((2⁻¹ : ℝ) • ((A' - A) * A)) := by
    rw [turn, sub_mul, h]
    module
  rw [e, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num)]
  exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by norm_num)

/-- A structure with a complex frame squares to minus one. -/
theorem mul_self_of_intertwines {k m : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hm : IsUnit m)
    (h : k * m = m * Gauge.mulI d) : k * k = -1 := by
  have hII : Gauge.mulI d * Gauge.mulI d = -1 := ContinuousLinearMap.ext fun v => by
    change Complex.I • Complex.I • v = -v
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  refine hm.mul_right_cancel ?_
  rw [mul_assoc, h, ← mul_assoc, h, mul_assoc, hII]
  exact ((Commute.neg_one_left m).eq).symm

/-- Near an end the field is near its limit, so that the turn onto the limit is near the
identity. -/
theorem exists_time_turn {K : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {k : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {σ : ℤˣ} (hK2 : ∀ p ∈ strip, K p * K p = -1)
    (hk : EndLimit K k σ) :
    ∃ T : ℝ, ∀ p ∈ strip, T ≤ ((σ : ℤ) : ℝ) * p.2 → ‖turn (k p.1) (K p) - 1‖ ≤ 2⁻¹ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hk.contDiffOn_limit.continuousOn
  obtain ⟨T, hT⟩ := hk.exists_norm_sub_le (ε := 1 / (|C| + 1)) (by positivity)
  refine ⟨T, fun p hp ht => (norm_turn_sub_one_le (hK2 p hp)).trans ?_⟩
  have h1 := hT p hp ht
  have h2 : ‖K p‖ ≤ |C| + 1 := by
    have h3 : 1 / (|C| + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [abs_nonneg C])
    calc ‖K p‖ = ‖k p.1 + (K p - k p.1)‖ := by rw [add_sub_cancel]
      _ ≤ ‖k p.1‖ + ‖K p - k p.1‖ := norm_add_le _ _
      _ ≤ |C| + 1 := add_le_add ((hC p.1 hp.1).trans (le_abs_self C)) (h1.trans h3)
  have h4 : ‖k p.1 - K p‖ * ‖K p‖ ≤ 1 := by
    calc ‖k p.1 - K p‖ * ‖K p‖ ≤ 1 / (|C| + 1) * (|C| + 1) := by
          rw [norm_sub_rev]
          exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 1 := by rw [div_mul_cancel₀ _ (by positivity)]
  linarith

/-- **Complex frames.** A smooth field of complex structures on the strip with limits at the ends
has a smooth complex frame with the limits `mm` at the left and `mp c` at the right end, for given
complex frames `mm`, `mp` of the limits. -/
theorem exists_intertwiner {K : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {km kp mm mp : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hK : ContDiffOn ℝ ∞ K strip)
    (hK2 : ∀ p ∈ strip, K p * K p = -1) (hkm : EndLimit K km (-1)) (hkp : EndLimit K kp 1)
    (hmm : ContDiffOn ℝ ∞ mm (Icc 0 1)) (hmp : ContDiffOn ℝ ∞ mp (Icc 0 1))
    (hmmI : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (mm s) ∧ km s * mm s = mm s * Gauge.mulI d)
    (hmpI : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (mp s) ∧ kp s * mp s = mp s * Gauge.mulI d) :
    ∃ (Θ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (c : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      ContDiffOn ℝ ∞ Θ strip ∧
      (∀ p ∈ strip, IsUnit (Θ p) ∧ K p * Θ p = Θ p * Gauge.mulI d) ∧
      IsUnit c ∧ Commute c (Gauge.mulI d) ∧
      EndLimit Θ mm (-1) ∧ EndLimit Θ (fun s => mp s * c) 1 := by
  obtain ⟨Tm, hTm⟩ := exists_time_turn hK2 hkm
  obtain ⟨Tp, hTp⟩ := exists_time_turn hK2 hkp
  obtain ⟨T, hT0, hTm', hTp'⟩ : ∃ T : ℝ, 0 ≤ T ∧ Tm ≤ T ∧ Tp ≤ T :=
    ⟨max 0 (max Tm Tp), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  replace hTm : ∀ p ∈ strip, p.2 ≤ -T → ‖turn (km p.1) (K p) - 1‖ ≤ 2⁻¹ := fun p hp ht =>
    hTm p hp (by simp; linarith)
  replace hTp : ∀ p ∈ strip, T ≤ p.2 → ‖turn (kp p.1) (K p) - 1‖ ≤ 2⁻¹ := fun p hp ht =>
    hTp p hp (by simp; linarith)
  have hkm2 : ∀ s ∈ Icc (0 : ℝ) 1, km s * km s = -1 := fun s hs =>
    mul_self_of_intertwines (hmmI s hs).1 (hmmI s hs).2
  have hkp2 : ∀ s ∈ Icc (0 : ℝ) 1, kp s * kp s = -1 := fun s hs =>
    mul_self_of_intertwines (hmpI s hs).1 (hmpI s hs).2
  -- the turn onto the limits near the ends
  set χp : ℝ → ℝ := fun t => Real.smoothTransition (t - T) with hχp
  set χm : ℝ → ℝ := fun t => Real.smoothTransition (-t - T) with hχm
  set τ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p =>
    1 + (χp p.2 • (turn (kp p.1) (K p) - 1) + χm p.2 • (turn (km p.1) (K p) - 1)) with hτ
  have hχps : ContDiff ℝ ∞ fun p : ℝ × ℝ => χp p.2 :=
    Real.smoothTransition.contDiff.comp (contDiff_snd.sub contDiff_const)
  have hχms : ContDiff ℝ ∞ fun p : ℝ × ℝ => χm p.2 :=
    Real.smoothTransition.contDiff.comp (contDiff_snd.neg.sub contDiff_const)
  have hturn : ∀ {k : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, ContDiffOn ℝ ∞ k (Icc 0 1) →
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => turn (k p.1) (K p)) strip := fun {k} hk =>
    (contDiffOn_const (c := (1 / 2 : ℝ))).smul (contDiffOn_const.sub
      ((hk.comp contDiff_fst.contDiffOn fun p hp => hp.1).mul hK))
  have hτs : ContDiffOn ℝ ∞ τ strip :=
    contDiffOn_const.add ((hχps.contDiffOn.smul
      ((hturn hkp.contDiffOn_limit).sub contDiffOn_const)).add
        (hχms.contDiffOn.smul ((hturn hkm.contDiffOn_limit).sub contDiffOn_const)))
  have hχ1 : ∀ a : ℝ, ‖Real.smoothTransition a‖ ≤ 1 := fun a => by
    rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg a)]
    exact Real.smoothTransition.le_one a
  have hp0 : ∀ t : ℝ, t ≤ T → χp t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hm0 : ∀ t : ℝ, -T ≤ t → χm t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hp1 : ∀ t : ℝ, T + 1 ≤ t → χp t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hm1 : ∀ t : ℝ, t ≤ -(T + 1) → χm t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hτp : ∀ p : ℝ × ℝ, T + 1 ≤ p.2 → τ p = turn (kp p.1) (K p) := fun p ht => by
    simp only [hτ, hp1 p.2 ht, hm0 p.2 (by linarith)]
    module
  have hτm : ∀ p : ℝ × ℝ, p.2 ≤ -(T + 1) → τ p = turn (km p.1) (K p) := fun p ht => by
    simp only [hτ, hm1 p.2 ht, hp0 p.2 (by linarith)]
    module
  have hτu : ∀ p ∈ strip, IsUnit (τ p) := by
    intro p hp
    refine isUnit_one_add ?_
    rcases le_total p.2 T with h | h
    · rw [show χp p.2 • (turn (kp p.1) (K p) - 1) + χm p.2 • (turn (km p.1) (K p) - 1) =
        χm p.2 • (turn (km p.1) (K p) - 1) by rw [hp0 p.2 h]; module, norm_smul]
      rcases le_total (-T) p.2 with h' | h'
      · rw [hm0 p.2 h', norm_zero, zero_mul]
        exact one_pos
      · calc ‖χm p.2‖ * ‖turn (km p.1) (K p) - 1‖ ≤ 1 * 2⁻¹ :=
              mul_le_mul (hχ1 _) (hTm p hp h') (norm_nonneg _) one_pos.le
          _ < 1 := by norm_num
    · rw [show χp p.2 • (turn (kp p.1) (K p) - 1) + χm p.2 • (turn (km p.1) (K p) - 1) =
        χp p.2 • (turn (kp p.1) (K p) - 1) by rw [hm0 p.2 (by linarith)]; module, norm_smul]
      calc ‖χp p.2‖ * ‖turn (kp p.1) (K p) - 1‖ ≤ 1 * 2⁻¹ :=
            mul_le_mul (hχ1 _) (hTp p hp h) (norm_nonneg _) one_pos.le
        _ < 1 := by norm_num
  -- the static field
  set K' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p =>
    τ p * K p * Ring.inverse (τ p) with hK'
  have hK's : ContDiffOn ℝ ∞ K' strip := (hτs.mul hK).mul (contDiffOn_inverse hτs hτu)
  have hK'2 : ∀ p ∈ strip, K' p * K' p = -1 := fun p hp => by
    have e : K' p * K' p = τ p * (K p * K p) * Ring.inverse (τ p) := by
      calc K' p * K' p = τ p * K p * (Ring.inverse (τ p) * τ p) * K p * Ring.inverse (τ p) := by
            simp only [hK', mul_assoc]
        _ = _ := by rw [Ring.inverse_mul_cancel _ (hτu p hp), mul_one]; simp only [mul_assoc]
    rw [e, hK2 p hp]
    refine ContinuousLinearMap.ext fun v => ?_
    show τ p (-(Ring.inverse (τ p) v)) = -v
    rw [map_neg]
    exact congrArg Neg.neg (DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hτu p hp)) v)
  have hK'p : ∀ p ∈ strip, T + 1 ≤ p.2 → K' p = kp p.1 := fun p hp ht => by
    simp only [hK', hτp p ht]
    rw [← mul_turn (hkp2 p.1 hp.1) (hK2 p hp), mul_assoc, Ring.mul_inverse_cancel _
      (hτp p ht ▸ hτu p hp), mul_one]
  have hK'm : ∀ p ∈ strip, p.2 ≤ -(T + 1) → K' p = km p.1 := fun p hp ht => by
    simp only [hK', hτm p ht]
    rw [← mul_turn (hkm2 p.1 hp.1) (hK2 p hp), mul_assoc, Ring.mul_inverse_cancel _
      (hτm p ht ▸ hτu p hp), mul_one]
  obtain ⟨Θ', Kp, Km, hΘs, hΘ, hΘp, hΘm, hKpu, hKmu, hKpI, hKmI, hΘe⟩ :=
    IndexBridge.exists_normalised_frame (r := 0) (R := T + 1) (I := fun q => K' q.1) (Dp := mp)
      (Dm := mm) (by linarith) le_rfl
      (hK's.comp contDiff_fst.contDiffOn fun q hq => hq.1) (fun q hq => hK'2 q.1 hq.1)
      (fun s hs v _ t t' ht ht' => by
        rw [hK'p (s, t) ⟨hs, trivial⟩ ht.le, hK'p (s, t') ⟨hs, trivial⟩ ht'.le])
      (fun s hs v _ t t' ht ht' => by
        rw [hK'm (s, t) ⟨hs, trivial⟩ ht.le, hK'm (s, t') ⟨hs, trivial⟩ ht'.le])
      hmp hmm
      (fun s hs => ⟨(hmpI s hs).1, by
        rw [hK'p (s, T + 1 + 1) ⟨hs, trivial⟩ (by show T + 1 ≤ T + 1 + 1; linarith)]
        exact (hmpI s hs).2.symm⟩)
      (fun s hs => ⟨(hmmI s hs).1, by
        rw [hK'm (s, -(T + 1 + 1)) ⟨hs, trivial⟩ (by show -(T + 1 + 1) ≤ -(T + 1); linarith)]
        exact (hmmI s hs).2.symm⟩)
  have hmem : ∀ p ∈ strip, (p, (0 : Fin d → ℂ)) ∈
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 0 := fun p hp =>
    ⟨hp, mem_closedBall_self le_rfl⟩
  have hKm'I : Commute (Ring.inverse Km) (Gauge.mulI d) := commute_inverse hKmI hKmu
  have hone : ∀ {σ : ℤˣ} {k : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, EndLimit K k σ →
      (∀ s ∈ Icc (0 : ℝ) 1, k s * k s = -1) →
      (∀ p ∈ strip, T + 1 ≤ ((σ : ℤ) : ℝ) * p.2 → τ p = turn (k p.1) (K p)) →
      EndLimit τ (fun _ => 1) σ := by
    intro σ k hk hk2 hτk
    have h1 := (EndLimit.of_fst hk.contDiffOn_limit σ).mul hk
    have h2 := h1.comp_contDiff
      (Φ := fun A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => (1 / 2 : ℝ) • (1 - A))
      ((contDiff_const.sub contDiff_id).const_smul _)
    refine (h2.congr (T₀ := T + 1) fun p hp ht => hτk p hp ht).congr_limit fun s hs => ?_
    simp only [hk2 s hs]
    module
  refine ⟨fun p => Ring.inverse (τ p) * Θ' (p, 0) * Ring.inverse Km, Kp * Ring.inverse Km,
    ((contDiffOn_inverse hτs hτu).mul (hΘs.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      hmem)).mul contDiffOn_const, fun p hp => ?_, hKpu.mul hKmu.ringInverse,
    hKpI.mul_left hKm'I, ?_, ?_⟩
  · obtain ⟨hu, hi⟩ := hΘ _ (hmem p hp)
    refine ⟨((hτu p hp).ringInverse.mul hu).mul hKmu.ringInverse, ?_⟩
    have e : K p * Ring.inverse (τ p) = Ring.inverse (τ p) * K' p := by
      simp only [hK']
      rw [← mul_assoc, ← mul_assoc, Ring.inverse_mul_cancel _ (hτu p hp), one_mul]
    calc K p * (Ring.inverse (τ p) * Θ' (p, 0) * Ring.inverse Km)
        = Ring.inverse (τ p) * (K' p * Θ' (p, 0)) * Ring.inverse Km := by
          rw [← mul_assoc, ← mul_assoc, e]; simp only [mul_assoc]
      _ = Ring.inverse (τ p) * Θ' (p, 0) * (Gauge.mulI d * Ring.inverse Km) := by
          rw [← hi]; simp only [mul_assoc]
      _ = _ := by rw [← hKm'I.eq]; simp only [mul_assoc]
  · have h1 : EndLimit (fun p => Θ' (p, 0)) (fun s => mm s * Km) (-1) :=
      (EndLimit.of_fst (hmm.mul contDiffOn_const) (-1)).congr (T₀ := T + 1 + 2) fun p hp ht => by
        rw [show Θ' (p, 0) = Θ' ((p.1, p.2), 0) from rfl, hΘm p.1 0 p.2 (by simp at ht; linarith)]
        exact (hΘe p.1 hp.1).2
    have h2 := hone hkm hkm2 fun p _ ht => hτm p (by simp at ht; linarith)
    refine (((h2.inverse fun _ _ => isUnit_one).mul h1).mul (EndLimit.const (Ring.inverse Km)
      (-1))).congr_limit fun s hs => ?_
    simp only [Ring.inverse_one, one_mul, mul_assoc, Ring.mul_inverse_cancel _ hKmu, mul_one]
  · have h1 : EndLimit (fun p => Θ' (p, 0)) (fun s => mp s * Kp) 1 :=
      (EndLimit.of_fst (hmp.mul contDiffOn_const) 1).congr (T₀ := T + 1 + 2) fun p hp ht => by
        rw [show Θ' (p, 0) = Θ' ((p.1, p.2), 0) from rfl, hΘp p.1 0 p.2 (by simpa using ht)]
        exact (hΘe p.1 hp.1).1
    have h2 := hone hkp hkp2 fun p _ ht => hτp p (by simpa using ht)
    refine (((h2.inverse fun _ _ => isUnit_one).mul h1).mul (EndLimit.const (Ring.inverse Km)
      1)).congr_limit fun s hs => ?_
    simp only [Ring.inverse_one, one_mul, mul_assoc]

end SeidelSmith.StripIndex
