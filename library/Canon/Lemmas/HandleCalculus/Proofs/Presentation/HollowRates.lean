/-
Rates of the barrier and of a cut of a hollow ball along a field crossing it outwards.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.HollowCut
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.HollowModel
import Canon.Lemmas.Kirby.DottedBasic

/-!
# Outward fields and cuts of hollow balls

Let a continuous field on the hollow ball increase every defining function where it vanishes.
Then it increases the barrier near the boundary, and a cut which is close enough to the boundary
is crossed by it upwards and has a given compact set of the open hollow ball below it.

## Main results

* `HandleCalculus.HollowModel.eventually_barrier_rate_pos`;
* `HandleCalculus.HollowModel.exists_cutData_rate_pos`.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace
open Kirby (secondCoord hollowBall IsDotConfiguration)
open HandleCalculus.HollowCut (bump cutFun IsCutData)

namespace HandleCalculus.HollowModel

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k : ℕ} {c : Fin k → ℂ} {ε : ℝ} {ℓ : E4 →L[ℝ] ℝ} {ξ : E4 → E4} {p v : E4}

/-- The rate of a defining function along a continuous field is continuous. -/
theorem continuousOn_hollowFun_rate {s : Set E4} (hξ : ContinuousOn ξ s) (a : Option (Fin k)) :
    ContinuousOn (fun q => fderiv ℝ (hollowFun c ε a) q (ξ q)) s :=
  (((contDiff_hollowFun a).continuous_fderiv (by simp)).continuousOn).clm_apply hξ

/-- Near a boundary point the field increases the barrier. -/
theorem eventually_barrier_rate_pos (hε : 0 < ε)
    (hξ : ContinuousOn ξ (hollowBall (range c) ε)) (hp : p ∈ hollowBall (range c) ε)
    {a₀ : Option (Fin k)} (ha₀ : hollowFun c ε a₀ p = 0)
    (hpos : ∀ a, hollowFun c ε a p = 0 → 0 < fderiv ℝ (hollowFun c ε a) p (ξ p)) :
    ∀ᶠ q in 𝓝[openHollow c ε] p, 0 < fderiv ℝ (barrier c ε ℓ) q (ξ q) := by
  classical
  have hsub : openHollow c ε ⊆ hollowBall (range c) ε := fun q hq =>
    (mem_hollowBall_iff hε).2 fun a => (hq a).le
  have hR : ∀ a, Tendsto (fun q => fderiv ℝ (hollowFun c ε a) q (ξ q)) (𝓝[openHollow c ε] p)
      (𝓝 (fderiv ℝ (hollowFun c ε a) p (ξ p))) := fun a =>
    ((continuousOn_hollowFun_rate hξ a) p hp).mono hsub
  have hr : ∀ a, Tendsto (fun q => -hollowFun c ε a q) (𝓝[openHollow c ε] p)
      (𝓝 (-hollowFun c ε a p)) := fun a =>
    (contDiff_hollowFun a).continuous.neg.continuousWithinAt
  set T : Option (Fin k) → E4 → ℝ := fun a q =>
    fderiv ℝ (hollowFun c ε a) q (ξ q) / -hollowFun c ε a q
  have hlow : ∀ a, ∀ᶠ q in 𝓝[openHollow c ε] p,
      (if hollowFun c ε a p = 0 then 0 else T a p - 1) ≤ T a q := fun a => by
    by_cases ha : hollowFun c ε a p = 0
    · rw [if_pos ha]
      filter_upwards [(hR a).eventually (eventually_gt_nhds (hpos a ha)), self_mem_nhdsWithin]
        with q hq hqo
      exact div_nonneg hq.le (neg_nonneg.2 (hqo a).le)
    · rw [if_neg ha]
      exact (((hR a).div (hr a) (neg_ne_zero.2 ha)).eventually
        (eventually_ge_nhds (sub_one_lt _)))
  have hℓ : ∀ᶠ q in 𝓝[openHollow c ε] p, ℓ (ξ q) ≤ ℓ (ξ p) + 1 :=
    ((ℓ.continuous.tendsto _).comp (((hξ p hp).mono hsub).tendsto)).eventually
      (eventually_le_nhds (lt_add_one _))
  have hbig : Tendsto (T a₀) (𝓝[openHollow c ε] p) atTop := by
    have h0 : Tendsto (fun q => (-hollowFun c ε a₀ q)⁻¹) (𝓝[openHollow c ε] p) atTop := by
      refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have := hr a₀
        rwa [ha₀, neg_zero] at this
      · filter_upwards [self_mem_nhdsWithin] with q hq using neg_pos.2 (hq a₀)
    exact Tendsto.pos_mul_atTop (hpos a₀ ha₀) (hR a₀) h0
  set bound : ℝ := ∑ a ∈ Finset.univ.erase a₀, if hollowFun c ε a p = 0 then 0 else T a p - 1
  filter_upwards [eventually_all.2 hlow, hℓ, hbig.eventually_gt_atTop (ℓ (ξ p) + 1 - bound),
    self_mem_nhdsWithin] with q hq hql hq₀ hqo
  rw [fderiv_barrier_apply hqo, ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
  have := Finset.sum_le_sum (s := Finset.univ.erase a₀) fun a _ => hq a
  change bound ≤ _ at this
  simp only [T] at this hq₀ ⊢
  linarith

/-- A function positive on the zeros of another one is bounded below near them. -/
private theorem exists_pos_near {H : Set E4} (hH : IsCompact H) {f r : E4 → ℝ}
    (hf : ContinuousOn f H) (hr : ContinuousOn r H) (h : ∀ q ∈ H, r q = 0 → 0 < f q) :
    ∃ γ > 0, ∃ m > 0, ∀ q ∈ H, |r q| ≤ γ → m ≤ f q := by
  obtain ⟨γ, hγ, hγH⟩ : ∃ γ > 0, ∀ q ∈ H, |r q| ≤ γ → 0 < f q := by
    rcases ({q | q ∈ H ∧ f q ≤ 0}).eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, fun q hq _ => not_le.1 fun hle => by
        simpa [h0] using (show q ∈ {q | q ∈ H ∧ f q ≤ 0} from ⟨hq, hle⟩)⟩
    have hc : IsCompact {q | q ∈ H ∧ f q ≤ 0} :=
      hH.of_isClosed_subset (hH.isClosed.isClosed_le hf continuousOn_const) fun q hq => hq.1
    obtain ⟨q₀, hq₀, hmin⟩ := hc.exists_isMinOn hne (hr.abs.mono fun q hq => hq.1)
    have h0 : 0 < |r q₀| := abs_pos.2 fun h0 => (h q₀ hq₀.1 h0).not_ge hq₀.2
    refine ⟨|r q₀| / 2, half_pos h0, fun q hq hle => not_le.1 fun hf0 => ?_⟩
    have := isMinOn_iff.1 hmin q ⟨hq, hf0⟩
    linarith
  have hc : IsCompact {q | q ∈ H ∧ |r q| ≤ γ} :=
    hH.of_isClosed_subset (hH.isClosed.isClosed_le hr.abs continuousOn_const) fun q hq => hq.1
  rcases ({q | q ∈ H ∧ |r q| ≤ γ}).eq_empty_or_nonempty with h0 | hne
  · exact ⟨γ, hγ, 1, one_pos, fun q hq hle => by
      simpa [h0] using (show q ∈ {q | q ∈ H ∧ |r q| ≤ γ} from ⟨hq, hle⟩)⟩
  obtain ⟨q₀, hq₀, hmin⟩ := hc.exists_isMinOn hne (hf.mono fun q hq => hq.1)
  exact ⟨γ, hγ, f q₀, hγH q₀ hq₀.1 hq₀.2, fun q hq hle => isMinOn_iff.1 hmin q ⟨hq, hle⟩⟩

/-- The derivative of the cut, in terms of the defining functions. -/
theorem fderiv_cutFun {μ ν ρ : ℝ} :
    fderiv ℝ (cutFun c μ ν ρ) p v = fderiv ℝ (hollowFun c ε none) p v -
      2 * ⟪secondCoord p, secondCoord v⟫ * ∑ i, bump μ ν (‖secondCoord p - c i‖ ^ 2) +
      (ρ ^ 2 - ‖secondCoord p‖ ^ 2) * ∑ i, (ν - ‖secondCoord p - c i‖ ^ 2)⁻¹ ^ 2 *
        bump μ ν (‖secondCoord p - c i‖ ^ 2) * fderiv ℝ (hollowFun c ε (some i)) p v := by
  have hw : HasFDerivAt secondCoord wMap p :=
    wMap.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun q => (wMap_apply q).symm)
  have hS : ∀ i, HasFDerivAt (fun q => bump μ ν (‖secondCoord q - c i‖ ^ 2))
      ((-((ν - ‖secondCoord p - c i‖ ^ 2)⁻¹ ^ 2 * bump μ ν (‖secondCoord p - c i‖ ^ 2))) •
        ((2 : ℕ) • (innerSL ℝ (secondCoord p - c i)).comp wMap)) p := fun i =>
    (HollowCut.hasDerivAt_bump (μ := μ) (ν := ν)).comp_hasFDerivAt p ((hw.sub_const (c i)).norm_sq)
  have he : cutFun c μ ν ρ = fun q => ‖q‖ ^ 2 - ‖secondCoord q‖ ^ 2 -
      (ρ ^ 2 - ‖secondCoord q‖ ^ 2) * (1 - ∑ i, bump μ ν (‖secondCoord q - c i‖ ^ 2)) :=
    funext fun q => by rw [cutFun, Kirby.DottedCircle.norm_sq_eq]; ring
  have hd := ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.fun_sub hw.norm_sq).fun_sub
    ((hw.norm_sq.const_sub (ρ ^ 2)).fun_mul
      ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hS i).const_sub 1))
  rw [he, HasFDerivAt.fderiv hd]
  simp only [fderiv_hollowFun_none, fderiv_hollowFun_some, sub_apply, add_apply, neg_apply,
    FunLike.coe_smul, Pi.smul_apply, sum_apply, ContinuousLinearMap.comp_apply, wMap_apply,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Pi.mul_apply,
    Pi.ofNat_apply]
  rw [← Finset.sum_neg_distrib]
  simp only [mul_neg, neg_mul, neg_neg, Finset.sum_neg_distrib]
  ring

/-- A cut near the boundary is crossed by the field upwards. -/
theorem exists_cutData_rate_pos (hc : IsDotConfiguration (range c) ε) (hinj : Function.Injective c)
    (hξ : ContinuousOn ξ (hollowBall (range c) ε))
    (hpos : ∀ q ∈ hollowBall (range c) ε, ∀ a, hollowFun c ε a q = 0 →
      0 < fderiv ℝ (hollowFun c ε a) q (ξ q))
    {K : Set E4} (hK : IsCompact K) (hKo : K ⊆ openHollow c ε) {ρ₀ ν₀ : ℝ} (hρ₀ : ρ₀ < 1)
    (hν₀ : ε ^ 2 < ν₀) :
    ∃ μ ν ρ, IsCutData c ε μ ν ρ ∧ ρ₀ < ρ ∧ ν < ν₀ ∧ (∀ q ∈ K, cutFun c μ ν ρ q < 0) ∧
      ∀ q, cutFun c μ ν ρ q = 0 → 0 < fderiv ℝ (cutFun c μ ν ρ) q (ξ q) := by
  classical
  have hε := hc.2.1
  have hH := Kirby.isCompact_hollowBall (range c) ε
  obtain ⟨δ, hδ, hδ1, hδ2⟩ := exists_margin hc hinj
  -- positive rates near the sphere and near the discs
  obtain ⟨γ, hγ, m₀, hm₀, hnone⟩ := exists_pos_near hH (continuousOn_hollowFun_rate hξ none)
    ((contDiff_hollowFun (c := c) (ε := ε) none).continuous.continuousOn) fun q hq =>
      hpos q hq none
  choose γ' hγ' m' hm' hsome using fun i : Fin k => exists_pos_near hH
    (continuousOn_hollowFun_rate hξ (some i))
    ((contDiff_hollowFun (c := c) (ε := ε) (some i)).continuous.continuousOn) fun q hq =>
      hpos q hq (some i)
  obtain ⟨B, hB⟩ : ∃ B, ∀ q ∈ hollowBall (range c) ε,
      |fderiv ℝ (hollowFun c ε none) q (ξ q)| ≤ B ∧
      |2 * ⟪secondCoord q, secondCoord (ξ q)⟫| ≤ B := by
    have hwc : ContinuousOn (fun q => 2 * ⟪secondCoord q, secondCoord (ξ q)⟫)
        (hollowBall (range c) ε) :=
      continuousOn_const.mul (Kirby.continuous_secondCoord.continuousOn.inner
        (Kirby.continuous_secondCoord.comp_continuousOn hξ))
    obtain ⟨B, hB⟩ := hH.exists_bound_of_continuousOn
      ((continuousOn_hollowFun_rate hξ (none : Option (Fin k))).prodMk hwc)
    exact ⟨B, fun q hq => ⟨(norm_fst_le _).trans (hB q hq), (norm_snd_le _).trans (hB q hq)⟩⟩
  -- the radius of the sphere
  have hev : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ρ₀ < ρ ∧ 0 < ρ ∧ 1 - γ / 2 ≤ ρ ^ 2 ∧
      (∀ i, ‖c i‖ + √δ < ρ) ∧ ∀ q ∈ K, ‖q‖ < ρ := by
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    refine (eventually_gt_nhds hρ₀).and ((eventually_gt_nhds one_pos).and
      (((continuous_pow 2).continuousAt.eventually (eventually_ge_nhds ?_)).and
        ((eventually_all.2 fun i => eventually_gt_nhds (hδ1 i)).and ?_)))
    · linarith
    · refine hK.eventually_forall_of_forall_eventually fun q hq => ?_
      have hq1 : ‖q‖ < 1 := by
        have h := hKo hq none
        simp only [hollowFun, sub_neg] at h
        exact (sq_lt_one_iff₀ (norm_nonneg _)).1 h
      exact continuousAt_snd.norm.eventually_lt continuousAt_fst hq1
  obtain ⟨ρ, ⟨hρ0, hρpos, hργ, hρδ, hρK⟩, hρ1 : ρ < 1⟩ := (hev.and self_mem_nhdsWithin).exists
  -- the width of the bend
  obtain ⟨c₂, hc₂, hc₂le⟩ : ∃ c₂ > 0, ∀ i (q : E4), ‖secondCoord q - c i‖ ^ 2 ≤ δ →
      c₂ ≤ ρ ^ 2 - ‖secondCoord q‖ ^ 2 := by
    obtain ⟨c₂, hc₂, hle⟩ : ∃ c₂ > 0, ∀ i, c₂ ≤ ρ ^ 2 - (‖c i‖ + √δ) ^ 2 := by
      rcases isEmpty_or_nonempty (Fin k) with hk | hk
      · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
      · obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => ρ ^ 2 - (‖c i‖ + √δ) ^ 2
        exact ⟨_, sub_pos.2 (pow_lt_pow_left₀ (hρδ i₀) (by positivity) two_ne_zero), hi₀⟩
    refine ⟨c₂, hc₂, fun i q hq => (hle i).trans (sub_le_sub_left (pow_le_pow_left₀
      (norm_nonneg _) ?_ 2) _)⟩
    linarith [norm_le_norm_add_norm_sub' (secondCoord q) (c i), Real.le_sqrt_of_sq_le hq]
  have hev' : ∀ᶠ ν in 𝓝[>] (ε ^ 2), ν < ν₀ ∧ ν < δ ∧ (∀ i, ν - ε ^ 2 ≤ γ' i) ∧
      (∀ q ∈ K, ∀ i, ν < ‖secondCoord q - c i‖ ^ 2) ∧
      ∀ i, (ν - ε ^ 2) ^ 2 * (B + 2 * B / γ + 1) < c₂ * m' i := by
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    have h0 : Tendsto (fun ν : ℝ => ν - ε ^ 2) (𝓝 (ε ^ 2)) (𝓝 0) :=
      sub_self (ε ^ 2) ▸ (continuous_sub_right (ε ^ 2)).tendsto (ε ^ 2)
    refine (eventually_lt_nhds hν₀).and ((eventually_lt_nhds hδ).and
      ((eventually_all.2 fun i => h0.eventually (eventually_le_nhds (hγ' i))).and
        (Eventually.and ?_ (eventually_all.2 fun i => ?_))))
    · refine hK.eventually_forall_of_forall_eventually fun q hq => eventually_all.2 fun i => ?_
      refine continuousAt_fst.eventually_lt
        ((((Kirby.continuous_secondCoord.comp continuous_snd).sub continuous_const).norm.pow
          2).continuousAt) ?_
      have h := hKo hq (some i)
      simp only [hollowFun, sub_neg] at h
      exact h
    · have := (h0.pow 2).mul_const (B + 2 * B / γ + 1)
      rw [zero_pow two_ne_zero, zero_mul] at this
      exact this.eventually (eventually_lt_nhds (mul_pos hc₂ (hm' i)))
  obtain ⟨ν, ⟨hνν₀, hνδ, hνγ, hνK, hνB⟩, hνε : ε ^ 2 < ν⟩ := (hev'.and self_mem_nhdsWithin).exists
  set μ := (ε ^ 2 + ν) / 2
  have hcut : IsCutData c ε μ ν ρ := by
    refine ⟨hε, by simp only [μ]; linarith, by simp only [μ]; linarith, hρ1, hρpos,
      fun i => ?_, fun i j hij => ?_⟩
    · linarith [hρδ i, Real.sqrt_le_sqrt hνδ.le]
    · linarith [hδ2 i j hij, Real.sqrt_le_sqrt hνδ.le]
  refine ⟨μ, ν, ρ, hcut, hρ0, hνν₀, fun q hq => ?_, fun q hq => ?_⟩
  · rw [IsCutData.cutFun_eq_of_forall fun i => (hνK q hq i).le]
    nlinarith [hρK q hq, norm_nonneg q]
  obtain ⟨hqρ, hqμ⟩ := hcut.norm_le_of_le hq.le
  have hqH : q ∈ hollowBall (range c) ε :=
    (mem_hollowBall_iff hε).2 fun a => by
      have h := hcut.setOf_le_subset (show q ∈ {p | cutFun c μ ν ρ p ≤ 0} from hq.le)
      rcases a with _ | i
      · simp only [hollowFun, sub_nonpos]
        exact (sq_le_one_iff₀ (norm_nonneg _)).2 h.1.le
      · simp only [hollowFun, sub_nonpos]
        exact pow_le_pow_left₀ hε.le (h.2 i).le 2
  have hR0 : 1 - γ ≤ ‖q‖ ^ 2 → m₀ ≤ fderiv ℝ (hollowFun c ε none) q (ξ q) := fun h1 => by
    refine hnone q hqH ?_
    simp only [hollowFun]
    rw [abs_of_nonpos (by nlinarith [hqH.1, norm_nonneg q])]
    linarith
  rw [fderiv_cutFun (ε := ε)]
  by_cases hi : ∃ i, ‖secondCoord q - c i‖ ^ 2 < ν
  · obtain ⟨i, hi⟩ := hi
    rw [Finset.sum_eq_single i (fun j _ hj => hcut.bump_eq_zero_of_ne hi.le hj) (by simp),
      Finset.sum_eq_single i (fun j _ hj => by rw [hcut.bump_eq_zero_of_ne hi.le hj]; ring)
        (by simp)]
    rw [hcut.cutFun_eq hi.le] at hq
    set q₂ := ‖secondCoord q - c i‖ ^ 2
    set g := bump μ ν q₂
    have hg : 0 ≤ g := HollowCut.bump_nonneg
    have hg1 : g ≤ 1 := HollowCut.bump_le_one hcut.lt (hqμ i)
    have hc2 := hc₂le i q (hi.le.trans hνδ.le)
    have hRi : m' i ≤ fderiv ℝ (hollowFun c ε (some i)) q (ξ q) := by
      refine hsome i q hqH ?_
      simp only [hollowFun]
      rw [abs_of_nonpos (by linarith [hqμ i, hcut.sq_lt])]
      linarith [hνγ i]
    obtain ⟨hB0, hB1⟩ := hB q hqH
    have hBp : 0 ≤ B := (abs_nonneg _).trans hB0
    -- the bend outweighs the rest
    have hC : 0 ≤ B + 2 * B / γ + 1 := by positivity
    have h1 : 0 < ν - q₂ := sub_pos.2 hi
    have h3 : (B + 2 * B / γ + 1) * (ν - q₂) ^ 2 ≤ c₂ * m' i := by
      refine le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ h1.le (show ν - q₂ ≤ ν - ε ^ 2 by linarith [hqμ i, hcut.sq_lt]) 2) hC) ?_
      linarith [hνB i]
    have h4 : B + 2 * B / γ + 1 ≤
        (ρ ^ 2 - ‖secondCoord q‖ ^ 2) * fderiv ℝ (hollowFun c ε (some i)) q (ξ q) /
          (ν - q₂) ^ 2 := by
      rw [le_div_iff₀ (pow_pos h1 2)]
      exact h3.trans (mul_le_mul hc2 hRi (hm' i).le (hc₂.le.trans hc2))
    have hbig := mul_le_mul_of_nonneg_left h4 hg
    have hAD : g * ((ρ ^ 2 - ‖secondCoord q‖ ^ 2) *
          fderiv ℝ (hollowFun c ε (some i)) q (ξ q) / (ν - q₂) ^ 2) =
        (ρ ^ 2 - ‖secondCoord q‖ ^ 2) *
          ((ν - q₂)⁻¹ ^ 2 * g * fderiv ℝ (hollowFun c ε (some i)) q (ξ q)) := by
      rw [div_eq_mul_inv, inv_pow]; ring
    rw [hAD] at hbig
    have hgB : 2 * ⟪secondCoord q, secondCoord (ξ q)⟫ * g ≤ B * g :=
      mul_le_mul_of_nonneg_right (abs_le.1 hB1).2 hg
    have hexp : g * (B + 2 * B / γ + 1) = B * g + g * (2 * B / γ) + g := by ring
    have hpos' : 0 ≤ g * (2 * B / γ) := mul_nonneg hg (by positivity)
    by_cases h5 : 1 - γ ≤ ‖q‖ ^ 2
    · linarith [hR0 h5]
    · have h2 : (ρ ^ 2 - ‖secondCoord q‖ ^ 2) * g = ρ ^ 2 - ‖q‖ ^ 2 := by
        rw [Kirby.DottedCircle.norm_sq_eq]; linarith
      have hle1 : ρ ^ 2 - ‖secondCoord q‖ ^ 2 ≤ 1 := by
        linarith [sq_nonneg ‖secondCoord q‖, (sq_le_one_iff₀ hρpos.le).2 hρ1.le]
      have h6 : γ / 2 < g := by linarith [mul_le_of_le_one_left hg hle1, not_le.1 h5]
      have h7 : B ≤ g * (2 * B / γ) := by
        rw [← mul_div_assoc, le_div_iff₀ hγ]
        linarith [mul_le_mul_of_nonneg_left h6.le hBp]
      linarith [(abs_le.1 hB0).1]
  · have hall : ∀ i, ν ≤ ‖secondCoord q - c i‖ ^ 2 := fun i => not_lt.1 fun h => hi ⟨i, h⟩
    simp only [HollowCut.bump_eq_zero (hall _), mul_zero, zero_mul, Finset.sum_const_zero,
      sub_zero, add_zero]
    rw [IsCutData.cutFun_eq_of_forall hall] at hq
    exact hm₀.trans_le (hR0 (by linarith))

end HandleCalculus.HollowModel

end
