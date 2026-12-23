/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Knot.Morse
import Canon.Knot.SelfLinking
import Canon.Lemmas.Knot.FramedLinking
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Framings that are level at the critical points of the height

The push-offs of a framed Morse knot have the critical points of the knot if the framing is level
at them: its height component and the derivative of this component vanish there.  Every framing of
a Morse link can be turned into such a framing in an arbitrarily small neighbourhood of the
critical points, within its isotopy class; so the self-linking number does not change.

## Main results

* `Kontsevich.FramedLimit.exists_level_framing`: the level framing.
* `Kontsevich.FramedLimit.exists_level_framing_isSelfLinkingNumber`: for knots, with the
  self-linking number.
-/

open scoped ContDiff Topology Manifold
open Set Filter

noncomputable section

namespace Kontsevich.FramedLimit

/-- A field along a curve in space whose height is a Morse function can be deformed near the
critical points of the height, through fields that are nowhere tangent to the curve, into a field
that is horizontal near them. -/
theorem exists_level_field {γ v : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (hv : ContDiff ℝ ∞ v) (hγp : Function.Periodic γ (2 * Real.pi))
    (hvp : Function.Periodic v (2 * Real.pi)) (hγ0 : ∀ t, deriv γ t ≠ 0)
    (hvt : ∀ t (c : ℝ), v t ≠ c • deriv γ t)
    (hM : ∀ t, deriv γ t 2 = 0 → deriv (fun s => deriv γ s 2) t ≠ 0) {d : ℝ} (hd : 0 < d) :
    ∃ w : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ w ∧ Function.Periodic w (2 * Real.pi) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t (c : ℝ), (1 - u) • v t + u • w t ≠ c • deriv γ t) ∧
      (∀ t, deriv γ t 2 = 0 → ∀ᶠ s in 𝓝 t, w s 2 = 0) ∧
      ∀ t, (∀ y, deriv γ y 2 = 0 → d ≤ |t - y|) → w t = v t := by
  have hT : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  have hTp : Function.Periodic (deriv γ) (2 * Real.pi) := fun t => by
    have h := deriv_comp_add_const γ (2 * Real.pi) t
    rw [show (fun x => γ (x + 2 * Real.pi)) = γ from funext hγp] at h
    exact h.symm
  have hTi : ∀ i, ContDiff ℝ ∞ fun t => deriv γ t i := contDiff_euclidean.1 hT
  have hvi : ∀ i, ContDiff ℝ ∞ fun t => v t i := contDiff_euclidean.1 hv
  -- the horizontal normal and the component of the field in its direction
  obtain ⟨b, hb⟩ : ∃ b : ℝ → EuclideanSpace ℝ (Fin 3),
      b = fun t => !₂[deriv γ t 1, -deriv γ t 0, 0] := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ → ℝ, a = fun t => v t 0 * deriv γ t 1 - v t 1 * deriv γ t 0 := ⟨_, rfl⟩
  have hbc : ContDiff ℝ ∞ b := by
    rw [hb, contDiff_euclidean]
    intro i
    fin_cases i
    · exact hTi 1
    · exact (hTi 0).neg
    · exact contDiff_const
  have hac : ContDiff ℝ ∞ a := by
    rw [ha]
    exact ((hvi 0).mul (hTi 1)).sub ((hvi 1).mul (hTi 0))
  -- finitely many critical points in a period
  have hfin : {t ∈ Icc 0 (2 * Real.pi) | deriv γ t 2 = 0}.Finite := by
    by_contra hinf
    obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
      fun s hs => hs.1
    have hclosed : IsClosed {t ∈ Icc 0 (2 * Real.pi) | deriv γ t 2 = 0} :=
      isClosed_Icc.inter (isClosed_eq (hTi 2).continuous continuous_const)
    have hx0 := (hclosed.closure_subset (mem_closure_iff_clusterPt.2 hx.clusterPt)).2
    exact (accPt_iff_frequently_nhdsNE.1 hx).mono (fun s hs => hs.2)
      (((hTi 2).differentiable (by simp) x).hasDerivAt.eventually_ne (hM x hx0))
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧
      ∀ t ∈ {t ∈ Icc 0 (2 * Real.pi) | deriv γ t 2 = 0}, a t < 0 → a t < -κ := by
    have h : ∀ᶠ κ in 𝓝[>] (0 : ℝ),
        ∀ t ∈ {t ∈ Icc 0 (2 * Real.pi) | deriv γ t 2 = 0}, a t < 0 → a t < -κ := by
      refine (eventually_all_finite hfin).2 fun t _ => ?_
      by_cases h0 : a t < 0
      · filter_upwards [Ioo_mem_nhdsGT (neg_pos.2 h0)] with κ hκ _
        linarith [hκ.2]
      · exact Eventually.of_forall fun κ h1 => absurd h1 h0
    obtain ⟨κ, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨κ, h2, h1⟩
  -- the segment from the field to a multiple of the horizontal normal
  obtain ⟨E, hE⟩ : ∃ E : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      E = fun p => (1 - p.1) • v p.2 + (p.1 * (a p.2 + κ)) • b p.2 := ⟨_, rfl⟩
  have hEc : Continuous E := by
    rw [hE]
    exact ((continuous_const.sub continuous_fst).smul (hv.continuous.comp continuous_snd)).add
      ((continuous_fst.mul ((hac.continuous.comp continuous_snd).add continuous_const)).smul
        (hbc.continuous.comp continuous_snd))
  have hcrit : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 (2 * Real.pi), deriv γ t 2 = 0 →
      LinearIndependent ℝ ![deriv γ t, E (s, t)] := by
    intro s hs t ht h0
    refine (LinearIndependent.pair_iff' (hγ0 t)).2 fun c hc => ?_
    have hN : 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 := by
      by_contra hcon
      have h1 : deriv γ t 0 = 0 := by nlinarith [sq_nonneg (deriv γ t 0), sq_nonneg (deriv γ t 1)]
      have h2 : deriv γ t 1 = 0 := by nlinarith [sq_nonneg (deriv γ t 0), sq_nonneg (deriv γ t 1)]
      refine hγ0 t ?_
      ext i
      fin_cases i
      exacts [h1, h2, h0]
    have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hc
    have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hc
    simp only [hE, hb, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at e0 e1
    have key : (1 - s) * a t + s * ((a t + κ) * (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) = 0 := by
      rw [show (1 - s) * a t = (1 - s) * (v t 0 * deriv γ t 1 - v t 1 * deriv γ t 0) by rw [ha]]
      linear_combination (-(deriv γ t 1)) * e0 + deriv γ t 0 * e1
    have hs0 : s = 0 := by
      by_contra hs0
      have hs1 : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have hs2 : 0 ≤ 1 - s := by linarith [hs.2]
      rcases lt_or_ge (a t) 0 with h | h
      · have h1 := mul_neg_of_pos_of_neg hs1
          (mul_neg_of_neg_of_pos (show a t + κ < 0 by linarith [hκ t ⟨ht, h0⟩ h]) hN)
        linarith [mul_nonpos_of_nonneg_of_nonpos hs2 h.le]
      · have h1 := mul_pos hs1 (mul_pos (show 0 < a t + κ by linarith) hN)
        linarith [mul_nonneg hs2 h]
    refine hvt t c ?_
    rw [hc, hE, hs0]
    simp
  -- the size of the neighbourhoods of the critical points
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, 0 < η ∧ ∀ t, |deriv γ t 2| < η →
      (∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![deriv γ t, E (s, t)]) ∧
        ¬ ∀ y, deriv γ y 2 = 0 → d ≤ |t - y| := by
    have hLI : IsOpen {p : ℝ × ℝ | LinearIndependent ℝ ![deriv γ p.2, E p]} :=
      isOpen_setOfPred_linearIndependent.preimage (f := fun p : ℝ × ℝ => ![deriv γ p.2, E p])
        (continuous_pi fun i => by
          fin_cases i
          exacts [hT.continuous.comp continuous_snd, hEc])
    obtain ⟨η₁, h1, hη₁⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := 0) (b := 2 * Real.pi))).diff hLI |>.exists_forall_le'
        (f := fun p => |deriv γ p.2 2|) (a := 0)
        ((hTi 2).continuous.comp continuous_snd).abs.continuousOn
        fun p hp => abs_pos.2 fun h0 => hp.2 (hcrit _ hp.1.1 _ hp.1.2 h0)
    have hfar : IsClosed {t | ∀ y, deriv γ y 2 = 0 → d ≤ |t - y|} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun y => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_id.sub continuous_const).abs
    obtain ⟨η₂, h2, hη₂⟩ := ((isCompact_Icc (a := 0) (b := 2 * Real.pi)).inter_right
      hfar).exists_forall_le' (f := fun t => |deriv γ t 2|) (a := 0)
        (hTi 2).continuous.abs.continuousOn fun t ht => abs_pos.2 fun h0 => by
          have := ht.2 t h0
          rw [sub_self, abs_zero] at this
          exact this.not_gt hd
    have hper : Function.Periodic (fun t => (deriv γ t, v t,
        ∀ y, deriv γ y 2 = 0 → d ≤ |t - y|)) (2 * Real.pi) := fun t => by
      refine Prod.ext (hTp t) (Prod.ext (hvp t) (propext ⟨fun h y hy => ?_, fun h y hy => ?_⟩))
      · have := h (y + 2 * Real.pi) (by rw [hTp y, hy])
        rwa [add_sub_add_right_eq_sub] at this
      · have := h (y - 2 * Real.pi) (by rw [hTp.sub_eq y, hy])
        rwa [sub_sub_eq_add_sub] at this
    refine ⟨min η₁ η₂, lt_min h1 h2, fun t ht => ?_⟩
    obtain ⟨y, hy, hty⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos t
    simp only [Prod.mk.injEq] at hty
    obtain ⟨e1, e2, e3⟩ := hty
    have hE' : ∀ s, E (s, t) = E (s, y) := fun s => by simp only [hE, ha, hb, e1, e2]
    rw [e1] at ht
    rw [e3]
    refine ⟨fun s hs => ?_, fun hfar => ?_⟩
    · rw [hE', e1]
      by_contra hcon
      exact (hη₁ (s, y) ⟨⟨hs, Ico_subset_Icc_self hy⟩, hcon⟩).not_gt
        (ht.trans_le (min_le_left _ _))
    · exact (hη₂ y ⟨Ico_subset_Icc_self hy, hfar⟩).not_gt (ht.trans_le (min_le_right _ _))
  -- the new field
  let β : ContDiffBump (0 : ℝ) := ⟨η / 2, η, half_pos hη0, half_lt_self hη0⟩
  have hχ : ContDiff ℝ ∞ fun t => β (deriv γ t 2) := β.contDiff.comp (hTi 2)
  have hχ0 : ∀ t, η ≤ |deriv γ t 2| → β (deriv γ t 2) = 0 := fun t ht =>
    β.zero_of_le_dist (by simpa [Real.dist_eq] using ht)
  refine ⟨fun t => E (β (deriv γ t 2), t), ?_, fun t => ?_, fun u hu t c => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · rw [hE]
    exact ((contDiff_const.sub hχ).smul hv).add ((hχ.mul (hac.add contDiff_const)).smul hbc)
  · simp only [hE, ha, hb, hTp t, hvp t]
  · have hseg : (1 - u) • v t + u • E (β (deriv γ t 2), t) = E (u * β (deriv γ t 2), t) := by
      simp only [hE]
      module
    rw [hseg]
    by_cases h0 : |deriv γ t 2| < η
    · exact fun h => (LinearIndependent.pair_iff' (hγ0 t)).1 ((hη t h0).1 _
        ⟨mul_nonneg hu.1 β.nonneg, mul_le_one₀ hu.2 β.nonneg β.le_one⟩) c h.symm
    · rw [hχ0 t (not_lt.1 h0), mul_zero, hE]
      simpa using hvt t c
  · have hnear : ∀ᶠ s in 𝓝 t, |deriv γ s 2| < η / 2 :=
      (hTi 2).continuous.abs.continuousAt.eventually_lt continuousAt_const
        (by rw [ht, abs_zero]; exact half_pos hη0)
    filter_upwards [hnear] with s hs
    rw [β.one_of_mem_closedBall (by simpa [Real.dist_eq] using hs.le), hE]
    simp [hb]
  · show E (β (deriv γ t 2), t) = v t
    rw [hχ0 t (not_lt.1 fun h0 => (hη t h0).2 ht), hE]
    simp

/-- **Every framing of a Morse link can be made level at the critical points of the height**: a
field on the same link that agrees with the given one away from the critical points, is isotopic
to it, and whose height component vanishes to first order at the critical points. -/
theorem exists_level_framing {n : ℕ} (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n)
    (hM : K.toLink.IsMorse) {d : ℝ} (hd : 0 < d) :
    ∃ K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n,
      K'.toLink = K.toLink ∧ K.IsotopicB K' ∧
      (∀ i x, deriv (K.toLink.height i) x = 0 →
        K'.framing i x 2 = 0 ∧ deriv (fun y => K'.framing i y 2) x = 0) ∧
      ∀ i x, (∀ y, deriv (K.toLink.height i) y = 0 → d ≤ |x - y|) →
        K'.framing i x = K.framing i x := by
  have hh : ∀ i t, deriv (K.toLink.height i) t = deriv (K.toFun i) t 2 := fun i t =>
    ((EuclideanSpace.proj (2 : Fin 3) : _ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      (((K.toLink.contDiff i).differentiable (by simp)) t).hasDerivAt).deriv
  choose w hw hwp hseg hlevel hfar using fun i =>
    exists_level_field (K.toLink.contDiff i) (K.contDiff_framing i) (K.toLink.periodic i)
      (K.periodic_framing i) (K.toLink.deriv_ne_zero i) (K.not_tangent i)
      (fun t ht => by
        have h := hM i t ((hh i t).trans ht)
        rwa [show deriv (K.toLink.height i) = fun s => deriv (K.toFun i) s 2 from
          funext (hh i)] at h) hd
  have hnt : ∀ i t (c : ℝ), w i t ≠ c • deriv (K.toLink i) t := fun i t c => by
    have h := hseg i 1 ⟨zero_le_one, le_rfl⟩ t c
    rwa [sub_self, zero_smul, zero_add, one_smul] at h
  refine ⟨.withFraming K.toLink w hw hwp hnt, rfl, K.isotopic_of_framing_segment _
    (fun _ _ => rfl) fun u hu i t c => hseg i u hu t c, fun i x hx => ?_, fun i x hx => ?_⟩
  · have h := hlevel i x ((hh i x).symm.trans hx)
    refine ⟨h.self_of_nhds, ?_⟩
    exact (EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) h).trans (deriv_const _ _)
  · exact hfar i x fun y hy => hx y ((hh i y).trans hy)

/-- **Every framed Morse knot has a level framing with its own self-linking number.** -/
theorem exists_level_framing_isSelfLinkingNumber
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (hM : K.toLink.IsMorse) {w : ℤ}
    (hw : K.IsSelfLinkingNumber w) {d : ℝ} (hd : 0 < d) :
    ∃ K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
      K'.toLink = K.toLink ∧ K.IsotopicB K' ∧ K'.IsSelfLinkingNumber w ∧
      (∀ x, deriv (K.toLink.height 0) x = 0 →
        K'.framing 0 x 2 = 0 ∧ deriv (fun y => K'.framing 0 y 2) x = 0) ∧
      ∀ x, (∀ y, deriv (K.toLink.height 0) y = 0 → d ≤ |x - y|) →
        K'.framing 0 x = K.framing 0 x := by
  obtain ⟨K', h1, h2, h3, h4⟩ := exists_level_framing K hM hd
  refine ⟨K', h1, h2, ?_, h3 0, h4 0⟩
  obtain ⟨ε₁, hε₁, e1⟩ := h2.exists_pos_forall_linkingIntegral_pushoff_eq
  obtain ⟨ε₂, hε₂, e2⟩ := hw
  refine K'.exists_pos_forall_link_pushoff 0 (lt_min hε₁ hε₂) fun ε h0 hle => ?_
  obtain ⟨P, hP0, hP1, hP⟩ := e2 ε h0 (hle.trans (min_le_right _ _))
  rw [← e1 ε h0 (hle.trans (min_le_left _ _)) 0]
  have := P.linkingIntegral_eq_four_pi_mul_linkingNumber (i := 0) (j := 1) (by decide)
  rwa [hP0, hP1, hP] at this

end Kontsevich.FramedLimit
