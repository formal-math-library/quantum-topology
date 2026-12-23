/-
A diffeomorphism of a band that exchanges the core and the graph of a small wave over it.
-/
import Canon.Lemmas.FloerAnalysis.SURG.BandShift
import Canon.Lemmas.HeegaardFloer.SmallTranslateTriple.BandPush

/-!
# The exchange in a band

Half a turn along a band followed by a push by a wave carries the core to the graph of the wave
and the graph to the core, as a wave changes its sign by half a turn.  Cut off near the edges this
is an orientation preserving diffeomorphism of the surface that fixes every point off the band
and exchanges the two crossings of the core and the graph.

## Main results

* `FloerTheory.AbsoluteGrading.det_mfderiv_bandShift_pos`: twists in bands keep the orientation.
* `FloerTheory.AbsoluteGrading.exists_bandSwap`: the exchange.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter FloerAnalysis FloerAnalysis.SmallTranslate
open FloerAnalysis.Isotopy (IsBand IsBandFamily bandDeriv wave)
open FloerAnalysis.Surgery (IsShift bandShift)

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {G : ℝ × ℝ → S}

/-- **A twist in a band keeps the orientation.** -/
theorem det_mfderiv_bandShift_pos (hG : IsBand G) {δ : ℝ} {h : ℝ → ℝ} (hh : IsShift δ h) (x : S) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (bandShift G h) x : ℂ →L[ℝ] ℂ).det := by
  by_cases hx : x ∈ G '' (univ ×ˢ Icc (-δ) δ)
  · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hx
    have hp1 : |p.2| < 1 := (abs_le.2 hp).trans_lt hh.lt_one
    set q : ℝ × ℝ := (p.1 + h p.2, p.2)
    set A : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ +
      deriv h p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hA : HasFDerivAt (fun r : ℝ × ℝ => (r.1 + h r.2, r.2)) A p :=
      (hasFDerivAt_fst.add <| ((hh.contDiff.differentiable (by simp)) p.2).hasDerivAt
        |>.comp_hasFDerivAt p hasFDerivAt_snd).prodMk hasFDerivAt_snd
    have hev : bandShift G h ∘ G =ᶠ[𝓝 p] G ∘ fun r : ℝ × ℝ => (r.1 + h r.2, r.2) := by
      filter_upwards [(isOpen_lt continuous_snd.abs continuous_const).mem_nhds hp1] with r hr
      exact hG.bandShift_apply h hr
    have hc := mfderiv_comp p ((hG.contMDiff_bandShift hh).mdifferentiableAt (by simp))
      (hG.contMDiff.mdifferentiableAt (x := p) (by simp))
    rw [hev.mfderiv_eq, mfderiv_comp p (hG.contMDiff.mdifferentiableAt (by simp))
      hA.hasMFDerivAt.mdifferentiableAt, hA.hasMFDerivAt.mfderiv] at hc
    set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (bandShift G h) (G p)
    have happ : ∀ w : ℝ × ℝ, L (bandDeriv G p w) = bandDeriv G q (A w) := fun w =>
      (DFunLike.congr_fun hc w).symm
    show 0 < L.det
    have harea := congrArg₂ signedArea (happ (1, 0)) (happ (0, 1))
    rw [signedArea_map_eq_det, Isotopy.signedArea_map (bandDeriv G q) (A (1, 0)) (A (0, 1))]
      at harea
    have hAd : (A (1, 0)).1 * (A (0, 1)).2 - (A (1, 0)).2 * (A (0, 1)).1 = 1 := by simp [A]
    rw [hAd, one_mul] at harea
    rcases Surgery.forall_pos_or_forall_neg hG with h' | h'
    · exact (pos_iff_pos_of_mul_pos (by rw [harea]; exact h' q hp1)).2 (h' p hp1)
    · by_contra hle
      have h1 := mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hle) (h' p hp1).le
      rw [harea] at h1
      exact absurd h1 (not_le.2 (h' q hp1))
  · have hev : bandShift G h =ᶠ[𝓝 x] id := by
      filter_upwards [hG.isClosed_image_middle.isOpen_compl.mem_nhds hx] with y hy
      exact hG.bandShift_eq_self hh fun p hp hpy =>
        hy ⟨p, ⟨mem_univ _, abs_le.1 hp.le⟩, hpy⟩
    rw [hev.mfderiv_eq, mfderiv_id]
    show 0 < (ContinuousLinearMap.id ℝ ℂ).det
    simp [ContinuousLinearMap.det]

/-- A composite of maps with positive determinants has one. -/
theorem det_comp_pos {A B : ℂ →L[ℝ] ℂ} (hA : 0 < A.det) (hB : 0 < B.det) :
    0 < (A.comp B).det := by
  simpa [ContinuousLinearMap.det, LinearMap.det_comp] using mul_pos hA hB

/-- The cutoff that is one up to the height `1/4` and zero from `1/2` on. -/
def swapCutoff : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- It is one on the middle. -/
theorem swapCutoff_eq_one {t : ℝ} (ht : |t| ≤ 1 / 4) : swapCutoff t = 1 :=
  swapCutoff.one_of_mem_closedBall (by simpa [swapCutoff, Real.dist_eq] using ht)

/-- It is zero outside. -/
theorem swapCutoff_eq_zero {t : ℝ} (ht : 1 / 2 ≤ |t|) : swapCutoff t = 0 :=
  swapCutoff.zero_of_le_dist (by simpa [swapCutoff, Real.dist_eq] using ht)

/-- Pushes along the fibres add any periodic height to the points that stay in the middle. -/
theorem exists_addHeight (hG : IsBand G) {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hp : Periodic u (2 * π)) :
    ∃ e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) ∧
      (∀ x, (∀ p : ℝ × ℝ, |p.2| < 1 → G p ≠ x) → e x = x) ∧
      ∀ s t, |t| ≤ 1 / 4 → |t + u s| ≤ 1 / 4 → e (G (s, t)) = G (s, t + u s) := by
  obtain ⟨M, hM⟩ :=
    (swapCutoff.contDiff (n := ⊤) |>.continuous_deriv (by simp)).bounded_above_of_compact_support
      swapCutoff.hasCompactSupport.deriv
  obtain ⟨U, hU⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
    hu.continuous.continuousOn
  have hU' : ∀ s, |u s| ≤ U := fun s => by
    obtain ⟨y, hy, e⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos s
    exact e ▸ hU y (Ico_subset_Icc_self hy)
  obtain ⟨N, hN⟩ := exists_nat_gt (U * M)
  have hN' : (0 : ℝ) < N + 1 := by positivity
  set f : ℝ × ℝ → ℝ := fun p => p.2 + u p.1 / (N + 1) * swapCutoff p.2
  have hf : IsPush (1 / 2) f := by
    refine ⟨by norm_num, contDiff_snd.add (((hu.comp contDiff_fst).div_const _).mul
      (swapCutoff.contDiff.comp contDiff_snd)), fun s t => by simp [f, hp s],
      fun s t ht => by simp [f, swapCutoff_eq_zero ht], fun s t => ?_⟩
    have hd : HasDerivAt (fun r => f (s, r)) (1 + u s / (N + 1) * deriv swapCutoff t) t :=
      (hasDerivAt_id' t).add (g := fun r => u s / (N + 1) * swapCutoff r) <|
        (((swapCutoff.contDiff (n := ⊤)).differentiable (by simp)) t).hasDerivAt.const_mul _
    rw [hd.deriv]
    have h1 : |u s / (N + 1) * deriv swapCutoff t| < 1 := by
      rw [abs_mul, abs_div, abs_of_pos hN', div_mul_eq_mul_div, div_lt_one hN']
      have := mul_le_mul (hU' s) (hM t) (norm_nonneg _) ((abs_nonneg _).trans (hU' s))
      rw [Real.norm_eq_abs] at this
      linarith
    linarith [neg_lt_of_abs_lt h1]
  have hfam : IsBandFamily (∅ : Set S) fun _ : Unit => G :=
    ⟨fun _ => hG, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => notMem_empty _⟩
  obtain ⟨e, he, hfix, hdet⟩ := exists_pushDiffeomorph hfam hf
  have hone : ∀ s t, |t| ≤ 1 / 4 → e (G (s, t)) = G (s, t + u s / (N + 1)) := fun s t ht => by
    rw [he () (s, t) (ht.trans_lt (by norm_num))]
    simp [f, swapCutoff_eq_one ht]
  have key : ∀ k : ℕ, ∃ e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) ∧
      (∀ x, (∀ p : ℝ × ℝ, |p.2| < 1 → G p ≠ x) → e x = x) ∧
      ∀ s t, k ≤ N + 1 → |t| ≤ 1 / 4 → |t + u s| ≤ 1 / 4 →
        e (G (s, t)) = G (s, t + k * (u s / (N + 1))) := by
    intro k
    induction k with
    | zero =>
      refine ⟨Diffeomorph.refl _ _ _, fun x => ?_, fun x _ => rfl, fun s t _ _ _ => by simp⟩
      rw [Diffeomorph.coe_refl, mfderiv_id]
      show 0 < (ContinuousLinearMap.id ℝ ℂ).det
      simp [ContinuousLinearMap.det]
    | succ k ih =>
      obtain ⟨e', hdet', hfix', he'⟩ := ih
      refine ⟨e'.trans e, fun x => ?_, fun x hx => ?_, fun s t hk ht ht' => ?_⟩
      · rw [Diffeomorph.coe_trans,
          mfderiv_comp x (e.mdifferentiable (by simp) _) (e'.mdifferentiable (by simp) _)]
        exact det_comp_pos (hdet _) (hdet' x)
      · rw [Diffeomorph.coe_trans, comp_apply, hfix' x hx, hfix x fun _ => hx]
      · rw [Diffeomorph.coe_trans, comp_apply, he' s t (by omega) ht ht', hone s _ ?_]
        · congr 2
          push_cast
          ring
        have hc : (0 : ℝ) ≤ k / (N + 1) ∧ (k : ℝ) / (N + 1) ≤ 1 :=
          ⟨by positivity, (div_le_one hN').2 (by exact_mod_cast (by omega : k ≤ N + 1))⟩
        rw [show (k : ℝ) * (u s / (N + 1)) = k / (N + 1) * u s by ring]
        rcases abs_le.1 ht with ⟨h1, h2⟩
        rcases abs_le.1 ht' with ⟨h3, h4⟩
        exact abs_le.2 ⟨by nlinarith [hc.1, hc.2], by nlinarith [hc.1, hc.2]⟩
  obtain ⟨e₁, hdet₁, hfix₁, he₁⟩ := key (N + 1)
  refine ⟨e₁, hdet₁, hfix₁, fun s t ht ht' => ?_⟩
  rw [he₁ s t le_rfl ht ht']
  congr 2
  push_cast
  field_simp

/-- A wave changes its sign by half a turn. -/
theorem wave_add_pi (v : ℝ × ℝ) (s : ℝ) : wave v (s + π) = -wave v s := by
  simp [wave, Real.sin_add_pi, Real.cos_add_pi]
  ring

/-- **The exchange.**  For a small wave some orientation preserving diffeomorphism that fixes the
points off the band carries the core to the graph and the graph to the core, by half a turn. -/
theorem exists_bandSwap (hG : IsBand G) {v : ℝ × ℝ} (hv : |v.1| + |v.2| ≤ 1 / 4) :
    ∃ e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) ∧
      (∀ x, (∀ p : ℝ × ℝ, |p.2| < 1 → G p ≠ x) → e x = x) ∧
      (∀ s, e (G (s, 0)) = G (s + π, wave v (s + π))) ∧
      ∀ s, e (G (s, wave v s)) = G (s + π, 0) := by
  have hh : IsShift (1 / 2) fun t => π * swapCutoff t :=
    ⟨by norm_num, contDiff_const.mul swapCutoff.contDiff,
      fun t ht => ⟨0, by simp [swapCutoff_eq_zero ht]⟩⟩
  obtain ⟨e, hdet, hfix, he⟩ :=
    exists_addHeight hG (Isotopy.contDiff_wave v) (Isotopy.periodic_wave v)
  have hw : ∀ s, |wave v s| ≤ 1 / 4 := fun s => (Isotopy.abs_wave_le v s).trans hv
  have hturn : ∀ s t, |t| ≤ 1 / 4 →
      bandShift G (fun t => π * swapCutoff t) (G (s, t)) = G (s + π, t) := fun s t ht => by
    rw [hG.bandShift_apply _ (p := (s, t)) (ht.trans_lt (by norm_num))]
    simp [swapCutoff_eq_one ht]
  refine ⟨(hG.shiftDiffeomorph hh).trans e, fun x => ?_, fun x hx => ?_, fun s => ?_, fun s => ?_⟩
  · rw [Diffeomorph.coe_trans, mfderiv_comp x (e.mdifferentiable (by simp) _)
      ((hG.shiftDiffeomorph hh).mdifferentiable (by simp) _)]
    exact det_comp_pos (hdet _) (det_mfderiv_bandShift_pos hG hh x)
  · show e (bandShift G (fun t => π * swapCutoff t) x) = x
    rw [Surgery.bandShift_of_notMem _ hx, hfix x hx]
  · show e (bandShift G (fun t => π * swapCutoff t) (G (s, 0))) = _
    rw [hturn s 0 (by norm_num), he _ 0 (by norm_num) (by simpa using hw _), zero_add]
  · show e (bandShift G (fun t => π * swapCutoff t) (G (s, wave v s))) = _
    rw [hturn s _ (hw s), he _ _ (hw s) (by simp [wave_add_pi]), wave_add_pi, add_neg_cancel]

end FloerTheory.AbsoluteGrading
