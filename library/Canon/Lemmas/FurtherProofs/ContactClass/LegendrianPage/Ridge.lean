/-
A sum of peaks with positive real part along a Legendrian graph.
-/
import Canon.Lemmas.ContactOpenBook.Section
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Ridges

The phases of two peaks centred at nearby points of a Legendrian arc agree along the arc up to third
order in the distance.  So a sum of peaks over a net of a Legendrian graph has a positive real part
along the graph, when a stronger peak stands at the vertex and no other one near it.

## Main results

* `FurtherProofs.ContactClass.exists_ridge`: the sum of peaks.
-/

open scoped ContDiff Topology
open Set Metric Filter ContactOpenBook ContactOpenBook.Ambient

noncomputable section

namespace FurtherProofs.ContactClass

variable {N : ℕ} {A : Ambient N} {C δ : ℝ}

/-- The real part of a peak. -/
theorem re_peak (k ℓ : ℝ) (p y : Space N) : (A.peak k ℓ p y).re =
    Real.exp (-(k * A.weight p y)) * Real.cos (k * A.phase p y) *
      cutoff (k * ‖y - p‖ ^ 2 / ℓ ^ 2) := by
  rw [peak, Complex.re_mul_ofReal, gaussian, Complex.exp_re]
  simp

/-- The weight is at most a multiple of the squared distance. -/
theorem weight_le (hB : A.Bounds C δ) {p : Space N} (hp : p ∈ A.carrier) (y : Space N) :
    A.weight p y ≤ 2 * C ^ 6 * ‖y - p‖ ^ 2 := by
  have hC := hB.one_le
  have h1 := pow_le_pow_left₀ (norm_nonneg _) ((A.zeta p).le_of_opNorm_le (hB.norm_zeta_le hp)
    (y - p)) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) ((A.tau p).le_of_opNorm_le (hB.norm_tau_le hp)
    (y - p)) 2
  rw [Real.norm_eq_abs, sq_abs] at h2
  have h3 : C ^ 4 ≤ C ^ 6 := pow_le_pow_right₀ hC (by norm_num)
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖y - p‖)
  rw [weight, div_le_iff₀ (by norm_num)]
  nlinarith [mul_nonneg (pow_nonneg (zero_le_one.trans hC) 6) (sq_nonneg ‖y - p‖)]

/-- The weight is at least a multiple of the squared distance. -/
theorem le_weight (hB : A.Bounds C δ) {p y : Space N} (hp : p ∈ A.carrier) (hy : y ∈ A.carrier)
    (h : ‖y - p‖ ≤ δ / 2) : ‖y - p‖ ^ 2 ≤ 144 * C ^ 2 * A.weight p y := by
  have h1 := hB.norm_sub_le_coord hp hy hp h (by simpa using (half_pos hB.pos).le)
  have h2 : max |A.tau p (y - p)| ‖A.zeta p (y - p)‖ ^ 2 ≤ 4 * A.weight p y := by
    rw [weight, mul_div_cancel₀ _ (by norm_num)]
    rcases max_choice |A.tau p (y - p)| ‖A.zeta p (y - p)‖ with h | h
    · rw [h, sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg ‖A.zeta p (y - p)‖)
    · rw [h]
      exact le_add_of_nonneg_right (sq_nonneg (A.tau p (y - p)))
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  rw [mul_pow]
  linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (6 * C))]

/-- Where the phase is small a peak has a nonnegative real part, and near the centre it has a lower
bound. -/
theorem re_peak_nonneg {k ℓ : ℝ} {p y : Space N} (h : |k * A.phase p y| ≤ 1) :
    0 ≤ (A.peak k ℓ p y).re ∧ (k * ‖y - p‖ ^ 2 ≤ ℓ ^ 2 →
      Real.exp (-(k * A.weight p y)) / 2 ≤ (A.peak k ℓ p y).re) := by
  have h1 : 1 / 2 ≤ Real.cos (k * A.phase p y) := by
    have h2 := Real.one_sub_sq_div_two_le_cos (x := k * A.phase p y)
    have h3 := (sq_le_one_iff_abs_le_one _).2 h
    linarith
  have h2 := Real.exp_pos (-(k * A.weight p y))
  rw [re_peak]
  refine ⟨mul_nonneg (mul_nonneg h2.le (by linarith)) (Real.smoothTransition.nonneg _),
    fun h3 => ?_⟩
  rw [cutoff_eq_one (div_le_one_of_le₀ h3 (sq_nonneg ℓ)), mul_one]
  nlinarith

/-- **Ridges.**  Let `G` be a compact set of points of the manifold whose phases agree to third
order, but for pairs that are as far from each other as from a vertex `w`.  Then a sum of peaks at
separated points of `G` has real part at least one on `G`, with coefficients that grow at most
exponentially with the radius. -/
theorem exists_ridge (hB : A.Bounds C δ) {G : Set (Space N)} (hG : IsCompact G)
    (hGA : G ⊆ A.carrier) {w : Space N} (hw : w ∈ G) {D : ℝ} (hD : 1 ≤ D)
    (hphase : ∀ p ∈ G, ∀ y ∈ G, |A.phase p y| ≤ D * ‖y - p‖ ^ 3 ∨
      ‖p - w‖ + ‖y - w‖ ≤ D * ‖y - p‖)
    (hphase' : ∀ y ∈ G, |A.phase w y| ≤ D * ‖y - w‖ ^ 3) :
    ∃ E, 1 ≤ E ∧ ∀ᶠ ℓ in atTop, ∀ᶠ k in atTop, ∃ (Q : Finset (Space N)) (c : Space N → ℂ × ℂ),
      ↑Q ⊆ G ∧ (∀ z ∈ Q, ∀ z' ∈ Q, z ≠ z' → 1 / √k ≤ ‖z - z'‖) ∧
      (∀ p ∈ Q, ‖c p‖ ≤ Real.exp (E * ℓ)) ∧ ∀ y ∈ G, 1 ≤ (A.sumTerms k ℓ Q c y).re := by
  classical
  have hC := hB.one_le
  have hC0 : 0 < C := by linarith
  have hδ := hB.pos
  set L := 4 * Real.exp (2 * C ^ 6) with hL
  have hL0 : 0 < L := by positivity
  set ε := 1 / (144 * C ^ 2 * D ^ 2) with hε
  have hε0 : 0 < ε := by positivity
  have hlim : Tendsto (fun ℓ : ℝ => L * (294 * C ^ 4) ^ 3 * (ℓ ^ (3 : ℝ) * Real.exp (-ε * ℓ))) atTop
      (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 ε hε0).const_mul
      (L * (294 * C ^ 4) ^ 3)
  refine ⟨2 * C ^ 6 + 4, by linarith [pow_nonneg hC0.le 6], ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (D ^ 2),
    hlim.eventually (ge_mem_nhds zero_lt_one)] with ℓ hℓ hℓD hℓe
  have hℓ0 : 0 < ℓ := zero_lt_two.trans_le hℓ
  replace hℓe : (294 * C ^ 4 * ℓ) ^ 3 * (L * Real.exp (-(ε * ℓ))) ≤ 1 := by
    refine le_trans (le_of_eq ?_) hℓe
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, neg_mul]
    ring
  have hDℓ : D ≤ √ℓ := Real.le_sqrt_of_sq_le hℓD
  have hℓ1 : 1 ≤ √ℓ := hD.trans hDℓ
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop (4 * ℓ / δ + 8 * D * ℓ ^ 3)] with k hk hk'
  have hk0 : 0 < k := by linarith
  have hs : 0 < √k := Real.sqrt_pos.2 hk0
  have hsk : √k * √k = k := Real.mul_self_sqrt hk0.le
  have p1 : 0 ≤ 4 * ℓ / δ := by positivity
  have p2 : 0 ≤ 8 * D * ℓ ^ 3 := by positivity
  have hsmall : 2 * ℓ / √k ≤ δ / 2 := by
    rw [div_le_iff₀ hs, div_mul_eq_mul_div, le_div_iff₀ two_pos, ← div_le_iff₀' hδ]
    calc 2 * ℓ * 2 / δ = 4 * ℓ / δ := by ring
      _ ≤ √k := (le_add_of_nonneg_right p2).trans hk'
  -- phases of third order are small within the radius of the cut-off
  have hcube : ∀ p y : Space N, |A.phase p y| ≤ D * ‖y - p‖ ^ 3 → ‖y - p‖ ≤ 2 * ℓ / √k →
      |k * A.phase p y| ≤ 1 := fun p y h1 h2 => by
    rw [abs_mul, abs_of_pos hk0]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 3
    calc k * |A.phase p y| ≤ k * (D * (2 * ℓ / √k) ^ 3) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h3 (zero_le_one.trans hD)))
              hk0.le
      _ = 8 * D * ℓ ^ 3 / √k := by
          rw [div_pow, show √k ^ 3 = √k * √k * √k by ring, hsk]
          field_simp
          ring
      _ ≤ 1 := (div_le_one hs).2 ((le_add_of_nonneg_left p1).trans hk')
  -- the net
  obtain ⟨P, hP, hPsep, hPcov⟩ := exists_net (K := G ∩ {y | √ℓ / √k ≤ ‖y - w‖})
    (hG.inter_right (isClosed_le continuous_const (by fun_prop))) (one_div_pos.2 hs)
  have hPw : ∀ p ∈ P, √ℓ / √k ≤ ‖p - w‖ := fun p hp => (hP hp).2
  have hsep : ∀ p ∈ P, 1 / √k ≤ ‖p - w‖ := fun p hp =>
    (div_le_div_of_nonneg_right hℓ1 hs.le).trans (hPw p hp)
  have hwP : w ∉ P := fun h => by
    have := hsep w h
    rw [sub_self, norm_zero] at this
    exact (one_div_pos.2 hs).not_ge this
  set Q := insert w P with hQ
  set W := Real.exp ((2 * C ^ 6 + 4) * ℓ) with hW
  let r : Space N → ℝ := fun p => if p = w then W else L
  have hQG : ↑Q ⊆ G := fun p hp => by
    rcases Finset.mem_insert.1 hp with h | h
    exacts [h ▸ hw, (hP h).1]
  have hQsep : ∀ z ∈ Q, ∀ z' ∈ Q, z ≠ z' → 1 / √k ≤ ‖z - z'‖ := fun z hz z' hz' hne => by
    rcases Finset.mem_insert.1 hz with h | h <;> rcases Finset.mem_insert.1 hz' with h' | h'
    · exact absurd (h.trans h'.symm) hne
    · rw [h, norm_sub_rev]
      exact hsep z' h'
    · rw [h']
      exact hsep z h
    · exact hPsep z h z' h' hne
  have hLW : L ≤ W := by
    have h1 : (4 : ℝ) ≤ Real.exp 4 := le_trans (by norm_num) (Real.add_one_le_exp (4 : ℝ))
    calc L ≤ Real.exp 4 * Real.exp (2 * C ^ 6) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (2 * C ^ 6 + 4) := by rw [← Real.exp_add, add_comm]
      _ ≤ W := Real.exp_le_exp.2 (le_mul_of_one_le_right (by positivity) (one_le_two.trans hℓ))
  have hr0 : ∀ p, 0 < r p := fun p => by
    simp only [r]
    split
    exacts [Real.exp_pos _, hL0]
  refine ⟨Q, fun p => ((r p : ℂ), 0), hQG, hQsep, fun p _ => ?_, fun y hy => ?_⟩
  · rw [Prod.norm_def, norm_zero, Complex.norm_real, Real.norm_of_nonneg (hr0 p).le,
      max_eq_left (hr0 p).le]
    simp only [r]
    split
    exacts [le_rfl, hLW]
  let f : Space N → ℝ := fun p => r p * (A.peak k ℓ p y).re
  have hf : (A.sumTerms k ℓ Q (fun p => ((r p : ℂ), 0)) y).re = ∑ p ∈ Q, f p := by
    simp [sumTerms, term, f]
  set b := L * Real.exp (-(ε * ℓ)) with hb
  have hb0 : 0 < b := by positivity
  set Q' := {p ∈ Q | ‖p - y‖ ≤ 2 * ℓ / √k} with hQ'
  have hQQ : ∑ p ∈ Q, f p = ∑ p ∈ Q', f p := by
    rw [hQ', Finset.sum_filter_of_ne fun p _ hne => ?_]
    by_contra! h
    refine hne ?_
    have h1 : 2 * ℓ < ‖y - p‖ * √k := by rwa [norm_sub_rev, div_lt_iff₀ hs] at h
    have h2 : 4 * ℓ ^ 2 ≤ k * ‖y - p‖ ^ 2 := by
      calc 4 * ℓ ^ 2 = (2 * ℓ) ^ 2 := by ring
        _ ≤ (‖y - p‖ * √k) ^ 2 := pow_le_pow_left₀ (mul_nonneg zero_le_two (zero_le_two.trans hℓ))
            h1.le 2
        _ = k * ‖y - p‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hk0.le]; exact mul_comm _ _
    have h3 : cutoff (k * ‖y - p‖ ^ 2 / ℓ ^ 2) = 0 :=
      cutoff_eq_zero ((le_div_iff₀ (by positivity)).2 h2)
    simp [f, re_peak, h3]
  have hcard : (Q'.card : ℝ) ≤ (294 * C ^ 4 * ℓ) ^ 3 := by
    refine (hB.card_filter_le hk0 (one_le_two.trans hℓ) one_le_two hsmall (hQG.trans hGA) hQsep
      (hGA hy)).trans (le_of_eq (by ring))
  -- every peak has a real part that is almost nonnegative
  have hlow : ∀ p ∈ Q', 0 ≤ f p + b := fun p hp => by
    obtain ⟨hpQ, hpy⟩ := Finset.mem_filter.1 hp
    rw [norm_sub_rev] at hpy
    have hgood : |A.phase p y| ≤ D * ‖y - p‖ ^ 3 → 0 ≤ f p + b := fun h =>
      add_nonneg (mul_nonneg (hr0 p).le (re_peak_nonneg (hcube p y h hpy)).1) hb0.le
    rcases Finset.mem_insert.1 hpQ with h | h
    · exact hgood (h ▸ hphase' y hy)
    rcases hphase p (hP h).1 y hy with h1 | h1
    · exact hgood h1
    have hpw : p ≠ w := fun e => hwP (e ▸ h)
    have h2 : √ℓ / √k ≤ D * ‖y - p‖ :=
        (le_add_of_le_of_nonneg (hPw p h) (norm_nonneg (y - w))).trans h1
    have h3 : ε * ℓ ≤ k * A.weight p y := by
      have h4 := le_weight hB (hGA (hP h).1) (hGA hy) (hpy.trans hsmall)
      have h5 := pow_le_pow_left₀ (by positivity) h2 2
      rw [div_pow, Real.sq_sqrt hℓ0.le, Real.sq_sqrt hk0.le, div_le_iff₀ hk0, mul_pow] at h5
      rw [hε, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ D ^ 2 * k by positivity)
      linarith
    have h4 : |(A.peak k ℓ p y).re| ≤ Real.exp (-(ε * ℓ)) := by
      rw [re_peak, abs_mul, abs_mul, Real.abs_exp,
        abs_of_nonneg (show 0 ≤ cutoff (k * ‖y - p‖ ^ 2 / ℓ ^ 2) from
          Real.smoothTransition.nonneg _)]
      calc _ ≤ Real.exp (-(k * A.weight p y)) * 1 * 1 := by
            gcongr
            exacts [Real.smoothTransition.nonneg _, Real.abs_cos_le_one _,
              Real.smoothTransition.le_one _]
        _ ≤ Real.exp (-(ε * ℓ)) := by
            rw [mul_one, mul_one]
            exact Real.exp_le_exp.2 (neg_le_neg h3)
    have h5 : f p = L * (A.peak k ℓ p y).re := by simp only [f, r, if_neg hpw]
    rw [h5, hb, ← mul_add]
    exact mul_nonneg hL0.le (neg_le_iff_add_nonneg.1 (abs_le.1 h4).1)
  -- one peak is strong
  have hmain : ∃ p ∈ Q', 2 ≤ f p := by
    rcases le_or_gt (√ℓ / √k) ‖y - w‖ with h | h
    · obtain ⟨p, hp, hyp⟩ := hPcov y ⟨hy, h⟩
      have hpw : p ≠ w := fun e => hwP (e ▸ hp)
      have hpy : ‖y - p‖ ≤ 2 * ℓ / √k :=
        hyp.le.trans (div_le_div_of_nonneg_right (by linarith) hs.le)
      have h1 : |A.phase p y| ≤ D * ‖y - p‖ ^ 3 := by
        refine (hphase p (hP hp).1 y hy).resolve_right fun h1 => ?_
        have h2 : D * ‖y - p‖ < √ℓ / √k := by
          calc D * ‖y - p‖ < D * (1 / √k) := mul_lt_mul_of_pos_left hyp (zero_lt_one.trans_le hD)
            _ ≤ √ℓ / √k := by
              rw [mul_one_div]
              exact div_le_div_of_nonneg_right hDℓ hs.le
        exact h1.not_gt (lt_add_of_nonneg_of_lt (norm_nonneg (p - w)) (h2.trans_le h))
      have h2 : k * ‖y - p‖ ^ 2 ≤ 1 := by
        refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hyp.le 2) hk0.le).trans
          (le_of_eq ?_)
        rw [div_pow, one_pow, Real.sq_sqrt hk0.le, mul_one_div_cancel hk0.ne']
      have h3 := (re_peak_nonneg (hcube p y h1 hpy)).2
        (h2.trans (one_le_pow₀ (one_le_two.trans hℓ : (1 : ℝ) ≤ ℓ)))
      have h4 : k * A.weight p y ≤ 2 * C ^ 6 := by
        have h5 := mul_le_mul_of_nonneg_left (weight_le hB (hGA (hP hp).1) y) hk0.le
        have h6 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * C ^ 6 by positivity)
        linarith
      refine ⟨p, Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hp, by rwa [norm_sub_rev]⟩, ?_⟩
      have h5 : f p = L * (A.peak k ℓ p y).re := by simp only [f, r, if_neg hpw]
      rw [h5]
      calc (2 : ℝ) = L * (Real.exp (-(2 * C ^ 6)) / 2) := by
            rw [hL, Real.exp_neg]
            field_simp
            norm_num
        _ ≤ L * (A.peak k ℓ p y).re := by
            refine mul_le_mul_of_nonneg_left (le_trans ?_ h3) hL0.le
            gcongr
    · have hyw : ‖y - w‖ ≤ ℓ / √k := h.le.trans (div_le_div_of_nonneg_right
        ((Real.sqrt_le_self_iff).2 (Or.inr (one_le_two.trans hℓ))) hs.le)
      have hyw' : ‖y - w‖ ≤ 2 * ℓ / √k :=
        hyw.trans (div_le_div_of_nonneg_right
            (le_mul_of_one_le_left (zero_le_two.trans hℓ) one_le_two) hs.le)
      have h2 : k * ‖y - w‖ ^ 2 ≤ ℓ := by
        refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h.le 2) hk0.le).trans
          (le_of_eq ?_)
        rw [div_pow, Real.sq_sqrt hk0.le, Real.sq_sqrt hℓ0.le]
        field_simp
      have h3 := (re_peak_nonneg (ℓ := ℓ) (hcube w y (hphase' y hy) hyw')).2
        (h2.trans (le_self_pow₀ (one_le_two.trans hℓ) two_ne_zero))
      have h4 : k * A.weight w y ≤ 2 * C ^ 6 * ℓ := by
        have h5 := mul_le_mul_of_nonneg_left (weight_le hB (hGA hw) y) hk0.le
        have h6 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * C ^ 6 by positivity)
        linarith
      refine ⟨w, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, by rwa [norm_sub_rev]⟩, ?_⟩
      have h5 : f w = W * (A.peak k ℓ w y).re := by simp only [f, r, if_true]
      rw [h5]
      calc (2 : ℝ) ≤ Real.exp (4 * ℓ) / 2 := by
            have := Real.add_one_le_exp (4 * ℓ)
            linarith
        _ = W * (Real.exp (-(2 * C ^ 6 * ℓ)) / 2) := by
            rw [hW, ← mul_div_assoc, ← Real.exp_add]
            congr 2
            ring
        _ ≤ W * (A.peak k ℓ w y).re := by
            refine mul_le_mul_of_nonneg_left (le_trans ?_ h3) (Real.exp_pos _).le
            gcongr
  obtain ⟨p, hp, hp2⟩ := hmain
  have h1 := Finset.single_le_sum hlow hp
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
  have h2 := mul_le_mul_of_nonneg_right hcard hb0.le
  rw [hf, hQQ]
  linarith

end FurtherProofs.ContactClass
