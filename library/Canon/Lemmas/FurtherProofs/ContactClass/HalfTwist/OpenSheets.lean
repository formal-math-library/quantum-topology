/-
A square root on the opened half plane.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.PageSheets
import Mathlib.Analysis.Convex.Contractible

/-!
# The sheets over the opened half plane

In a twist box with one half twist the page is a double cover of a half plane with one branch point.
Over the half plane opened along the slit from the edge to the branch point the cover is trivial:
there is a continuous square root of the function `D` of the sheets.  On the two sides of the slit
it takes opposite values.

## Main results

* `HalfTwist.IsTwist.exists_openSheets`: the square root.
-/

open Set Function Filter Topology

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

variable {ε θ t₁ : ℝ} {χ a : ℝ → ℝ}

/-- The square root of `1 + r exp (i (θ - t))` with positive real part. -/
def pageRoot (θ : ℝ) (p : ℝ × ℝ) : ℂ :=
  (1 + p.2 * Complex.exp ((θ - p.1) * Complex.I)) ^ (2 : ℂ)⁻¹

theorem pageRoot_sq (θ : ℝ) (p : ℝ × ℝ) :
    pageRoot θ p ^ 2 = 1 + p.2 * Complex.exp ((θ - p.1) * Complex.I) := by
  have := Complex.cpow_nat_inv_pow (1 + p.2 * Complex.exp ((θ - p.1) * Complex.I)) two_ne_zero
  rwa [Nat.cast_ofNat] at this

/-- The square is not on the negative half axis. -/
theorem mem_slitPlane {p : ℝ × ℝ} (h : |θ - p.1| < Real.pi) (h0 : 0 ≤ p.2) :
    1 + p.2 * Complex.exp ((θ - p.1) * Complex.I) ∈ Complex.slitPlane := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [← Complex.ofReal_sub, Complex.mem_slitPlane_iff, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_add]
  rcases h0.eq_or_lt with h3 | h3
  · left
    rw [← h3, zero_mul, add_zero]
    exact one_pos
  by_cases h4 : Real.sin (θ - p.1) = 0
  · left
    rw [(Real.sin_eq_zero_iff_of_lt_of_lt h1 h2).1 h4, Real.cos_zero]
    exact add_pos zero_lt_one (mul_pos h3 zero_lt_one)
  · exact Or.inr (mul_ne_zero h3.ne' h4)

theorem pageRoot_ne_zero {p : ℝ × ℝ} (h : |θ - p.1| < Real.pi) (h0 : 0 ≤ p.2) : pageRoot θ p ≠ 0 :=
  fun h1 => Complex.slitPlane_ne_zero (mem_slitPlane h h0) (by
    rw [← pageRoot_sq, h1, zero_pow two_ne_zero])

theorem continuousOn_pageRoot : ContinuousOn (pageRoot θ) {p | |θ - p.1| < Real.pi ∧ 0 ≤ p.2} :=
  ContinuousOn.cpow_const (by fun_prop) fun _ hp => mem_slitPlane hp.1 hp.2

theorem pageRoot_edge (θ t : ℝ) : pageRoot θ (t, 0) = 1 := by
  simp [pageRoot]

/-- **The sheets over the opened half plane.** -/
theorem IsTwist.exists_openSheets (h : IsTwist 1 ε χ a) (hε : 0 < ε) (hθ : |θ| + ε < Real.pi)
    (ht₁ : |t₁| < ε / 2) (hπ : t₁ + a t₁ = Real.pi + θ)
    (hu : ∀ t ∈ Ioo (-ε) ε,
      Complex.exp ((θ - t) * Complex.I) = -Complex.exp (a t * Complex.I) → t = t₁)
    {D : ℝ × ℝ → ℂ} (hD : Continuous D)
    (hfar : ∀ t r, ε / 2 ≤ |t| ∨ 14 ≤ |r| → D (t, r) = 1 + r * Complex.exp ((θ - t) * Complex.I))
    (hnear : ∀ t r, |r| ≤ 1 →
      D (t, r) = Complex.exp (a t * Complex.I) + r * Complex.exp ((θ - t) * Complex.I))
    (hzero : ∀ t r, D (t, r) = 0 →
      (r : ℂ) * Complex.exp ((θ - t) * Complex.I) = -Complex.exp (a t * Complex.I)) :
    ∃ S : ℝ × ℝ → ℂ, ContinuousOn S (Ioo (-ε) ε ×ˢ Ici 0) ∧
      (∀ p, 0 ≤ p.2 → S p ^ 2 = D (openPoint ε t₁ p)) ∧
      (∀ p ∈ Ioo (-ε) ε ×ˢ Ici (0 : ℝ), 7 * (ε / 8) ≤ |p.1| ∨ 14 ≤ p.2 → S p = pageRoot θ p) ∧
      ∀ u ∈ Icc (0 : ℝ) 1,
        S (t₁ - ε / 8 * u, 0) = Complex.exp (a t₁ / 2 * Complex.I) * Real.sqrt u ∧
        S (t₁ + ε / 8 * u, 0) = -(Complex.exp (a t₁ / 2 * Complex.I) * Real.sqrt u) := by
  have h8 : 0 < ε / 8 := by positivity
  obtain ⟨ht₁', ht₁''⟩ := abs_lt.1 ht₁
  have hone : Complex.exp ((θ - t₁) * Complex.I) = -Complex.exp (a t₁ * Complex.I) := by
    have h1 : (θ : ℂ) - t₁ = a t₁ - Real.pi := by
      have : θ - t₁ = a t₁ - Real.pi := by linarith
      exact_mod_cast this
    rw [h1, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
    ring
  -- the function on the plane
  let f : ℝ × ℝ → ℂ := fun p => D (openPoint ε t₁ (p.1, max p.2 0))
  have hf : Continuous f := hD.comp ((continuous_openPoint ε t₁).comp (by fun_prop))
  have hfp : ∀ p : ℝ × ℝ, 0 ≤ p.2 → f p = D (openPoint ε t₁ p) := fun p hp => by
    simp only [f, max_eq_left hp]
  have hf0 : ∀ p : ℝ × ℝ, |p.1| < ε → f p = 0 → p.1 = t₁ ∧ p.2 ≤ 0 := by
    intro p hp h0
    have hm : (0 : ℝ) ≤ (p.1, max p.2 0).2 := le_max_right _ _
    have hr : 0 ≤ (openPoint ε t₁ (p.1, max p.2 0)).2 := snd_slit_nonneg _
    have ht := (abs_fst_openPoint_lt hε ht₁ hm).2 hp
    have h1 := hzero (openPoint ε t₁ (p.1, max p.2 0)).1 (openPoint ε t₁ (p.1, max p.2 0)).2 h0
    have h2 : (openPoint ε t₁ (p.1, max p.2 0)).2 = 1 := by
      have := congrArg norm h1
      rwa [norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
        Real.norm_of_nonneg hr, ← Complex.ofReal_sub, Complex.norm_exp_ofReal_mul_I,
        mul_one] at this
    rw [h2, Complex.ofReal_one, one_mul] at h1
    have h3 := hu _ (abs_lt.1 ht) h1
    have h4 : openPoint ε t₁ (p.1, max p.2 0) = openPoint ε t₁ (t₁, 0) := by
      rw [openPoint_of_abs_le hε (by rw [sub_self, abs_zero]; exact h8.le)]
      exact Prod.ext h3 (by simp [h2])
    rcases eq_or_of_openPoint_eq hε hm le_rfl h4 with h5 | ⟨h5, -, h6, -⟩
    · obtain ⟨h6, h7⟩ := Prod.ext_iff.1 h5
      exact ⟨h6, (le_max_left _ _).trans_eq h7⟩
    · refine ⟨?_, (le_max_left _ _).trans_eq h5⟩
      dsimp only at h6
      linarith
  let U : Set (ℝ × ℝ) := Ioo (-ε) ε ×ˢ univ ∩ {p | p.1 ≠ t₁ ∨ 0 < p.2}
  have hUo : IsOpen U := (isOpen_Ioo.prod isOpen_univ).inter
    ((isOpen_ne_fun continuous_fst continuous_const).union
      (isOpen_lt continuous_const continuous_snd))
  have hU₁ : (t₁, (1 : ℝ)) ∈ U := ⟨⟨⟨(neg_le_neg (half_le_self hε.le)).trans_lt ht₁', ht₁''.trans_le
      (half_le_self hε.le)⟩, mem_univ _⟩,
      Or.inr one_pos⟩
  have hUs : IsSimplyConnected U := by
    have hstar : StarConvex ℝ (t₁, (1 : ℝ)) U := fun p hp b c hb hc hbc => by
      refine ⟨⟨(convex_Ioo (-ε) ε) hU₁.1.1 hp.1.1 hb hc hbc, mem_univ _⟩, ?_⟩
      show b * t₁ + c * p.1 ≠ t₁ ∨ 0 < b * 1 + c * p.2
      rcases hc.eq_or_lt with rfl | hc'
      · exact Or.inr (by linarith)
      rcases hp.2 with h1 | h1
      · refine Or.inl fun h2 => h1 (mul_left_cancel₀ hc'.ne' ?_)
        linear_combination h2 - t₁ * hbc
      · exact Or.inr (add_pos_of_nonneg_of_pos (mul_nonneg hb zero_le_one) (mul_pos hc' h1))
    have := StarConvex.contractibleSpace hstar ⟨_, hU₁⟩
    exact SimplyConnectedSpace.ofContractible U
  obtain ⟨S₀, hS₀, hsq⟩ := Complex.exists_continuousOn_pow_eq hUs hUo hf.continuousOn (by
    rintro ⟨p, hp, h0⟩
    obtain ⟨h1, h2⟩ := hf0 p (abs_lt.2 hp.1.1) h0
    rcases hp.2 with h3 | h3
    · exact h3 h1
    · exact h3.not_ge h2) two_ne_zero
  -- the sign is chosen far from the slit
  let W : Set (ℝ × ℝ) := Ioo (-ε) ε ×ˢ Ici (0 : ℝ) ∩ {p | 7 * (ε / 8) ≤ |p.1| ∨ 14 ≤ p.2}
  have hW : IsPreconnected W := by
    have h1 : W = (Ioc (-ε) (-(7 * (ε / 8))) ×ˢ Ici (0 : ℝ) ∪ Ioo (-ε) ε ×ˢ Ici 14) ∪
        Ico (7 * (ε / 8)) ε ×ˢ Ici 0 := by
      ext ⟨t, r⟩
      simp only [W, mem_inter_iff, mem_prod, mem_Ioo, mem_Ici, mem_ofPred_eq, le_abs', mem_union,
        mem_Ioc, mem_Ico]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, (h4 | h4) | h4⟩
        exacts [Or.inl (Or.inl ⟨⟨h1, h4⟩, h3⟩), Or.inr ⟨⟨h4, h2⟩, h3⟩,
          Or.inl (Or.inr ⟨⟨h1, h2⟩, h4⟩)]
      · rintro ((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨⟨⟨h1, by linarith⟩, h3⟩, Or.inl (Or.inl h2)⟩
        · exact ⟨⟨⟨h1, h2⟩, le_trans (by norm_num) h3⟩, Or.inr h3⟩
        · exact ⟨⟨⟨by linarith, h2⟩, h3⟩, Or.inl (Or.inr h1)⟩
    rw [h1]
    refine IsPreconnected.union (7 * (ε / 8), 14)
      (Or.inr ⟨⟨by linarith, by linarith⟩, mem_Ici.2 le_rfl⟩)
      ⟨⟨le_rfl, by linarith⟩, by norm_num⟩ (IsPreconnected.union (-(7 * (ε / 8)), 14)
        ⟨⟨by linarith, le_rfl⟩, by norm_num⟩ ⟨⟨by linarith, by linarith⟩, mem_Ici.2 le_rfl⟩
        ((convex_Ioc _ _).prod (convex_Ici _)).isPreconnected
        ((convex_Ioo _ _).prod (convex_Ici _)).isPreconnected)
      ((convex_Ico _ _).prod (convex_Ici _)).isPreconnected
  have hWU : W ⊆ U := fun p hp => by
    refine ⟨⟨hp.1.1, mem_univ _⟩, ?_⟩
    rcases hp.2 with h1 | h1
    · refine Or.inl fun h2 => ?_
      rw [h2] at h1
      linarith
    · exact Or.inr (lt_of_lt_of_le (by norm_num) h1)
  have hWr : ∀ p ∈ W, |θ - p.1| < Real.pi ∧ 0 ≤ p.2 := fun p hp =>
    ⟨by linarith [abs_sub θ p.1, abs_lt.2 hp.1.1], hp.1.2⟩
  have hWf : ∀ p ∈ W, f p = pageRoot θ p ^ 2 := fun p hp => by
    have h1 : 3 ≤ p.2 ∨ 3 * (ε / 8) ≤ |p.1 - t₁| := hp.2.symm.imp (fun h => le_trans (by norm_num)
        h) fun h => by
      have := abs_sub_abs_le_abs_sub p.1 t₁
      linarith
    rw [pageRoot_sq, hfp p hp.1.2, openPoint_eq_self hε hp.1.2 h1]
    exact hfar p.1 p.2 (hp.2.imp (fun h => by linarith) fun h => h.trans (le_abs_self _))
  obtain ⟨S, hS, hsqS, hSW⟩ : ∃ S : ℝ × ℝ → ℂ, ContinuousOn S U ∧ (∀ p, S p ^ 2 = f p) ∧
      EqOn S (pageRoot θ) W := by
    rcases hW.eq_or_eq_neg_of_sq_eq (hS₀.mono hWU) (continuousOn_pageRoot.mono hWr)
        (fun p hp => (hsq p).trans (hWf p hp))
        fun {p} hp => pageRoot_ne_zero (hWr p hp).1 (hWr p hp).2 with h1 | h1
    · exact ⟨S₀, hS₀, hsq, h1⟩
    · exact ⟨fun p => -S₀ p, hS₀.neg, fun p => by rw [neg_sq, hsq], fun p hp => by
        show -S₀ p = _
        rw [h1 hp, Pi.neg_apply, neg_neg]⟩
  have htip : S (t₁, 0) = 0 := by
    refine pow_eq_zero_iff two_ne_zero |>.1 ((hsqS _).trans ?_)
    rw [hfp _ le_rfl, openPoint_of_abs_le hε (by rw [sub_self, abs_zero]; exact h8.le),
      sub_self, abs_zero, zero_div, sub_zero, hnear t₁ 1 (by norm_num), hone]
    push_cast
    ring
  refine ⟨S, fun p hp => ?_, fun p hp => (hsqS p).trans (hfp p hp), fun p hp hp' => hSW ⟨hp, hp'⟩,
    fun u hu => ?_⟩
  · by_cases hpU : p ∈ U
    · exact (hS.continuousAt (hUo.mem_nhds hpU)).continuousWithinAt
    · have hp0 : p = (t₁, 0) := by
        have h1 : ¬ (p.1 ≠ t₁ ∨ 0 < p.2) := fun h1 => hpU ⟨⟨hp.1, mem_univ _⟩, h1⟩
        push Not at h1
        exact Prod.ext h1.1 (le_antisymm h1.2 hp.2)
      refine ContinuousAt.continuousWithinAt ?_
      rw [hp0, ContinuousAt, htip, tendsto_zero_iff_norm_tendsto_zero]
      have h1 : ∀ p, ‖S p‖ = Real.sqrt ‖f p‖ := fun p => by
        rw [← hsqS, norm_pow, Real.sqrt_sq (norm_nonneg _)]
      simp only [h1]
      refine (Real.continuous_sqrt.comp hf.norm).tendsto' _ _ ?_
      show Real.sqrt ‖f _‖ = 0
      rw [← hsqS, htip, zero_pow two_ne_zero, norm_zero, Real.sqrt_zero]
  -- the values on the edge
  let O : ℝ → ℝ × ℝ := fun t => openPoint ε t₁ (t, 0)
  have hO : Continuous O := (continuous_openPoint ε t₁).comp (by fun_prop)
  let G : ℝ → ℂ := fun t => Complex.exp (a (O t).1 / 2 * Complex.I) * Real.sqrt (1 - (O t).2)
  have hG : Continuous G := by
    have := h.contDiff_angle.continuous
    fun_prop
  have hO1 : ∀ t, t ≠ t₁ → (O t).2 < 1 := fun t ht => by
    rcases le_or_gt |t - t₁| (ε / 8) with h1 | h1
    · have : 0 < |t - t₁| / (ε / 8) := div_pos (abs_pos.2 (sub_ne_zero.2 ht)) h8
      simp only [O, openPoint_of_abs_le hε h1]
      exact sub_lt_self _ this
    · rw [(snd_openPoint_eq_zero_iff hε (p := (t, 0)) le_rfl).2 ⟨rfl, h1.le⟩]
      exact one_pos
  have hG2 : ∀ t, G t ^ 2 = f (t, 0) := fun t => by
    have h1 : 0 ≤ 1 - (O t).2 := by
      rcases eq_or_ne t t₁ with rfl | h1
      · simp only [O, openPoint_of_abs_le hε
          (show |t - t| ≤ ε / 8 by rw [sub_self, abs_zero]; exact h8.le)]
        simp
      · exact sub_nonneg.2 (hO1 t h1).le
    have h2 : ((Real.sqrt (1 - (O t).2) : ℝ) : ℂ) ^ 2 = 1 - (O t).2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt h1]
      push_cast
      rfl
    rw [mul_pow, h2, ← Complex.exp_nat_mul, hfp _ le_rfl]
    push_cast
    rw [show (2 : ℂ) * (a (O t).1 / 2 * Complex.I) = a (O t).1 * Complex.I by ring]
    show _ = D (O t)
    rcases le_or_gt |t - t₁| (ε / 8) with h3 | h3
    · have h6 : 0 ≤ (O t).2 := snd_slit_nonneg _
      have h4 : |(O t).2| ≤ 1 := abs_le.2 ⟨le_trans (by norm_num) h6, sub_nonneg.1 h1⟩
      have h5 : (O t).1 = t₁ := by simp only [O, openPoint_of_abs_le hε h3]
      rw [hnear _ _ h4, h5, hone]
      ring
    · have h4 : (O t).2 = 0 :=
        (snd_openPoint_eq_zero_iff hε (p := (t, 0)) le_rfl).2 ⟨rfl, h3.le⟩
      rw [hnear (O t).1 (O t).2 (by rw [h4, abs_zero]; exact zero_le_one), h4]
      simp
  have hG0 : ∀ t, t ≠ t₁ → G t ≠ 0 := fun t ht => mul_ne_zero (Complex.exp_ne_zero _)
    (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (sub_pos.2 (hO1 t ht))).ne')
  have hpair : Continuous fun t : ℝ => (t, (0 : ℝ)) := by fun_prop
  have hleft : EqOn (fun t => S (t, 0)) G (Ioo (-ε) t₁) := by
    refine isPreconnected_Ioo.eq_of_sq_eq (y := -(15 * (ε / 16)))
      (hS.comp hpair.continuousOn fun t ht => ⟨⟨⟨ht.1, ht.2.trans_le
          (ht₁''.le.trans (half_le_self hε.le))⟩, mem_univ _⟩,
        Or.inl ht.2.ne⟩) hG.continuousOn (fun t _ => (hsqS _).trans (hG2 t).symm)
      (fun ht => hG0 _ ht.2.ne) ⟨by linarith, by linarith⟩ ?_
    have h1 : 7 * (ε / 8) ≤ |-(15 * (ε / 16))| := by
      rw [abs_neg, abs_of_pos (by positivity)]
      linarith
    have h2 : O (-(15 * (ε / 16))) = (-(15 * (ε / 16)), 0) := openPoint_eq_self hε le_rfl
      (Or.inr (by
      rw [abs_of_neg (by linarith)]
      linarith))
    rw [hSW ⟨⟨⟨by linarith, by linarith⟩, mem_Ici.2 le_rfl⟩, Or.inl h1⟩, pageRoot_edge]
    simp [G, h2, h.angle_eq_zero _ (show -(15 * (ε / 16)) ≤ -(ε / 2) by linarith)]
  have hright : EqOn (fun t => S (t, 0)) (-G) (Ioo t₁ ε) := by
    refine isPreconnected_Ioo.eq_of_sq_eq (y := 15 * (ε / 16))
      (hS.comp hpair.continuousOn fun t ht => ⟨⟨⟨by linarith [ht.1], ht.2⟩, mem_univ _⟩,
        Or.inl ht.1.ne'⟩) hG.neg.continuousOn
      (fun t _ => (hsqS _).trans ((hG2 t).symm.trans (neg_sq (G t)).symm))
      (fun ht => neg_ne_zero.2 (hG0 _ ht.1.ne')) ⟨by linarith, by linarith⟩ ?_
    have h1 : 7 * (ε / 8) ≤ |15 * (ε / 16)| := by
      rw [abs_of_pos (by positivity)]
      linarith
    have h2 : O (15 * (ε / 16)) = (15 * (ε / 16), 0) := openPoint_eq_self hε le_rfl (Or.inr (by
      rw [abs_of_pos (by linarith)]
      linarith))
    have h3 : ((a (15 * (ε / 16)) / 2 : ℝ) : ℂ) = Real.pi := by
      rw [h.angle_eq _ (by linarith)]
      push_cast
      ring
    rw [hSW ⟨⟨⟨by linarith, by linarith⟩, mem_Ici.2 le_rfl⟩, Or.inl h1⟩, pageRoot_edge]
    push_cast at h3
    simp [G, h2, h3]
  have hu0 : 0 ≤ ε / 8 * u := mul_nonneg h8.le hu.1
  have hu1 : ε / 8 * u ≤ ε / 8 := mul_le_of_le_one_right h8.le hu.2
  have hval : ∀ t, |t - t₁| = ε / 8 * u →
      G t = Complex.exp (a t₁ / 2 * Complex.I) * Real.sqrt u := fun t ht => by
    simp only [G, O, openPoint_of_abs_le hε (ht.trans_le hu1), ht, mul_div_cancel_left₀ _ h8.ne',
      sub_sub_cancel]
  rcases hu.1.eq_or_lt with h0 | h0
  · simp [← h0, htip]
  have hpos : 0 < ε / 8 * u := mul_pos h8 h0
  refine ⟨(hleft ⟨by linarith, sub_lt_self _ hpos⟩).trans (hval _ ?_),
    (hright ⟨lt_add_of_pos_right _ hpos, by linarith⟩).trans (congrArg Neg.neg (hval _ ?_))⟩
  · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hpos]
  · rw [add_sub_cancel_left, abs_of_pos hpos]

end FurtherProofs.ContactClass.HalfTwist
