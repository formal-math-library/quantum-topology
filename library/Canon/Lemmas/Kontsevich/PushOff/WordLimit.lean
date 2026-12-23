/-
The iterated integrals of the words of chords to the push-off converge.
-/
import Canon.Lemmas.Kontsevich.Milnor.BridgeTerm
import Canon.Lemmas.Kontsevich.PushOff.Integrable
import Canon.Lemmas.Kontsevich.PushOff.Sorted

/-!
# The limit of the integral without isolated chords

For small push-offs the forms of the chords between two different edges are bounded by one
majorant, and they converge to the forms of the chords of the string link. So the iterated
integrals of the guarded words converge, and the deframing of the integral of the pair converges
to the integral of the string link without framing.

## Main results

* `Kontsevich.PushOff.tendsto_letterIntegral`: the limit of the integral of a word.
-/

noncomputable section

namespace Kontsevich.PushOff

open Milnor Milnor.StringPicture MeasureTheory Set stringLinkIntegral Invariance Filter Topology

variable {m d : ℕ} {F : FramedTangleB m 0} {M : StringPicture m} {a b : Fin M.c → ℝ} {h : ℝ}
  {p : Fin m → ℂ}

/-- The function of the height of a pair of edges in the integral of a string link: at their common
heights, the signed form of the chord between them, divided by `4πi`. -/
def chordLetter (M : StringPicture m) (q : Fin M.c × Fin M.c) : ℝ → ℂ :=
  {t | M.Alive q.1 t ∧ M.Alive q.2 t}.indicator fun t =>
    (4 * (Real.pi : ℂ) * Complex.I)⁻¹ * (M.dir q.1 * M.dir q.2 * M.form q t)

/-- The form of a pair of edges does not depend on their order. -/
theorem form_swap (M : StringPicture m) (q : Fin M.c × Fin M.c) (t : ℝ) :
    M.form q.swap t = M.form q t := by
  rw [Picture.form, Picture.form, Prod.fst_swap, Prod.snd_swap, ← neg_sub (deriv (M.pos q.1) t),
    ← neg_sub (M.pos q.1 t), neg_div_neg_eq]

theorem chordLetter_swap (M : StringPicture m) (q : Fin M.c × Fin M.c) :
    chordLetter M q.swap = chordLetter M q := by
  funext t
  by_cases ht : M.Alive q.1 t ∧ M.Alive q.2 t
  · rw [chordLetter, chordLetter,
      indicator_of_mem (show t ∈ {t | M.Alive q.1 t ∧ M.Alive q.2 t} from ht),
      indicator_of_mem (show t ∈ {t | M.Alive q.swap.1 t ∧ M.Alive q.swap.2 t} from ht.symm),
      form_swap, Prod.fst_swap, Prod.snd_swap, mul_comm (M.dir q.2)]
  · rw [chordLetter, chordLetter, indicator_of_notMem
      (show t ∉ {t | M.Alive q.1 t ∧ M.Alive q.2 t} from ht), indicator_of_notMem
      (show t ∉ {t | M.Alive q.swap.1 t ∧ M.Alive q.swap.2 t} from fun h => ht h.symm)]

theorem chordLetter_sortPair (M : StringPicture m) (q : Fin M.c × Fin M.c) :
    chordLetter M (sortPair q) = chordLetter M q := by
  unfold sortPair
  split_ifs
  · rfl
  · exact chordLetter_swap M q

/-- The integral of a word of chords in terms of the integrand of the string picture. -/
theorem letterIntegral_chordLetter (w : Fin d → Fin M.c × Fin M.c) :
    letterIntegral (chordLetter M) w = ((4 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d *
      (((wordSign M.up w : ℤ) : ℂ) * M.wordIntegral w) := by
  classical
  have h1 : ∀ (τ : Fin d → ℝ) (j : Fin d), chordLetter M (w j) (τ j) =
      (4 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((((bif M.up (w j).1 then 1 else -1) *
        (bif M.up (w j).2 then 1 else -1) : ℤ) : ℂ) *
          if M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j) then M.form (w j) (τ j) else 0) := by
    intro τ j
    by_cases ha : M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)
    · rw [if_pos ha, chordLetter, indicator_of_mem
        (show τ j ∈ {t | M.Alive (w j).1 t ∧ M.Alive (w j).2 t} from ha)]
      simp only [StringPicture.dir]
      cases M.up (w j).1 <;> cases M.up (w j).2 <;> simp
    · rw [if_neg ha, mul_zero, mul_zero, chordLetter, indicator_of_notMem
        (show τ j ∉ {t | M.Alive (w j).1 t ∧ M.Alive (w j).2 t} from ha)]
  unfold letterIntegral Picture.wordIntegral
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  dsimp only
  rw [Finset.prod_congr rfl fun j _ => h1 τ j, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, wordSign, Int.cast_prod]
  rfl

/-- The bound of the form of a sorted pair of different edges. -/
theorem norm_form_le {C : ℝ} (hform : M.HasFormBound C) {q : Fin M.c × Fin M.c} (hq : q.1 ≠ q.2)
    {t : ℝ} (ht : M.Alive q.1 t ∧ M.Alive q.2 t) :
    ‖M.form q t‖ ≤ C * (M.edgeWeight (sortPair q).1 t + M.edgeWeight (sortPair q).2 t) +
      C * M.tipWeight (sortPair q).1 (sortPair q).2 t := by
  have hs : M.form (sortPair q) t = M.form q t := by
    unfold sortPair
    split_ifs
    · rfl
    · exact form_swap M q t
  have ha : M.Alive (sortPair q).1 t ∧ M.Alive (sortPair q).2 t := by
    unfold sortPair
    split_ifs
    · exact ht
    · exact ht.symm
  rw [← hs]
  exact hform.norm_form_le_of_lt (sortPair_lt hq) ha.1 ha.2

/-- **One majorant for the letters of all small push-offs.** -/
theorem exists_norm_letterForm_le (hF : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (F.arcFrame i s).2.2 = 0)
    (hP : M.PresentsBy F.toTangleB a b) (hT : F.toTangleB.IsMorse) (hM : M.IsMorseLike h p)
    {C : ℝ} (hC : 0 ≤ C) (hform : M.HasFormBound C) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q : Fin M.c × Fin M.c, q.1 ≠ q.2 → ∀ t,
      ‖letterForm F M a b ε q t‖ ≤ letterBound M C' (sortPair q) t := by
  obtain ⟨D, hD0, hD⟩ := exists_deriv_le hP hT
  obtain ⟨c, hc, ε₀, hε₀, hdist⟩ := exists_le_norm_pos_sub hF hP
  refine ⟨c⁻¹ * (C + D), by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε q hq t
  refine (norm_letterForm_le F M a b ε q t).trans ?_
  have hset : {t | M.Alive (sortPair q).1 t ∧ M.Alive (sortPair q).2 t} =
      {t | M.Alive q.1 t ∧ M.Alive q.2 t} := by
    unfold sortPair
    split_ifs
    · rfl
    · exact Set.ext fun t => and_comm
  rw [letterBound, hset]
  refine indicator_le_indicator' fun ht => ?_
  have hw : ∀ e, 0 ≤ M.edgeWeight e t := fun e => add_nonneg (by positivity) (by positivity)
  have htip := M.tipWeight_nonneg (sortPair q).1 (sortPair q).2 t
  have hsum : M.edgeWeight (sortPair q).1 t + M.edgeWeight (sortPair q).2 t =
      M.edgeWeight q.1 t + M.edgeWeight q.2 t := by
    unfold sortPair
    split_ifs
    · rfl
    · exact add_comm _ _
  have h1 := norm_form_le hform hq ht
  rw [hsum] at h1 ⊢
  have h2 := hdist ε (by rw [abs_of_pos hε.1]; exact hε.2) q.1 q.2 t ht.1 ht.2
  rw [abs_of_pos hε.1] at h2
  set P := ‖M.pos q.1 t - M.pos q.2 t‖ with hPdef
  have hP0 : 0 < P := norm_pos_iff.2 (sub_ne_zero.2 (hM.pos_ne _ _ t hq ht.1 ht.2))
  have hPε : 0 < c * (P + ε) := mul_pos hc (add_pos hP0 hε.1)
  set W := M.edgeWeight q.1 t + M.edgeWeight q.2 t with hW
  set Y := M.tipWeight (sortPair q).1 (sortPair q).2 t with hY
  have h3 : ‖deriv (M.pos q.1) t - deriv (M.pos q.2) t‖ ≤ (C * W + C * Y) * P := by
    rwa [Picture.form, norm_div, div_le_iff₀ hP0] at h1
  have h4 : ‖(ε : ℂ) * deriv (edgeFrame F M a b q.2) t‖ ≤ ε * (D * W) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε.1]
    exact mul_le_mul_of_nonneg_left ((hD q.2 t ht.2).2.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hw q.1)) hD0)) hε.1.le
  have hW0 : 0 ≤ W := add_nonneg (hw _) (hw _)
  have h5 : 0 ≤ D * (W + Y) * P := by positivity
  have h6 : 0 ≤ (C * W + C * Y + D * Y) * ε :=
    mul_nonneg (by positivity) hε.1.le
  rw [pushForm, norm_div, div_le_iff₀ (hPε.trans_le h2)]
  calc ‖deriv (M.pos q.1) t - deriv (M.pos q.2) t - ε * deriv (edgeFrame F M a b q.2) t‖
      ≤ (C * W + C * Y) * P + ε * (D * W) := (norm_sub_le _ _).trans (add_le_add h3 h4)
    _ ≤ (C + D) * (W + Y) * (P + ε) := by linarith
    _ = (c⁻¹ * (C + D) * W + c⁻¹ * (C + D) * Y) * (c * (P + ε)) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The letters converge. -/
theorem tendsto_letterForm (hM : M.IsMorseLike h p) {q : Fin M.c × Fin M.c} (hq : q.1 ≠ q.2)
    (t : ℝ) : Tendsto (fun ε => letterForm F M a b ε q t) (𝓝[>] 0) (𝓝 (chordLetter M q t)) := by
  by_cases ht : M.Alive q.1 t ∧ M.Alive q.2 t
  · have ht' : t ∈ {t | M.Alive q.1 t ∧ M.Alive q.2 t} := ht
    simp only [letterForm, chordLetter, indicator_of_mem ht']
    have h0 : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have := Complex.continuous_ofReal.tendsto (0 : ℝ)
      rw [Complex.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h1 := (tendsto_const_nhds (x := deriv (M.pos q.1) t - deriv (M.pos q.2) t)).sub
      (h0.mul_const (deriv (edgeFrame F M a b q.2) t))
    have h2 := (tendsto_const_nhds (x := M.pos q.1 t - M.pos q.2 t)).sub
      (h0.mul_const (edgeFrame F M a b q.2 t))
    rw [zero_mul, sub_zero] at h1 h2
    exact ((h1.div h2 (sub_ne_zero.2 (hM.pos_ne _ _ t hq ht.1 ht.2))).const_mul _).const_mul _
  · have ht' : t ∉ {t | M.Alive q.1 t ∧ M.Alive q.2 t} := ht
    simp only [letterForm, chordLetter, indicator_of_notMem ht']
    exact tendsto_const_nhds

/-- **The integrals of the guarded words converge.** -/
theorem tendsto_letterIntegral (hF : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (F.arcFrame i s).2.2 = 0)
    (hP : M.PresentsBy F.toTangleB a b) (hT : F.toTangleB.IsMorse) (hM : M.IsMorseLike h p)
    {C : ℝ} (hC : 0 ≤ C) (hform : M.HasFormBound C) {w : Fin d → Fin M.c × Fin M.c}
    (hw : ∀ j, (w j).1 ≠ (w j).2) (hg : M.IsGuarded fun j => sortPair (w j)) :
    Tendsto (fun ε => letterIntegral (letterForm F M a b ε) w) (𝓝[>] 0)
      (𝓝 (letterIntegral (chordLetter M) w)) := by
  obtain ⟨C', hC', hbound⟩ := exists_norm_letterForm_le hF hP hT hM hC hform
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (integrableOn_prod_letterBound hM hC' _ hg) ?_
  · filter_upwards [eventually_integrable_letterForm hF hP hT] with ε hε
    exact (integrable_prod_letters hε w).aestronglyMeasurable.restrict
  · filter_upwards [hbound] with ε hε
    refine Eventually.of_forall fun τ => ?_
    rw [norm_prod]
    exact Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => hε _ (hw j) _
  · exact Eventually.of_forall fun τ => tendsto_finsetProd _ fun j _ =>
      tendsto_letterForm hM (hw j) (τ j)

/-- The integral of a string link without framing as a sum over the words of ordered pairs. -/
theorem unframedTerm_eq_sum (hP : M.PresentsBy F.toTangleB a b) (hM : M.IsMorseLike h p) {C : ℝ}
    (hC : 0 ≤ C) (hform : M.HasFormBound C) (d : ℕ) :
    unframedTerm F.toTangleB d = ∑ w : Fin d → Fin M.c × Fin M.c,
      letterIntegral (chordLetter M) w • deframed (M.wordFeet w) := by
  rw [sum_eq_two_pow_smul_sum (fun w => letterIntegral (chordLetter M) w • deframed (M.wordFeet w))
    (fun w ⟨j, hj⟩ => by rw [deframed_wordFeet_eq_zero hj, smul_zero]) fun w hw => ?_,
    hP.unframedTerm_eq_sum hM.strand_mono hM.strand_surj d fun w hw hne =>
      hM.integrableOn_wordIntegrand hC hform w hw
        (isGuarded_of_deframed_wordFeet_ne_zero hM.up_next (fun j => (hw j).ne) hne),
    Finset.smul_sum, Finset.smul_sum]
  · refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs
    · have h2 : (2 : ℂ) ^ d * ((4 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d =
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d := by
        rw [← mul_pow]
        congr 1
        have := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
        field_simp
        norm_num
      rw [letterIntegral_chordLetter, smul_smul, smul_smul, ← h2]
      congr 1
      ring
    · rw [smul_zero, smul_zero]
  · rw [deframed_wordFeet_sorted hw]
    congr 1
    unfold letterIntegral
    simp only [chordLetter_sortPair]

/-- **The limit without isolated chords.** -/
theorem tendsto_deframe_wordsTerm (hF : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (F.arcFrame i s).2.2 = 0)
    (hP : M.PresentsBy F.toTangleB a b) (hT : F.toTangleB.IsMorse) (hM : M.IsMorseLike h p)
    {C : ℝ} (hC : 0 ≤ C) (hform : M.HasFormBound C) (d : ℕ)
    (f : Jacobi.TangleSpace ℂ (fun _ : Fin m => Jacobi.SiteKind.interval) →ₗ[ℂ] ℂ) :
    Tendsto (fun ε => f (Jacobi.TangleSpace.deframe ℂ univ (wordsTerm M (letterForm F M a b ε) d)))
      (𝓝[>] 0) (𝓝 (f (unframedTerm F.toTangleB d))) := by
  rw [unframedTerm_eq_sum hP hM hC hform]
  unfold wordsTerm
  simp only [map_sum, map_smul, deframe_ofFeet (isFeetCode_wordFeet _)]
  refine tendsto_finsetSum _ fun w _ => ?_
  by_cases hne : deframed (M.wordFeet w) = 0
  · simp only [hne, map_zero, smul_zero]
    exact tendsto_const_nhds
  · have hw : ∀ j, (w j).1 ≠ (w j).2 := fun j hj => hne (deframed_wordFeet_eq_zero hj)
    exact (tendsto_letterIntegral hF hP hT hM hC hform hw
      (isGuarded_of_deframed_wordFeet_ne_zero hM.up_next (fun j => (sortPair_lt (hw j)).ne)
        (by rwa [deframed_wordFeet_sorted hw]))).smul_const _

end Kontsevich.PushOff

end
