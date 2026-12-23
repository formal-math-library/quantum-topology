/-
The strip between the two new binding circles.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.PairPoint
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.RoundCoordinates

/-!
# The strip between the new binding circles

In an open book with two more binding circles about a meridian, the circles over the zeros `i` and
`-i` of the pair function are joined by a strip in the page of angle `π`.  In the coordinate of the
pair function it consists of the rays with an angle between `π / 4` and `7 π / 4`.

## Main results

* `FurtherProofs.ContactClass.exists_pairRadius`: the radius along the strip.
* `FurtherProofs.ContactClass.IsPairBook.exists_isPairStrip`: the strip.
-/

open Set
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- A function that decreases from infinity to zero, with given ends. -/
theorem exists_pairRadius {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : B ≤ 4 * A) : ∃ r : ℝ → ℝ,
    (∀ s > 0, ContDiffAt ℝ ∞ r s) ∧ (∀ s ∈ Ioo (0 : ℝ) 1, deriv r s < 0) ∧
      (∀ s ≤ 1 / 4, r s = A / s) ∧ (∀ s, 3 / 4 ≤ s → r s = B * (1 - s)) ∧
        Ioi 0 ⊆ r '' Ioo 0 1 := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ → ℝ, ∀ s, r s =
      A / s + Real.smoothTransition (2 * s - 1 / 2) * (B * (1 - s) - A / s) := ⟨_, fun _ => rfl⟩
  have h0 : ∀ s ≤ 1 / 4, r s = A / s := fun s hs => by
    rw [hr, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]
  have h1 : ∀ s, 3 / 4 ≤ s → r s = B * (1 - s) := fun s hs => by
    rw [hr, Real.smoothTransition.one_of_one_le (by linarith), one_mul, add_sub_cancel]
  have h2 : ∀ s > 0, ContDiffAt ℝ ∞ r s := fun s hs => by
    have h3 : ContDiffAt ℝ ∞ (fun s => A / s) s := contDiffAt_const.div contDiffAt_id hs.ne'
    rw [funext hr]
    exact h3.add ((Real.smoothTransition.contDiffAt.comp s
      ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const)).mul
        ((contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)).sub h3))
  refine ⟨r, h2, fun s hs => ?_, h0, h1, fun y (hy : 0 < y) => ?_⟩
  · have h1 : HasDerivAt (fun s => A / s) (-A / s ^ 2) s := by
      simpa using (hasDerivAt_const s A).fun_div (hasDerivAt_id' s) hs.1.ne'
    have h2 : HasDerivAt (fun s => B * (1 - s)) (-B) s := by
      simpa using ((hasDerivAt_id s).const_sub 1).const_mul B
    have h3 : HasDerivAt (fun s => Real.smoothTransition (2 * s - 1 / 2)) _ s :=
      ((Real.smoothTransition.contDiffAt (n := 1)).differentiableAt (by simp)).hasDerivAt.comp s
        (((hasDerivAt_id s).const_mul 2).sub_const _)
    rw [funext hr, (h1.fun_add (h3.fun_mul (h2.fun_sub h1))).deriv]
    have h4 := Real.smoothTransition.monotone.deriv_nonneg (x := 2 * s - 1 / 2)
    have h5 : B * (1 - s) ≤ A / s := by
      rw [le_div_iff₀ hs.1]
      nlinarith [mul_nonneg hB.le (sq_nonneg (2 * s - 1))]
    have h6 : 0 < A / s ^ 2 := div_pos hA (pow_pos hs.1 2)
    have h7 := Real.smoothTransition.nonneg (2 * s - 1 / 2)
    have h8 := Real.smoothTransition.le_one (2 * s - 1 / 2)
    rw [neg_div]
    nlinarith [mul_nonneg h4 (sub_nonneg.2 h5), lt_min h6 hB,
      mul_le_mul_of_nonneg_left (min_le_left (A / s ^ 2) B) (sub_nonneg.2 h8),
      mul_le_mul_of_nonneg_left (min_le_right (A / s ^ 2) B) h7]
  · have h3 : A / (4 * A + y) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h4 : y / (4 * y + B) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h5 : 0 < A / (4 * A + y) := by positivity
    have h6 : 0 < y / (4 * y + B) := by positivity
    have h7 := intermediate_value_Ioo'
        (h3.trans (le_sub_comm.1 (h4.trans (by norm_num))) : A / (4 * A + y) ≤ 1 - y / (4 * y + B))
      fun s hs => (h2 s (h5.trans_le hs.1)).continuousAt.continuousWithinAt
    rw [h0 _ h3, h1 _ (le_sub_comm.1 (h4.trans (by norm_num))), div_div_cancel₀ hA.ne',
        sub_sub_cancel] at h7
    have h8 : B * (y / (4 * y + B)) < y := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    obtain ⟨s, hs, hsy⟩ := h7 ⟨h8, (lt_add_of_pos_left _ (mul_pos zero_lt_four hA) : y < 4 * A + y)⟩
    exact ⟨s, ⟨h5.trans hs.1, hs.2.trans_le (sub_le_self _ h6.le)⟩, hsy⟩

/-- The rays of the strip are away from that of the point one. -/
theorem cos_pairRay_le {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    Real.cos (π - 3 * π / 4 * u) ≤ 5 / 7 := by
  rw [Real.cos_pi_sub, ← Real.cos_abs, ← Real.cos_pi_sub]
  refine (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (sub_le_self _ (abs_nonneg _))
    (?_ : π / 4 ≤ _)).trans ?_
  · rw [abs_mul, abs_of_pos (by positivity)]
    nlinarith [Real.pi_pos, abs_le.2 hu]
  · rw [Real.cos_pi_div_four]
    nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

/-- The rays of the strip miss the point one. -/
theorem pairRay_ne_one {r u : ℝ} (hr : 0 ≤ r) (hu : u ∈ Icc (-1 : ℝ) 1) :
    (r : ℂ) * Complex.exp ((π - 3 * π / 4 * u : ℝ) * Complex.I) ≠ 1 := fun h => by
  have h1 := congrArg norm h
  rw [norm_mul_exp hr, norm_one] at h1
  rw [h1, Complex.ofReal_one, one_mul] at h
  have h2 := congrArg Complex.re h
  rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at h2
  exact (cos_pairRay_le hu).not_gt (lt_of_lt_of_eq (by norm_num) h2.symm)

/-- The angles of the strip are less than a turn. -/
theorem injOn_exp_pairRay : InjOn (fun u : ℝ => Complex.exp ((3 * π / 4 * u : ℝ) * Complex.I))
    (Icc (-1) 1) := by
  have h1 : ∀ u ∈ Icc (-1 : ℝ) 1, -π < (((3 * π / 4 * u : ℝ) : ℂ) * Complex.I).im ∧
      (((3 * π / 4 * u : ℝ) : ℂ) * Complex.I).im ≤ π := fun u hu => by
    rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
    constructor <;> nlinarith [Real.pi_pos, hu.1, hu.2]
  exact fun u hu v hv h => mul_left_cancel₀ (by positivity : 3 * π / 4 ≠ 0)
    (Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero
      (Complex.exp_inj_of_neg_pi_lt_of_le_pi (h1 u hu).1 (h1 u hu).2 (h1 v hv).1 (h1 v hv).2 h)))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n n' : ℕ} {L : Knot.Link (𝓡 3) M n}
  {T : Knot.Tube L} {L' : Knot.Link (𝓡 3) M n'} {T' : Knot.Tube L'} {ρ ρ' : M → ℂ} {t₀ σ : ℝ}
  {H H' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {j : Fin n} {e : Fin n → Fin n'} {a b : Fin n'}

/-- The new binding circles are joined by a strip. -/
theorem IsPairBook.exists_isPairStrip (h : IsPairBook o T ρ H j t₀ σ T' ρ' H' e a b)
    (hσ : 0 < σ) (hσ1 : 76 * σ ≤ 1) : ∃ r δ f, IsPairStrip T j t₀ σ T' ρ' a b r δ f := by
  obtain ⟨κ, hκ, ha⟩ := h.tube_left
  obtain ⟨κ', hκ', hb⟩ := h.tube_right
  obtain ⟨k, hk, hk1, hk2⟩ : ∃ k : ℝ, 0 < k ∧ k ≤ 1 ∧ κ * k ≤ 4 * κ'⁻¹ :=
    ⟨min 1 (4 * κ'⁻¹ / κ), by positivity, min_le_left _ _, by
      rw [← le_div_iff₀' hκ]
      exact min_le_right _ _⟩
  obtain ⟨r, hr, hr', hr0, hr1, hri⟩ := exists_pairRadius (inv_pos.2 hκ') (mul_pos hκ hk) hk2
  have hc : ContinuousOn r (Ioc 0 1) := fun s hs => (hr s hs.1).continuousAt.continuousWithinAt
  have hra := strictAntiOn_of_deriv_neg (convex_Ioc 0 1) hc (by rwa [interior_Ioc])
  have hr2 : ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ r s := fun s hs => by
    have h1 := hra.antitoneOn hs (right_mem_Ioc.2 one_pos) hs.2
    rwa [hr1 1 (by norm_num), sub_self, mul_zero] at h1
  have hr3 : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < r s := fun s hs =>
    (hr2 1 (right_mem_Ioc.2 one_pos)).trans_lt
      (hra (Ioo_subset_Ioc_self hs) (right_mem_Ioc.2 one_pos) hs.2)
  let m : ℝ × ℝ → ℂ := fun p => r p.1 * Complex.exp ((π - 3 * π / 4 * p.2 : ℝ) * Complex.I)
  let Z : ℝ × ℝ → ℂ := fun p => if p.1 ≤ 0 then Complex.I else pairPoint (m p)
  let f : ℝ × ℝ → M := fun p => roundMap T j t₀ σ (Z p) (3 * π / 4 * p.2)
  have hZ : ∀ p : ℝ × ℝ, 0 < p.1 → Z p = pairPoint (m p) := fun p hp => if_neg hp.not_ge
  have hE : ∀ u : ℝ, Complex.exp ((π - 3 * π / 4 * u : ℝ) * Complex.I) =
      -(Complex.exp ((3 * π / 4 * u : ℝ) * Complex.I))⁻¹ := fun u => by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, neg_div, one_div]
  have h0 : ∀ s ∈ Icc (0 : ℝ) (1 / 4), ∀ u : ℝ,
      f (s, u) = T' b (0 - 3 * π / 4 * u, ((-(1 * s) : ℝ) : ℂ)) := fun s hs u => by
    rw [hb _ _ (by
      rw [Complex.norm_real, norm_neg, one_mul, Real.norm_of_nonneg hs.1]
      exact hs.2.trans (by norm_num))]
    refine congrArg₂ (roundMap T j t₀ σ) ?_ (add_eq_zero_iff_eq_neg.1 (add_sub_cancel _ _))
    rcases hs.1.eq_or_lt with rfl | hs0
    · simp [Z, pairPoint, div_neg]
    rw [hZ _ hs0, ← pairPoint_inv (by simp [hκ'.ne', hs0.ne'])]
    refine congrArg pairPoint ?_
    simp only [m]
    rw [hr0 s hs.2, hE, Complex.conj_ofReal, zero_sub, Complex.ofReal_neg (3 * π / 4 * u), neg_neg]
    push_cast
    field_simp
  have h1 : ∀ s ∈ Icc (3 / 4 : ℝ) 1, ∀ u : ℝ,
      f (s, u) = T' a (0 + 3 * π / 4 * u, ((-(k * (1 - s)) : ℝ) : ℂ)) := fun s hs u => by
    rw [ha _ _ (by
      rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg (mul_nonneg hk.le (sub_nonneg.2 hs.2))]
      nlinarith [hs.1])]
    refine congrArg₂ (roundMap T j t₀ σ) ?_ (by ring)
    rw [hZ _ (lt_of_lt_of_le (by norm_num) hs.1)]
    refine congrArg pairPoint ?_
    simp only [m]
    rw [hr1 s hs.1, hE, zero_add, neg_mul, Complex.exp_neg]
    push_cast
    ring
  have hm : ∀ p ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, m p ≠ 1 := fun p hp => 
    pairRay_ne_one (hr2 _ hp.1) hp.2
  have hZ' : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ‖Z p‖ ≤ 5 / 2 := fun p hp => by
    rcases hp.1.1.eq_or_lt with h | h
    · rw [show Z p = Complex.I from if_pos h.ge, Complex.norm_I]
      norm_num
    · rw [hZ _ h]
      exact norm_pairPoint_le (hr2 _ ⟨h, hp.1.2⟩) (by norm_num) (by linarith [cos_pairRay_le hp.2])
  have hZb : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, |(Z p).re| ≤ 36 ∧ -40 < (Z p).im :=
    fun p hp => ⟨(Complex.abs_re_le_norm (Z p)).trans ((hZ' p hp).trans (by norm_num)),
      by linarith [(abs_le.1 (Complex.abs_im_le_norm (Z p))).1, hZ' p hp]⟩
  have hZs : ∀ p ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ContDiffAt ℝ ∞ Z p := fun p hp => by
    have h2 : ContDiffAt ℝ ∞ m p := (Complex.ofRealCLM.contDiff.contDiffAt.comp p
      ((hr _ hp.1.1).comp p contDiffAt_fst)).mul (Complex.contDiff_exp.contDiffAt.comp p
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp p
          (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_snd))).mul contDiffAt_const))
    exact ((contDiffAt_pairPoint (hm p hp)).comp p h2).congr_of_eventuallyEq
      ((continuousAt_fst.eventually (lt_mem_nhds hp.1.1)).mono hZ)
  have hf : ∀ p ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ f p :=
    fun p hp => contMDiff_roundMap.contMDiffAt.comp p
      ((hZs p hp).prodMk (contDiffAt_const.mul contDiffAt_snd)).contMDiffAt
  refine ⟨r, 1 / 4, f, ⟨by norm_num, le_rfl, fun _ p hp => ?_, fun _ p hp q hq hpq => ?_,
    Subsingleton.pairwise, fun _ p hp => ?_,
    fun _ p hp => (hf p ⟨Ioo_subset_Ioc_self hp.1, Ioo_subset_Icc_self hp.2⟩).contMDiffWithinAt,
    fun _ p hp => ?_,
    fun _ => ⟨a, 0, 3 * π / 4, k, by positivity, hk, hk1, fun s hs u _ =>
      h1 s ⟨le_trans (by norm_num) hs.1, hs.2⟩ u⟩,
    fun _ => ⟨b, 0, 3 * π / 4, 1, by positivity, one_pos, le_rfl, fun s hs u _ => h0 s hs u⟩⟩,
    hc.mono Ioo_subset_Ioc_self, Subset.antisymm (image_subset_iff.2 hr3) hri, fun u _ => ?_,
    fun u _ => ?_, fun s hs u _ => congrArg (roundMap T j t₀ σ · _) (hZ _ hs.1)⟩
  · rcases hp.1.1.eq_or_lt with h2 | h2
    · have h3 : Continuous fun q : ℝ × ℝ =>
          T' b (0 - 3 * π / 4 * q.2, ((-(1 * q.1) : ℝ) : ℂ)) :=
        (T'.contMDiff_self b).continuous.comp (by fun_prop)
      have h4 : p.1 < 1 / 4 := h2.symm.trans_lt (by norm_num)
      refine h3.continuousWithinAt.congr_of_eventuallyEq ?_ (h0 _ ⟨hp.1.1, h4.le⟩ _)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (continuousAt_fst.eventually (gt_mem_nhds h4))] with q hq hq' using h0 _ ⟨hq.1.1, hq'.le⟩ _
    · exact (hf p ⟨⟨h2, hp.1.2⟩, hp.2⟩).continuousAt.continuousWithinAt
  · obtain ⟨h3, h4⟩ :=
      (roundMap_eq_iff hσ hσ1 (hZb p hp).1 (hZb q hq).1 (hZb p hp).2 (hZb q hq).2).1 hpq
    have h5 := injOn_exp_pairRay hp.2 hq.2 h4
    refine Prod.ext ?_ h5
    rcases hp.1.1.eq_or_lt with h6 | h6 <;> rcases hq.1.1.eq_or_lt with h7 | h7
    · exact h6.symm.trans h7
    · rw [hZ q h7, show Z p = Complex.I from if_pos h6.ge] at h3
      exact absurd h3.symm (pairPoint_ne_I (hm q ⟨⟨h7, hq.1.2⟩, hq.2⟩))
    · rw [hZ p h6, show Z q = Complex.I from if_pos h7.ge] at h3
      exact absurd h3 (pairPoint_ne_I (hm p ⟨⟨h6, hp.1.2⟩, hp.2⟩))
    · rw [hZ p h6, hZ q h7] at h3
      have h8 := pairPoint_injOn (hm p ⟨⟨h6, hp.1.2⟩, hp.2⟩) (hm q ⟨⟨h7, hq.1.2⟩, hq.2⟩) h3
      simp only [m] at h8
      rw [h5] at h8
      exact hra.injOn ⟨h6, hp.1.2⟩ ⟨h7, hq.1.2⟩
        (Complex.ofReal_injective (mul_right_cancel₀ (Complex.exp_ne_zero _) h8))
  · have h2 : p ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨Ioo_subset_Ioc_self hp.1, hp.2⟩
    have h3 := hZ' p ⟨Ioo_subset_Icc_self hp.1, hp.2⟩
    have h4 := pairFunction_pairPoint (hm p h2) (by
      rw [← hZ p hp.1.1]
      exact h3.trans (by norm_num))
    rw [← hZ p hp.1.1, ← mul_assoc, ← Complex.ofReal_mul] at h4
    have h5 : 0 < ‖Z p - Complex.I‖ ^ 2 * r p.1 := by
      rw [hZ p hp.1.1]
      exact mul_pos (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (pairPoint_ne_I (hm p h2)))) 2)
        (hr3 _ hp.1)
    have h6 : pairFunction (Z p) ≠ 0 := by
      rw [h4]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 h5.ne') (Complex.exp_ne_zero _)
    obtain ⟨h7, h8⟩ := hZb p ⟨Ioo_subset_Icc_self hp.1, hp.2⟩
    refine ⟨(h.angle_ring _ _ (h3.trans_lt (by norm_num)) h6).trans ?_, h.roundMap_notMem hσ hσ1 h7
        h8
      (fun he => h6 (pairFunction_eq_zero_iff.2 (Or.inr he)))
      (fun he => h6 (pairFunction_eq_zero_iff.2 (Or.inl he))) _⟩
    rw [h4, norm_mul_exp h5.le, mul_div_assoc, mul_div_cancel_left₀ _
      (Complex.ofReal_ne_zero.2 h5.ne'), hE, mul_neg, mul_inv_cancel₀ (Complex.exp_ne_zero _)]
  · have h2 : p ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨Ioo_subset_Ioc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have h3 := Complex.ofRealCLM.hasFDerivAt.comp p
      (((hr _ hp.1.1).differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst)
    have h4 := ((Complex.ofRealCLM.hasFDerivAt.comp p
      (((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul (3 * π / 4)).const_sub
        π)).mul_const Complex.I).cexp
    have h5 := (hasDerivAt_pairPoint (hm p h2)).comp_hasFDerivAt p (h3.mul h4)
    refine injective_mfderiv_roundMap hσ.ne' (h5.congr_of_eventuallyEq
      ((continuousAt_fst.eventually (lt_mem_nhds hp.1.1)).mono hZ))
      (hasFDerivAt_snd.const_mul (3 * π / 4)) ?_ fun v hv hv' => ?_
    · linarith [(abs_le.1 (Complex.abs_im_le_norm (Z p))).1,
        hZ' p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩]
    · have h6 : 3 * π / 4 * v.2 = 0 := hv'
      have h7 : v.2 = 0 := (mul_eq_zero.1 h6).resolve_left (by positivity)
      have h8 : -2 * Complex.I / (m p - 1) ^ 2 * ((r p.1 : ℂ) * (Complex.exp
          ((π - 3 * π / 4 * p.2 : ℝ) * Complex.I) * (Complex.I * ((-(3 * π / 4 * v.2) : ℝ) : ℂ))) +
            Complex.exp ((π - 3 * π / 4 * p.2 : ℝ) * Complex.I) *
              ((deriv r p.1 * v.1 : ℝ) : ℂ)) = 0 := hv
      have h9 := sub_ne_zero.2 (hm p h2)
      have h10 := (hr' _ hp.1).ne
      exact Prod.ext (by simpa [h7, h9, h10] using h8) h7
  · rw [h0 0 (by norm_num), ← T'.core]
    simp
  · rw [h1 1 (by norm_num), ← T'.core]
    simp

end FurtherProofs.ContactClass
