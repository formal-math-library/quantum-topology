/-
The strip of a half twist, with straight ends.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.StripPoint
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.StripRates

/-!
# The strip of a half twist

The page of a half-twisted book contains a new strip, from one strand of the screw to the other.  It
is straight in the tubes of both strands, at the rate of a thinned tube near its ends.

## Main definitions

* `HalfTwist.IsChordStrip`: the strip in the coordinates of the screw.

## Main results

* `HalfTwist.exists_chordStrip`: the strip exists.
-/

open Set Function Filter
open scoped Topology Real ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

/-- `G` is a strip of the width `c` in the coordinates of a screw, from the strand `-1` to the
strand `1`.  It runs in the tubes of the two strands, at the distances `r` from them, with the rate
of a tube that is thinned to the radius `η` near the ends; `φ` is its middle line. -/
structure IsChordStrip (η c : ℝ) (G : ℝ × ℝ → ℝ × ℂ) (r φ : ℝ → ℝ) : Prop where
  /-- The strip is smooth off its edges. -/
  contDiffOn : ContDiffOn ℝ ∞ G (Ioo 0 1 ×ˢ Ioo (-1) 1)
  /-- The strip is continuous. -/
  continuousOn : ContinuousOn G (Icc 0 1 ×ˢ Icc (-1) 1)
  /-- The strip is embedded. -/
  injOn : InjOn G (Icc 0 1 ×ˢ Icc (-1) 1)
  /-- The strip is immersed off its edges. -/
  fderiv_injective : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, Injective (fderiv ℝ G p)
  /-- The strip is near the segment between the strands. -/
  near : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, |(G p).1| ≤ c ∧ ‖(G p).2 ^ 2 - 1‖ < 2
  /-- The strip lies on the page. -/
  mem_page : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∃ l : ℝ, 0 < l ∧
    Complex.exp ((G p).1 * Complex.I) * ((G p).2 ^ 2 - 1) = ((-l : ℝ) : ℂ)
  /-- The strip in the tube of the strand `1`. -/
  eq_screwCoord_one : ∀ s ∈ Icc (1 / 2 : ℝ) 1, ∀ u ∈ Icc (-1 : ℝ) 1,
    G (s, u) = screwCoord 1 (c * u, ((-r s : ℝ) : ℂ))
  /-- The strip in the tube of the strand `-1`. -/
  eq_screwCoord_neg_one : ∀ s ∈ Icc (0 : ℝ) (1 / 2), ∀ u ∈ Icc (-1 : ℝ) 1,
    G (s, u) = screwCoord (-1) (-(c * u), ((-r (1 - s) : ℝ) : ℂ))
  /-- The distance near the ends. -/
  end_eq : ∀ s ∈ Icc (7 / 8 : ℝ) 1, r s = endRate η (1 - s)
  /-- The distance falls. -/
  antitoneOn : AntitoneOn r (Icc (1 / 2) 1)
  /-- The middle of the strip is in the middle between the strands. -/
  half_eq : r (1 / 2) = 1
  /-- Three quarters of the strip are not close to the strand. -/
  half_le : 1 / 2 ≤ r (3 / 4)
  /-- The middle line runs in the segment between the strands. -/
  middle_eq : ∀ s ∈ Icc (0 : ℝ) 1, G (s, 0) = (0, (φ s : ℂ))
  /-- The middle line is continuous. -/
  continuousOn_middle : ContinuousOn φ (Icc 0 1)
  /-- The middle line is embedded. -/
  strictMonoOn_middle : StrictMonoOn φ (Icc 0 1)
  /-- The middle line begins at the strand `-1`. -/
  middle_zero : φ 0 = -1
  /-- The middle line ends at the strand `1`. -/
  middle_one : φ 1 = 1
  /-- Only the cross section in the middle is in the middle between the strands. -/
  eq_half : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, (G p).2.re = 0 → p.1 = 1 / 2
  /-- The cross section in the middle. -/
  apply_half : ∀ u ∈ Icc (-1 : ℝ) 1, G (1 / 2, u) = (0, (Real.tan (c * u / 2) : ℝ) * Complex.I)

/-- **The strip of a half twist.** -/
theorem exists_chordStrip {η c : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hc : 0 < c) (hc1 : c ≤ 1) :
    ∃ (G : ℝ × ℝ → ℝ × ℂ) (r φ : ℝ → ℝ), IsChordStrip η c G r φ := by
  obtain ⟨A, hA, hpos, hone, hend, hder, hmid⟩ := exists_fall hη hη1
  choose! d hd hdA hdlt using hder
  have hanti : AntitoneOn A (Iic 1) := antitoneOn_of_deriv_nonpos (convex_Iic 1)
    hA.continuous.continuousOn (hA.differentiable (by simp)).differentiableOn fun s hs => by
      rw [interior_Iic] at hs
      rw [(hdA s (le_of_lt hs)).deriv]
      exact hd s (le_of_lt hs)
  have hA1 : A 1 = 0 := by rw [hend 1 (by norm_num), sub_self, endRate_zero]
  have hnn : ∀ s ≤ 1, 0 ≤ A s := fun s hs => by
    rcases hs.eq_or_lt with rfl | h
    · exact hA1.ge
    · exact (hpos s h).le
  have hsum : ∀ s ∈ Icc (0 : ℝ) 1, 0 < A (1 - s) + A s := fun s hs => by
    rcases hs.1.eq_or_lt with rfl | h
    · have := hpos 0 one_pos
      rw [sub_zero, hA1]
      linarith
    · linarith [hpos (1 - s) (by linarith), hnn s hs.2]
  have hcu : ∀ u ∈ Icc (-1 : ℝ) 1, |c * u| ≤ c := fun u hu => by
    rw [abs_mul, abs_of_pos hc]
    exact mul_le_of_le_one_right hc.le (abs_le.2 hu)
  let G : ℝ × ℝ → ℝ × ℂ := fun p => chordPoint (A (1 - p.1)) (A p.1) (c * p.2)
  let φ : ℝ → ℝ := fun s => (A (1 - s) - A s) / (A (1 - s) + A s)
  have hB : ∀ s, 0 ≤ s → HasDerivAt (fun s => A (1 - s)) (-d (1 - s)) s := fun s hs => by
    have := (hdA (1 - s) (by linarith)).comp s ((hasDerivAt_id s).const_sub 1)
    rwa [mul_neg_one] at this
  -- the difference of the two slopes
  have hslope : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < -d (1 - s) * A s - d s * A (1 - s) := fun s hs => by
    have h1 := hpos s hs.2
    have h2 := hpos (1 - s) (by linarith [hs.1])
    have h3 := mul_nonneg (neg_nonneg.2 (hd s hs.2.le)) h2.le
    have h4 := mul_nonneg (neg_nonneg.2 (hd (1 - s) (by linarith [hs.1]))) h1.le
    rcases lt_or_ge (1 / 8) s with h5 | h5
    · linarith [mul_pos (neg_pos.2 (hdlt s hs.2.le h5)) h2]
    · linarith [mul_pos (neg_pos.2 (hdlt (1 - s) (by linarith [hs.1]) (by linarith))) h1]
  have hφc : ContinuousOn φ (Icc 0 1) := by
    have := hA.continuous
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => (hsum s hs).ne'
  have hφ : StrictMonoOn φ (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hφc fun s hs => ?_
    rw [interior_Icc] at hs
    have h1 := (hB s hs.1.le)
    have h2 := hdA s hs.2.le
    have h3 := hsum s (Ioo_subset_Icc_self hs)
    rw [((h1.fun_sub h2).fun_div (h1.fun_add h2) h3.ne').deriv]
    refine div_pos ?_ (pow_pos h3 2)
    linarith [hslope s hs]
  have hGs : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ContDiffAt ℝ ∞ G p := fun p hp => by
    have h1 : ∀ e : ℝ, ContDiff ℝ ∞ fun x : ℝ × ℝ => chordSum (A (1 - x.1)) (e * A x.1) (c * x.2) :=
      fun e => by
        have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ => A (1 - x.1) :=
          hA.comp (contDiff_const.sub contDiff_fst)
        have h3 : ContDiff ℝ ∞ fun x : ℝ × ℝ => e * A x.1 :=
          contDiff_const.mul (hA.comp contDiff_fst)
        have h4 : ContDiff ℝ ∞ fun x : ℝ × ℝ => c * x.2 / 2 :=
          (contDiff_const.mul contDiff_snd).div_const 2
        have h5 := Complex.ofRealCLM.contDiff (n := ∞)
        exact ((h5.comp h2).mul ((h5.comp h4).mul contDiff_const).cexp).add
          ((h5.comp h3).mul ((h5.comp h4.neg).mul contDiff_const).cexp)
    have h2 := (h1 1).contDiffAt (x := p)
    have h3 := (h1 (-1)).contDiffAt (x := p)
    simp only [one_mul, neg_one_mul] at h2 h3
    have h4 : |c * p.2| ≤ 1 := (hcu p.2 hp.2).trans hc1
    have h5 := re_chordSum_pos h4 (hsum p.1 hp.1)
    have h6 := Complex.imCLM.contDiff.contDiffAt.comp p
      (((Complex.contDiffAt_log (Or.inl h5)).restrict_scalars ℝ).comp p h2)
    have h7 : Complex.imCLM ∘ Complex.log ∘ (fun x : ℝ × ℝ => chordSum (A (1 - x.1)) (A x.1)
        (c * x.2)) = fun x => (chordSum (A (1 - x.1)) (A x.1) (c * x.2)).arg :=
      funext fun x => Complex.log_im _
    rw [h7] at h6
    exact (contDiffAt_const.mul h6).prodMk ((h3.mul (h2.inv (chordSum_ne_zero h4
      (hsum p.1 hp.1)))).congr_of_eventuallyEq (Eventually.of_forall fun x => div_eq_mul_inv _ _))
  have hinj : InjOn G (Icc 0 1 ×ˢ Icc (-1) 1) := fun p hp p' hp' he => by
    have h0 := hnn p.1 hp.1.2
    have h1 := hnn (1 - p.1) (by linarith [hp.1.1])
    have h0' := hnn p'.1 hp'.1.2
    have h1' := hnn (1 - p'.1) (by linarith [hp'.1.1])
    obtain ⟨h2, h3⟩ := eq_of_chordPoint_eq ((hcu p.2 hp.2).trans hc1) h1 h0 (hsum p.1 hp.1)
      ((hcu p'.2 hp'.2).trans hc1) h1' h0' (hsum p'.1 hp'.1) he
    refine Prod.ext (hφ.injOn hp.1 hp'.1 ?_) (mul_left_cancel₀ hc.ne' h2)
    show (_ - _) / _ = (_ - _) / _
    rw [div_eq_div_iff (hsum p.1 hp.1).ne' (hsum p'.1 hp'.1).ne']
    linear_combination 2 * h3
  have hpos1 : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ u ∈ Icc (-1 : ℝ) 1,
      G (s, u) = screwCoord 1 (c * u, ((-(A s / A (1 - s)) : ℝ) : ℂ)) := fun s hs u hu =>
    (screwCoord_eq_chordPoint ((hcu u hu).trans hc1) (hpos _ (by linarith [hs.1]))
      (hnn s hs.2)).symm
  have himm : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, Injective (fderiv ℝ G p) := by
    intro p hp
    have hp' : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have hA0 := hpos p.1 hp.1.2
    have hA1' := hpos (1 - p.1) (by linarith [hp.1.1])
    let ξ : ℝ × ℝ → ℂ := fun x =>
      Complex.exp (-((c * x.2 : ℝ) * Complex.I)) * ((-(A x.1 / A (1 - x.1)) : ℝ) : ℂ)
    -- the differential of the disc coordinate
    obtain ⟨l, hl, hρ⟩ : ∃ l < 0, HasDerivAt (fun s => A s / A (1 - s)) l p.1 := by
      refine ⟨_, ?_, (hdA p.1 hp.1.2.le).fun_div (hB p.1 hp.1.1.le) hA1'.ne'⟩
      refine div_neg_of_neg_of_pos ?_ (pow_pos hA1' 2)
      linarith [hslope p.1 hp.1]
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp p
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul c)
    have h2 := Complex.ofRealCLM.hasFDerivAt.comp p
      (hρ.comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).neg
    have hξ : HasFDerivAt ξ _ p := (h1.mul_const Complex.I).neg.cexp.mul h2
    have hne : 1 - ξ p ≠ 0 := fun h0 => by
      have := re_one_sub_pos ((hcu p.2 hp'.2).trans hc1) (div_pos hA0 hA1').le
      rw [show 1 - _ = 1 - ξ p from rfl, h0, Complex.zero_re] at this
      exact this.false
    have hs : HasDerivAt strandPoint (2 / (1 - ξ p) ^ 2) (ξ p) := by
      refine (((hasDerivAt_id (ξ p)).const_add 1).fun_div ((hasDerivAt_id (ξ p)).const_sub 1)
        hne).congr_deriv ?_
      simp only [id]
      congr 1
      ring
    have h3 := (hs.hasFDerivAt.restrictScalars ℝ).comp p hξ
    have h4 : (fun x => (G x).2) =ᶠ[𝓝 p] strandPoint ∘ ξ := by
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with x hx
      have := hpos1 x.1 ⟨hx.1.1, hx.1.2.le⟩ x.2 (Ioo_subset_Icc_self hx.2)
      rw [show G x = G (x.1, x.2) from rfl, this]
      simp [screwCoord, ξ]
    have h5 := ((hGs p hp').differentiableAt (by simp)).hasFDerivAt.snd.unique
      (h3.congr_of_eventuallyEq h4)
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h6 : 2 / (1 - ξ p) ^ 2 * (Complex.exp (-((c * p.2 : ℝ) * Complex.I)) *
        (((-(l * v.1) : ℝ) : ℂ) + ((A p.1 / A (1 - p.1) * (c * v.2) : ℝ) : ℂ) *
          Complex.I)) = 0 := by
      have h7 := DFunLike.congr_fun h5 v
      rw [ContinuousLinearMap.comp_apply, hv, map_zero] at h7
      rw [h7]
      simp
      ring
    have h7 := (mul_eq_zero.1 ((mul_eq_zero.1 h6).resolve_left
      (div_ne_zero two_ne_zero (pow_ne_zero 2 hne)))).resolve_left (Complex.exp_ne_zero _)
    have h8 := congrArg Complex.re h7
    have h9 := congrArg Complex.im h7
    rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero,
      Complex.zero_re, neg_eq_zero] at h8
    rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add,
      Complex.zero_im] at h9
    exact Prod.ext ((mul_eq_zero.1 h8).resolve_left hl.ne)
      ((mul_eq_zero.1 ((mul_eq_zero.1 h9).resolve_left (div_pos hA0 hA1').ne')).resolve_left hc.ne')
  have hbd : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, |(G p).1| ≤ c ∧ ‖(G p).2 ^ 2 - 1‖ < 2 :=
    fun p hp => by
      have h0 := hnn p.1 hp.1.2
      have h1 := hnn (1 - p.1) (by linarith [hp.1.1])
      have h2 := hcu p.2 hp.2
      exact ⟨(abs_fst_chordPoint_le (h2.trans hc1) h1 h0 (hsum p.1 hp.1)).trans h2,
        norm_chordPoint_sq_sub_one_lt (h2.trans hc1) h1 h0 (hsum p.1 hp.1)⟩
  have hpage : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∃ l : ℝ, 0 < l ∧
      Complex.exp ((G p).1 * Complex.I) * ((G p).2 ^ 2 - 1) = ((-l : ℝ) : ℂ) := fun p hp => by
    have h0 := hpos p.1 hp.1.2
    have h1 := hpos (1 - p.1) (by linarith [hp.1.1])
    have h2 := (hcu p.2 hp.2).trans hc1
    have h3 := norm_pos_iff.2 (chordSum_ne_zero h2 (hsum p.1 (Ioo_subset_Icc_self hp.1)))
    exact ⟨_, by positivity, exp_mul_chordPoint h2 (hsum p.1 (Ioo_subset_Icc_self hp.1))⟩
  have hpos0 : ∀ s ∈ Icc (0 : ℝ) (1 / 2), ∀ u ∈ Icc (-1 : ℝ) 1,
      G (s, u) = screwCoord (-1) (-(c * u), ((-(A (1 - s) / A (1 - (1 - s))) : ℝ) : ℂ)) := by
    intro s hs u hu
    have h1 := screwCoord_eq_chordPoint (y := -(c * u)) (by
      rw [abs_neg]
      exact (hcu u hu).trans hc1) (hpos s (by linarith [hs.2])) (hnn (1 - s) (by linarith [hs.1]))
    rw [sub_sub_cancel, screwCoord_neg_one, h1, chordPoint_neg, neg_neg]
  refine ⟨G, fun s => A s / A (1 - s), φ, fun p hp => (hGs p
    ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩).contDiffWithinAt,
    fun p hp => (hGs p hp).continuousAt.continuousWithinAt, hinj, himm, hbd, hpage,
    fun s hs => hpos1 s ⟨by linarith [hs.1], hs.2⟩, hpos0,
    fun s hs => ?_, ?_, ?_, ?_, fun s hs => ?_, hφc, hφ, ?_, ?_, fun p hp h0 => ?_, fun u hu => ?_⟩
  · show A s / A (1 - s) = _
    rw [hone (1 - s) (by linarith [hs.1]), div_one, hend s hs.1]
  · intro s hs t ht hst
    exact div_le_div₀ (hnn s hs.2) (hanti hs.2 ht.2 hst) (hpos _ (by linarith [hs.1]))
      (hanti (show 1 - t ≤ 1 by linarith [ht.1]) (show 1 - s ≤ 1 by linarith [hs.1]) (by linarith))
  · show A (1 / 2) / A (1 - 1 / 2) = 1
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_self (hpos _ (by norm_num)).ne']
  · show 1 / 2 ≤ A (3 / 4) / A (1 - 3 / 4)
    have h1 := hanti (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) - 3 / 4 ≤ 1 by norm_num)
      (by norm_num)
    rw [hone 0 (by norm_num)] at h1
    rw [le_div_iff₀ (hpos _ (by norm_num))]
    linarith
  · have h1 : ∀ p q : ℝ, chordSum p q 0 = ((p + q : ℝ) : ℂ) := fun p q => by simp [chordSum]
    show (2 * (chordSum _ _ (c * 0)).arg, chordSum _ _ (c * 0) / chordSum _ _ (c * 0)) = _
    rw [mul_zero, h1, h1, Complex.arg_ofReal_of_nonneg (hsum s hs).le, mul_zero, ← sub_eq_add_neg,
      ← Complex.ofReal_div]
  · simp [φ, hA1, (hpos 0 one_pos).ne']
  · simp [φ, hA1, (hpos 0 one_pos).ne']
  · have h1 := hsum p.1 hp.1
    have h2 : ‖chordSum (A (1 - p.1)) (A p.1) (c * p.2)‖ ^ 2 ≠ 0 := pow_ne_zero 2
      (norm_ne_zero_iff.2 (chordSum_ne_zero ((hcu p.2 hp.2).trans hc1) h1))
    have h3 : A (1 - p.1) ^ 2 - A p.1 ^ 2 = 0 := by
      have h4 := (re_snd_chordPoint _ _ _).symm.trans h0
      exact (div_eq_zero_iff.1 h4).resolve_right h2
    have h4 : A (1 - p.1) - A p.1 = 0 := by
      rw [sq_sub_sq] at h3
      exact (mul_eq_zero.1 h3).resolve_left h1.ne'
    refine hφ.injOn hp.1 ⟨by norm_num, by norm_num⟩ ?_
    show (_ - _) / _ = (A (1 - 1 / 2) - A (1 / 2)) / _
    rw [h4, zero_div, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_self, zero_div]
  · show chordPoint (A (1 - 1 / 2)) (A (1 / 2)) (c * u) = _
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    exact chordPoint_self ((hcu u hu).trans hc1) (hpos _ (by norm_num))

end FurtherProofs.ContactClass.HalfTwist
