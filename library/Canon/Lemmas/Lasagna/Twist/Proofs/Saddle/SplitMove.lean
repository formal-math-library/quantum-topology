/-
The move of the split family in a chart, and the time that runs it forth and back.
-/
import Canon.Lemmas.Lasagna.Twist.Proofs.Saddle.Trace
import Canon.Lemmas.Lasagna.Twist.Saddle.SplitOval
import Canon.Lemmas.Lasagna.Twist.Winding.Pictures
import Mathlib.Analysis.Complex.ReImTopology

/-!
# The split as a level move

In a chart in which a link is the real line of the plane the split family is a level move to the
link with the small oval added.  It is run along a time that goes to `1` below the radius `1/2`
and comes back above it, with the same times at `t / 2` and `3/2 - t`.

## Main definitions and results

* `Lasagna.Saddle.splitTime`: the time.
* `Lasagna.Saddle.isPlanarLevel_oval`: the oval as a level.
* `Lasagna.Saddle.isLevelMove_split`: the move.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric
open Lasagna.LevelSheet (Slice)
open Lasagna.TwistModel (rise)

noncomputable section

namespace Lasagna.Saddle

open SphereLink (IsLevelMove IsPlanarLevel)
open Winding (heightBump)

/-- The unit sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The time over the radius: up to `1` before the radius `1/2` and back to `0` after it. -/
def splitTime (ρ : ℝ) : ℝ := rise (7 / 16) (1 / 32) ρ * rise (7 / 8) (1 / 16) (3 / 2 - ρ)

/-- Below the middle only the way up counts. -/
theorem splitTime_of_le {ρ : ℝ} (h : ρ ≤ 9 / 16) :
    splitTime ρ = rise (7 / 16) (1 / 32) ρ := by
  rw [splitTime, TwistModel.rise_eq_one (a := 7 / 8) (by norm_num) (by linarith), mul_one]

/-- Above the middle only the way back counts. -/
theorem splitTime_of_ge {ρ : ℝ} (h : 15 / 32 ≤ ρ) :
    splitTime ρ = rise (7 / 8) (1 / 16) (3 / 2 - ρ) := by
  rw [splitTime, TwistModel.rise_eq_one (a := 7 / 16) (by norm_num) (by linarith), one_mul]

/-- The time rests at `0` outside `(7/16, 5/8)`. -/
theorem splitTime_eq_zero {ρ : ℝ} (h : ρ ≤ 7 / 16 ∨ 5 / 8 ≤ ρ) : splitTime ρ = 0 := by
  rcases h with h | h
  · rw [splitTime_of_le (by linarith), TwistModel.rise_eq_zero (by norm_num) h]
  · rw [splitTime_of_ge (by linarith), TwistModel.rise_eq_zero (by norm_num) (by linarith)]

/-- The time rests at `1` around the middle. -/
theorem splitTime_eq_one {ρ : ℝ} (h : 15 / 32 ≤ ρ) (h' : ρ ≤ 9 / 16) : splitTime ρ = 1 := by
  rw [splitTime_of_le h', TwistModel.rise_eq_one (by norm_num) (by linarith)]

/-- The way back is the way up, mirrored. -/
theorem splitTime_mirror {t : ℝ} (h : t ∈ Icc (1 / 2 : ℝ) 1) :
    splitTime (t / 2) = splitTime (3 / 2 - t) := by
  rw [splitTime_of_le (by linarith [h.2]), splitTime_of_ge (by linarith [h.2]),
    sub_sub_cancel]
  simp only [rise]
  congr 1
  ring

/-- **The time of the saddle and its mirror.** -/
theorem isTimeProfile_splitTime : IsTimeProfile (1 / 4) 0 splitTime where
  contDiff := TwistModel.contDiff_rise.mul
    (TwistModel.contDiff_rise.comp (contDiff_const.sub contDiff_id))
  mem_Icc t := ⟨mul_nonneg TwistModel.rise_mem_Icc.1 TwistModel.rise_mem_Icc.1,
    mul_le_one₀ TwistModel.rise_mem_Icc.2 TwistModel.rise_mem_Icc.1 TwistModel.rise_mem_Icc.2⟩
  flat t hd := by
    by_contra hne
    push Not at hne
    have h1 : 7 / 16 < t := lt_of_not_ge fun h => hne.1 (splitTime_eq_zero (.inl h))
    have h2 : t < 5 / 8 := lt_of_not_ge fun h => hne.1 (splitTime_eq_zero (.inr h))
    rcases lt_or_ge t (15 / 32) with h | h
    · have he : splitTime =ᶠ[𝓝 t] rise (7 / 16) (1 / 32) := by
        filter_upwards [Iio_mem_nhds (show t < 9 / 16 by linarith)] with x hx using
          splitTime_of_le (mem_Iio.1 hx).le
      rw [he.deriv_eq] at hd
      exact (TwistModel.deriv_rise_pos (by norm_num) h1 (by linarith)).ne' hd
    have h3 : 9 / 16 < t := lt_of_not_ge fun h' => hne.2 (splitTime_eq_one h h')
    have he : splitTime =ᶠ[𝓝 t] fun x => rise (7 / 8) (1 / 16) (3 / 2 - x) := by
      filter_upwards [Ioi_mem_nhds (show 15 / 32 < t by linarith)] with x hx using
        splitTime_of_ge (mem_Ioi.1 hx).le
    rw [he.deriv_eq, deriv_comp_const_sub, neg_eq_zero] at hd
    exact (TwistModel.deriv_rise_pos (by norm_num) (by linarith) (by linarith)).ne' hd
  rest := ⟨7 / 16, 5 / 8, by norm_num, by norm_num, fun _ h => splitTime_eq_zero (.inl h),
    fun _ h => splitTime_eq_zero (.inr h)⟩

variable {q : Slice → S3} {V : Set Slice} {K M L : SphereLink}

/-- The oval lies in the square over which the family moves. -/
theorem splitOval_mem {θ : ℝ} : |(splitOval θ).re| ≤ 1 ∧ |(splitOval θ).im| ≤ 9 :=
  ⟨(abs_re_splitOval_lt θ).le, by
    rw [im_splitOval, abs_of_pos (ovalHeight_pos θ)]
    linarith [ovalHeight_le θ]⟩

/-- The levels at the end are regular at their zeros. -/
theorem fderiv_splitFn_one_ne_zero {w : ℂ} (h0 : splitFn (1, w) = 0) :
    fderiv ℝ (fun z => splitFn (1, z)) w ≠ 0 := fun he => by
  obtain ⟨-, -, h1, -⟩ := eq_of_critical h0 fun u => by
    rw [← fderiv_level contDiff_splitFn, he]
    rfl
  exact lt_irrefl _ h1

/-- **The oval is the level above the line**, given by its curve in the chart. -/
theorem isPlanarLevel_oval (hinj : InjOn q V)
    (hsq : ∀ w : ℂ, |w.re| ≤ 1 → |w.im| ≤ 9 → ((w, 0) : Slice) ∈ V)
    (hMt : ∀ v, v ∈ M.tangents ↔ ∃ t, ∃ a : ℝ, 0 < a ∧ v = tangentMap 𝓘(ℝ, Slice) (𝓡 3) q
      (⟨(splitOval t, (0 : ℝ)), (a • deriv splitOval t, (0 : ℝ))⟩ :
        TangentBundle 𝓘(ℝ, Slice) Slice))
    (hMf : ∀ v, v ∈ M.framing ↔ ∃ t, v = tangentMap 𝓘(ℝ, Slice) (𝓡 3) q
      (⟨(splitOval t, (0 : ℝ)), ((0 : ℂ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, Slice) Slice)) :
    M.IsPlanarLevel q (V ∩ {p | 0 < p.1.im}) fun w => splitFn (1, w) := by
  have hmem : ∀ t, ((splitOval t, 0) : Slice) ∈ V ∩ {p | 0 < p.1.im} := fun t =>
    ⟨hsq _ splitOval_mem.1 splitOval_mem.2, by
      show 0 < (splitOval t).im
      rw [im_splitOval]
      exact ovalHeight_pos t⟩
  have hzero : ∀ {w : ℂ}, 0 < w.im → (splitFn (1, w) = 0 ↔ w ∈ range splitOval) := fun {w} hw => by
    rw [splitFn_one_eq_zero_iff, or_iff_right hw.ne']
  refine ⟨fun p hp => ⟨?_, ?_⟩, fun v hv => ?_, fun v hv => ?_⟩
  · rintro ⟨v, hv, e⟩
    obtain ⟨t, a, -, rfl⟩ := (hMt v).1 hv
    obtain rfl : ((splitOval t, 0) : Slice) = p := hinj (hmem t).1 hp.1 e
    exact ⟨rfl, splitFn_one_splitOval t⟩
  · rintro ⟨h2, h0⟩
    obtain ⟨t, ht⟩ := (hzero hp.2).1 h0
    exact ⟨_, (hMt _).2 ⟨t, 1, one_pos, rfl⟩, congrArg q (Prod.ext ht h2.symm)⟩
  · rw [hMt]
    constructor
    · rintro ⟨t, a, ha, rfl⟩
      refine ⟨splitOval t, a • deriv splitOval t, hmem t, splitFn_one_splitOval t, ?_, ?_, rfl⟩
      · rw [fderiv_splitFn_one_splitOval]
        refine mul_eq_zero_of_right _ ?_
        simp
        ring
      · rw [fderiv_splitFn_one_splitOval]
        have hn := Complex.normSq_pos.2 (deriv_splitOval_ne_zero t)
        rw [Complex.normSq_apply] at hn
        have hc : 0 < 2 * Real.sqrt 2 * ovalRoot t * (splitOval t).im /
            (1 + (splitOval t).im ^ 2) := by
          have := ovalRoot_pos t
          have := (hmem t).2
          simp only [mem_ofPred_eq] at this
          positivity
        refine mul_pos hc ?_
        simp
        nlinarith [mul_pos ha hn]
    · rintro ⟨w, u, hw, hw0, hu, hl, rfl⟩
      obtain ⟨t, rfl⟩ := (hzero hw.2).1 hw0
      have hR := ovalRoot_pos t
      have him : 0 < (splitOval t).im := hw.2
      rw [fderiv_splitFn_one_splitOval, mul_eq_zero, or_iff_right (by positivity),
        sub_eq_zero] at hu
      rw [fderiv_splitFn_one_splitOval] at hl
      have hl' := pos_of_mul_pos_right hl (by positivity)
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        zero_sub, zero_add] at hl'
      set d := deriv splitOval t
      have hn : 0 < d.re * d.re + d.im * d.im := by
        have := Complex.normSq_pos.2 (deriv_splitOval_ne_zero t)
        rwa [Complex.normSq_apply] at this
      refine ⟨t, (u.re * d.re + u.im * d.im) / (d.re * d.re + d.im * d.im),
        div_pos (by linarith) hn, congrArg _ (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))⟩
      refine Prod.ext (Complex.ext ?_ ?_) rfl
      · simp only [Complex.smul_re, smul_eq_mul]
        rw [div_mul_eq_mul_div, eq_div_iff hn.ne']
        linear_combination -d.im * hu
      · simp only [Complex.smul_im, smul_eq_mul]
        rw [div_mul_eq_mul_div, eq_div_iff hn.ne']
        linear_combination d.re * hu
  · rw [hMf]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨splitOval t, hmem t, splitFn_one_splitOval t, rfl⟩
    · rintro ⟨w, hw, hw0, rfl⟩
      obtain ⟨t, rfl⟩ := (hzero hw.2).1 hw0
      exact ⟨t, rfl⟩

/-- **The split is a level move** from the line to the line with the oval. -/
theorem isLevelMove_split (hV : IsOpen V) (hq : ContMDiffOn 𝓘(ℝ, Slice) (𝓡 3) ∞ q V)
    (hinj : InjOn q V) (himm : ∀ p ∈ V, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p))
    (hK : K.IsPlanarLevel q V fun w => w.im)
    (hsq : ∀ w : ℂ, |w.re| ≤ 1 → |w.im| ≤ 9 → ((w, 0) : Slice) ∈ V)
    (hMt : ∀ v, v ∈ M.tangents ↔ ∃ t, ∃ a : ℝ, 0 < a ∧ v = tangentMap 𝓘(ℝ, Slice) (𝓡 3) q
      (⟨(splitOval t, (0 : ℝ)), (a • deriv splitOval t, (0 : ℝ))⟩ :
        TangentBundle 𝓘(ℝ, Slice) Slice))
    (hMf : ∀ v, v ∈ M.framing ↔ ∃ t, v = tangentMap 𝓘(ℝ, Slice) (𝓡 3) q
      (⟨(splitOval t, (0 : ℝ)), ((0 : ℂ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, Slice) Slice))
    (ht : L.tangents = K.tangents ∪ M.tangents) (hf : L.framing = K.framing ∪ M.framing) :
    IsLevelMove q V splitFn K L := by
  have hsm : ∀ c : ℝ, ContDiff ℝ ∞ fun w => splitFn (c, w) := fun c =>
    contDiff_splitFn.comp (contDiff_const.prodMk contDiff_id)
  set g : ℂ → ℝ := fun w => splitFn (1, w)
  have hMc : ∀ x ∈ M.carrier, ∃ t, q (splitOval t, 0) = x := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨t, a, -, rfl⟩ := (hMt v).1 hv
    exact ⟨t, rfl⟩
  have hoV : ∀ t, ((splitOval t, 0) : Slice) ∈ V := fun t =>
    hsq _ splitOval_mem.1 splitOval_mem.2
  set V₁ : Set Slice := V ∩ {p | 4 * heightBump p.1.re * p.1.im < 1 + p.1.im ^ 2}
  have hV₁ : IsOpen V₁ := by
    refine hV.inter (isOpen_lt ?_ ?_)
    · exact (continuous_const.mul (Winding.contDiff_heightBump.continuous.comp
        (Complex.continuous_re.comp continuous_fst))).mul
          (Complex.continuous_im.comp continuous_fst)
    · exact continuous_const.add ((Complex.continuous_im.comp continuous_fst).pow 2)
  have hline : K.IsPlanarLevel q V₁ g := by
    refine (hK.restrict hinj inter_subset_left).congr hV₁ (hinj.mono inter_subset_left)
      Complex.imCLM.differentiable ((hsm 1).differentiable (by simp)) (fun w hw => ?_)
      fun w _ h0 => fderiv_splitFn_one_ne_zero h0
    set b := heightBump w.re
    have hfac : g w = w.im * ((1 + w.im ^ 2 - 4 * b * w.im) / (1 + w.im ^ 2)) := by
      simp only [g, splitFn_one, hump, b]
      field_simp
    have hpos : 0 < (1 + w.im ^ 2 - 4 * b * w.im) / (1 + w.im ^ 2) :=
      div_pos (by linarith [show 4 * b * w.im < 1 + w.im ^ 2 from hw.2]) (by positivity)
    show Real.sign (g w) = Real.sign w.im
    rw [hfac]
    rcases lt_trichotomy w.im 0 with h | h | h
    · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_neg_of_pos h hpos)]
    · rw [h, zero_mul]
    · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos h hpos)]
  refine ⟨hV, hq, hinj, himm, contDiff_splitFn, ?_, ?_, fun s _ w _ h0 => splitFn_regular h0,
    ⟨Icc (-1) 1 ×ℂ Icc (-9) 9, isCompact_Icc.reProdIm isCompact_Icc, fun w hw => ?_,
      fun s _ w hw _ h0 => ?_⟩, fun v hv => ?_⟩
  · simpa only [splitFn_zero] using hK
  · refine IsPlanarLevel.glue hinj inter_subset_left inter_subset_left hline
      (isPlanarLevel_oval hinj hsq hMt hMf) (fun p hp hpK => ⟨hp, ?_⟩)
      (fun p hp hpM => ⟨hp, ?_⟩) (fun w hw hw0 => ?_) ht hf
    · show 4 * heightBump p.1.re * p.1.im < 1 + p.1.im ^ 2
      rw [((hK.mem_carrier p hp).1 hpK).2]
      norm_num
    · obtain ⟨t, e⟩ := hMc _ hpM
      obtain rfl := hinj (hoV t) hp e
      show 0 < (splitOval t).im
      rw [im_splitOval]
      exact ovalHeight_pos t
    · rcases splitFn_one_eq_zero_iff.1 hw0 with h | ⟨t, rfl⟩
      · refine Or.inl ⟨hw, ?_⟩
        show 4 * heightBump w.re * w.im < 1 + w.im ^ 2
        rw [h]
        norm_num
      · refine Or.inr ⟨hw, ?_⟩
        show 0 < (splitOval t).im
        rw [im_splitOval]
        exact ovalHeight_pos t
  · exact hsq w (abs_le.2 hw.1) (abs_le.2 hw.2)
  · refine eventually_fderiv_splitFn_eq_zero (lt_of_not_ge fun h => hw ⟨abs_le.1 h, ?_⟩)
    exact abs_le.1 (abs_im_le_of_splitFn_eq_zero h0)
  · have hvM : ∀ t, v.proj ≠ q (splitOval t, 0) := fun t e =>
      hv ⟨_, hoV t, e.symm⟩
    rw [ht, hf]
    refine ⟨⟨Or.inl, fun h => h.resolve_right fun hm => ?_⟩,
      ⟨Or.inl, fun h => h.resolve_right fun hm => ?_⟩⟩
    · obtain ⟨t, a, -, rfl⟩ := (hMt v).1 hm
      exact hvM t rfl
    · obtain ⟨t, rfl⟩ := (hMf v).1 hm
      exact hvM t rfl

end Lasagna.Saddle

end
