/-
The band of a change of winding as a merge of links.
-/
import Canon.Lemmas.Lasagna.Twist.Saddle.Merge
import Canon.Lemmas.Lasagna.Twist.Winding.BandLevel
import Canon.Lemmas.Lasagna.Twist.Winding.Levels

/-!
# The band as a merge

Two links which are the first and the last level of minus `bandLevel` in a chart that holds all
moving zeros, and are equal off it, differ by a merge.

## Main results

* `Lasagna.Winding.isMergeMove_bandLevel`: the merge.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function
open Lasagna.LevelSheet (Slice)

noncomputable section

namespace Lasagna.Winding

/-- Minus the band, as a function of time and point. -/
def bandFamily (x : ℝ × ℂ) : ℝ := -bandLevel x.1 x.2

/-- The band family is smooth. -/
theorem contDiff_bandFamily : ContDiff ℝ ∞ bandFamily := contDiff_bandLevel.neg

/-- The derivative of the band family in the time. -/
theorem fderiv_bandFamily_time (x : ℝ × ℂ) :
    fderiv ℝ bandFamily x (1, 0) = 17 * heightBump x.2.im := by
  obtain ⟨s, w⟩ := x
  have h := ((contDiff_bandFamily.differentiable (by simp)) (s, w)).hasFDerivAt.comp_hasDerivAt
    (f := fun t : ℝ => (t, w)) s ((hasDerivAt_id s).prodMk (hasDerivAt_const s w))
  have h' : HasDerivAt (fun t => bandFamily (t, w)) (17 * heightBump w.im) s := by
    show HasDerivAt (fun t => -bandLevel t w) (17 * heightBump w.im) s
    have := ((((hasDerivAt_id s).const_mul (17 : ℝ)).const_add 8).mul_const
      (heightBump w.im)).const_sub (cubic w.re) |>.neg
    refine this.congr_deriv ?_
    simp
  exact h.unique h'

/-- The second derivative of a stage at the saddle takes both signs. -/
theorem exists_second_deriv_bandFamily :
    ∃ u v : ℂ,
      fderiv ℝ (fderiv ℝ fun z => bandFamily (saddleTime, z)) saddlePoint u u < 0 ∧
        0 < fderiv ℝ (fderiv ℝ fun z => bandFamily (saddleTime, z)) saddlePoint v v := by
  set f : ℂ → ℝ := fun z => bandFamily (saddleTime, z)
  set c : ℝ := 8 + 17 * saddleTime
  have hf : ContDiff ℝ ∞ f := contDiff_bandFamily.comp (contDiff_const.prodMk contDiff_id)
  have hcomm : ∀ a b : ℂ, fderiv ℝ (fderiv ℝ f) saddlePoint a b =
      fderiv ℝ (fun z => fderiv ℝ f z b) saddlePoint a := fun a b => by
    rw [fderiv_clm_apply ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) _)
      (differentiableAt_const b)]
    simp
  have hd : ∀ z u : ℂ, fderiv ℝ f z u =
      -(u.re * (3 * z.re ^ 2 + 4 * z.re - 6) - u.im * (c * deriv heightBump z.im)) := fun z u => by
    show fderiv ℝ (fun z => -bandLevel saddleTime z) z u = _
    rw [fderiv_fun_neg, neg_apply, fderiv_bandLevel]
  obtain ⟨hx, hy⟩ := saddlePoint_mem
  refine ⟨Complex.I, 1, ?_, ?_⟩
  · rw [hcomm]
    have e : (fun z => fderiv ℝ f z Complex.I) =ᶠ[𝓝 (saddlePoint : ℂ)]
        fun z => c * (-2 * z.im) := by
      filter_upwards [(isOpen_Ioo.preimage Complex.continuous_im).mem_nhds
        (show (saddlePoint : ℂ) ∈ Complex.im ⁻¹' Ioo (-1 / 2 : ℝ) (1 / 2) by norm_num)] with z hz
      have he : heightBump =ᶠ[𝓝 z.im] fun y => 1 - y ^ 2 := by
        filter_upwards [isOpen_Ioo.mem_nhds hz] with y hy
        exact heightBump_eq (by nlinarith [hy.1, hy.2])
      rw [hd, he.deriv_eq]
      simp
    have h : HasFDerivAt (fun z : ℂ => c * (-2 * z.im)) _ (saddlePoint : ℂ) :=
      ((Complex.imCLM.hasFDerivAt (x := (saddlePoint : ℂ))).const_mul (-2 : ℝ)).const_mul c
    rw [e.fderiv_eq, h.fderiv]
    simp [c]
    linarith [saddleTime_mem.1]
  · rw [hcomm]
    have e : (fun z => fderiv ℝ f z 1) = fun z : ℂ => -(3 * z.re ^ 2 + 4 * z.re - 6) :=
      funext fun z => by rw [hd]; simp
    have h := ((((Complex.reCLM.hasFDerivAt (x := (saddlePoint : ℂ))).pow 2).const_mul (3 : ℝ)).add
      ((Complex.reCLM.hasFDerivAt (x := (saddlePoint : ℂ))).const_mul (4 : ℝ))).sub_const 6 |>.neg
    rw [show (fun z => fderiv ℝ f z 1) = fun z : ℂ => -(3 * z.re ^ 2 + 4 * z.re - 6) from e]
    rw [show fderiv ℝ (fun z : ℂ => -(3 * z.re ^ 2 + 4 * z.re - 6)) saddlePoint = _ from h.fderiv]
    simp
    linarith

/-- The stage at the time of the saddle is critical at it. -/
theorem fderiv_bandFamily_saddle :
    fderiv ℝ (fun z => bandFamily (saddleTime, z)) saddlePoint = 0 := by
  have hb : deriv heightBump 0 = 0 := by
    have e : heightBump =ᶠ[𝓝 0] fun y => 1 - y ^ 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds
        (show (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) by norm_num)] with y hy
      exact heightBump_eq (by nlinarith [hy.1, hy.2])
    rw [e.deriv_eq]
    simp
  refine ContinuousLinearMap.ext fun u => ?_
  show fderiv ℝ (fun z => -bandLevel saddleTime z) saddlePoint u = 0
  rw [fderiv_fun_neg, neg_apply, fderiv_bandLevel]
  have h := deriv_cubic_saddlePoint
  rw [deriv_cubic] at h
  simp [hb, h]

/-- **The band is a merge.**  The first and the last level of the band in a chart which holds all
zeros of the band, equal off it, differ by a merge. -/
theorem isMergeMove_bandLevel {q : Slice → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {V : Set Slice} {K K' : SphereLink} (hV : IsOpen V)
    (hq : ContMDiffOn 𝓘(ℝ, Slice) (𝓡 3) ∞ q V) (hinj : InjOn q V)
    (himm : ∀ p ∈ V, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p))
    (hK : K.IsPlanarLevel q V fun w => -bandLevel 0 w)
    (hK' : K'.IsPlanarLevel q V fun w => -bandLevel 1 w)
    (hin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w, bandLevel s w = 0 → ((w, 0) : Slice) ∈ V)
    (hout : ∀ v : TangentBundle (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      v.proj ∉ q '' V → (v ∈ K.tangents ↔ v ∈ K'.tangents) ∧ (v ∈ K.framing ↔ v ∈ K'.framing)) :
    SphereLink.IsMergeMove q V bandFamily K K' := by
  refine ⟨⟨hV, hq, hinj, himm, contDiff_bandFamily, hK, hK', fun s _ w _ h0 hd => ?_, ?_, hout⟩,
    ?_, ?_⟩
  · refine fderiv_bandLevel_ne_zero (neg_eq_zero.1 h0) ?_
    rw [show bandFamily = fun x : ℝ × ℂ => -bandLevel x.1 x.2 from rfl, fderiv_fun_neg,
      neg_eq_zero] at hd
    exact hd
  · set D : Set ℂ := Prod.snd '' ((Icc (0 : ℝ) 1 ×ˢ (Icc (-4 : ℝ) 3 ×ℂ Icc (-1 : ℝ) 1)) ∩
      {x : ℝ × ℂ | bandLevel x.1 x.2 = 0})
    refine ⟨D, ((isCompact_Icc.prod (isCompact_Icc.reProdIm isCompact_Icc)).inter_right
      (isClosed_eq contDiff_bandLevel.continuous continuous_const)).image continuous_snd,
      ?_, fun s hs w hw _ h0 => ?_⟩
    · rintro _ ⟨⟨s, w⟩, ⟨⟨hs, -⟩, h0⟩, rfl⟩
      exact hin s hs w h0
    · have h0' : bandLevel s w = 0 := neg_eq_zero.1 h0
      have hy : 1 < |w.im| := by
        by_contra hle
        rw [not_lt] at hle
        refine hw ⟨(s, w), ⟨⟨hs, ?_⟩, h0'⟩, rfl⟩
        rcases mem_box_or_forall_of_bandLevel hs h0' with h | h
        · exact h
        · have e0 := h 0
          have e1 := h 1
          simp only [bandLevel] at e0 e1
          have hx : cubic w.re = 0 := by linarith
          exact ⟨by rw [Set.mem_preimage, cubic_eq_zero_iff.1 hx]; norm_num, abs_le.1 hle⟩
      filter_upwards [((isOpen_lt continuous_const continuous_abs).preimage
        (Complex.continuous_im.comp continuous_snd)).mem_nhds (x := (s, w)) hy] with x hx
      rw [fderiv_bandFamily_time, heightBump_eq_zero (show 1 ≤ |x.2.im| from le_of_lt hx),
        mul_zero]
  · refine ⟨saddleTime, saddleTime_mem, (saddlePoint : ℂ),
      hin _ (Ioo_subset_Icc_self saddleTime_mem) _ bandLevel_saddle,
      show -bandLevel saddleTime saddlePoint = 0 by rw [bandLevel_saddle, neg_zero],
      fderiv_bandFamily_saddle,
      fun s hs w _ h0 hd => bandLevel_eq_of_critical hs (neg_eq_zero.1 h0) ?_,
      exists_second_deriv_bandFamily⟩
    rw [show (fun z => bandFamily (s, z)) = fun z => -bandLevel s z from rfl, fderiv_fun_neg,
      neg_eq_zero] at hd
    exact hd
  · have e : {w : ℂ | ((w, 0) : Slice) ∈ V ∧ bandFamily (1, w) = 0} =
        {w : ℂ | bandLevel 1 w = 0} := by
      ext w
      exact ⟨fun h => neg_eq_zero.1 h.2,
        fun h => ⟨hin 1 (right_mem_Icc.2 zero_le_one) w h, neg_eq_zero.2 h⟩⟩
    rw [e]
    exact isConnected_bandLevel_one.isPreconnected

end Lasagna.Winding

end
