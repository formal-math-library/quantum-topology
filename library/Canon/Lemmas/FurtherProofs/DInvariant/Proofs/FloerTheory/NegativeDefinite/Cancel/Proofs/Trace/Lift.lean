import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Band

/-!
# Maps into the band

A map into the handles of a surgery whose values lie in the band is read in the band; the reading
is continuous and smooth where the map is, the ends included.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.IsBand.apply_lift`: it is a reading.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.IsBand.contMDiffWithinAt_lift`: it is
  smooth.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.IsBand.injective_mfderivWithin_lift`:
  its differential. -/

open scoped Manifold ContDiff Topology

open Set Function Filter Manifold BordismPresentation.Signature
  BordismPresentation.Signature.HandleCobordism
  FurtherProofs.DInvariant.BordismPresentation.Signature.HandleCobordism

open Canon (IsFramedSurgeryGluing)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

open FurtherProofs.DInvariant

/-- A smooth real function which is eventually not negative is smooth into the half line. -/
theorem contMDiffWithinAt_halfLineMk_comp {E H X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X]
    [ChartedSpace H X] {n : WithTop ℕ∞} {f : X → ℝ} {s : Set X} {x : X}
    (hf : ContMDiffWithinAt I 𝓘(ℝ) n f s x) (h : ∀ᶠ y in 𝓝[s] x, 0 ≤ f y) (hx : 0 ≤ f x) :
    ContMDiffWithinAt I (𝓡∂ 1) n (fun y => halfLineMk (f y)) s x := by
  rw [contMDiffWithinAt_iff_halfLineCoord_comp]
  exact hf.congr_of_eventuallyEq (h.mono fun y hy => halfLineCoord_mk_of_nonneg hy)
    (halfLineCoord_mk_of_nonneg hx)

variable {N N' : BordismB.ClosedOrientedManifold 3} {ι₀ : Type}
  {τ : ι₀ → Circle × ℂ → N.carrier} {σ : ι₀ → Circle × ℂ → N'.carrier}
  {ψ : N.carrier → N'.carrier}
  {g : IsFramedSurgeryGluing N.toOther.orientation N'.toOther.orientation τ σ ψ}
  [Nonempty N.carrier] {V : BordismB N N'} {ι : V.carrier → Carrier g} {δ : ℝ}

/-- A point of the band is its reading. -/
theorem IsBand.apply_lift [Nonempty V.carrier] (hV : IsBand g V ι δ) {x : Carrier g}
    (hx : height g x ∈ Icc (-(1 / 2)) (1 / 2)) : ι (invFun ι x) = x :=
  invFun_eq (hV.range_eq.ge hx)

/-- The reading of a continuous map is continuous. -/
theorem IsBand.continuousOn_lift [Nonempty V.carrier] (hV : IsBand g V ι δ) {X : Type}
    [TopologicalSpace X] {a : X → Carrier g} {s : Set X}
    (hs : ∀ y ∈ s, height g (a y) ∈ Icc (-(1 / 2)) (1 / 2)) (ha : ContinuousOn a s) :
    ContinuousOn (invFun ι ∘ a) s := by
  rw [(hV.contMDiff.continuous.isClosedEmbedding hV.injective).isInducing.continuousOn_iff]
  exact ha.congr fun y hy => hV.apply_lift (hs y hy)

variable {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]

/-- **The reading of a smooth map is smooth.** -/
theorem IsBand.contMDiffWithinAt_lift [Nonempty V.carrier] (hV : IsBand g V ι δ)
    {a : X → Carrier g} {s : Set X} {z : X}
    (hs : ∀ᶠ y in 𝓝[s] z, height g (a y) ∈ Icc (-(1 / 2)) (1 / 2))
    (hz : height g (a z) ∈ Icc (-(1 / 2)) (1 / 2)) (ha : ContMDiffWithinAt I (𝓡 4) ∞ a s z) :
    ContMDiffWithinAt I (𝓡∂ 4) ∞ (invFun ι ∘ a) s z := by
  have hcont := ha.continuousWithinAt
  rcases hz.1.lt_or_eq with h₁ | h₁
  · rcases hz.2.lt_or_eq with h₂ | h₂
    · have hwz : ι (invFun ι (a z)) = a z := hV.apply_lift hz
      have hw := hV.isLocalDiffeomorphAt (invFun ι (a z)) (by rw [hwz]; exact ⟨h₁, h₂⟩)
      have hli := hw.localInverse_isLocalDiffeomorphAt
      have hsrc := hw.localInverse_mem_source
      rw [hwz] at hli hsrc
      refine (hli.contMDiffAt.comp_contMDiffWithinAt z ha).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hcont.eventually (hw.localInverse.open_source.mem_nhds hsrc)] with y hy
        show invFun ι (a y) = hw.localInverse (a y)
        conv_lhs => rw [← hw.localInverse_right_inv hy]
        exact leftInverse_invFun hV.injective _
      · show invFun ι (a z) = hw.localInverse (a z)
        conv_lhs => rw [← hw.localInverse_right_inv hsrc]
        exact leftInverse_invFun hV.injective _
    · obtain ⟨y₀, hy₀⟩ := exists_topPoint g (x := a z) (by rw [h₂]; norm_num)
      rw [h₂] at hy₀
      have hl := isLocalDiffeomorphAt_topPoint g (q := ((1 / 2 : ℝ), y₀)) (by norm_num)
      have hli := hl.localInverse_isLocalDiffeomorphAt
      have hsrc := hl.localInverse_mem_source
      have hfix : hl.localInverse (topPoint g (1 / 2, y₀)) = (1 / 2, y₀) :=
        hl.localInverse_left_inv hl.localInverse_mem_target
      rw [hy₀] at hli hsrc hfix
      set q : X → ℝ × N'.carrier := fun y => hl.localInverse (a y)
      have hq : ContMDiffWithinAt I (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ q s z :=
        hli.contMDiffAt.comp_contMDiffWithinAt z ha
      have hqc : ContinuousWithinAt q s z := hq.continuousWithinAt
      have hev : ∀ᶠ y in 𝓝[s] z, 0 ≤ 1 / 2 - (q y).1 ∧ 1 / 2 - (q y).1 < δ ∧
          topPoint g (q y) = a y := by
        have h := hqc.eventually ((isOpen_lt continuous_const continuous_fst).mem_nhds
          (show 1 / 2 - δ < (q z).1 by rw [show q z = _ from hfix]; linarith [hV.width_pos]))
        filter_upwards [hs, h, hcont.eventually (hl.localInverse.open_source.mem_nhds hsrc)]
          with y hy hy' hys
        have he : topPoint g (q y) = a y := hl.localInverse_right_inv hys
        have hh := height_topPoint g (q := q y) (by linarith [hV.width_le])
        rw [he] at hh
        exact ⟨by linarith [hy.2], by linarith, he⟩
      have hval : ∀ y, 0 ≤ 1 / 2 - (q y).1 → 1 / 2 - (q y).1 < δ → topPoint g (q y) = a y →
          invFun ι (a y) = V.outCollar (halfLineMk (1 / 2 - (q y).1), (q y).2) := fun y h0 h1 he => by
        have hc : (halfLineMk (1 / 2 - (q y).1)).1 0 = 1 / 2 - (q y).1 :=
          halfLineCoord_mk_of_nonneg h0
        refine Eq.trans (congrArg (invFun ι) ?_) (leftInverse_invFun hV.injective _)
        rw [hV.outCollar _ (hc.trans_lt h1), hc, sub_sub_cancel, he]
      refine ((V.isLocalDiffeomorph_outCollar _).contMDiffAt.comp_contMDiffWithinAt z
        ((contMDiffWithinAt_halfLineMk_comp (contMDiffWithinAt_const.sub hq.fst)
          (hev.mono fun y hy => hy.1) ?_).prodMk hq.snd)).congr_of_eventuallyEq
          (hev.mono fun y hy => hval y hy.1 hy.2.1 hy.2.2) (hval z ?_ ?_ ?_)
      all_goals rw [show q z = (1 / 2, y₀) from hfix]
      · norm_num
      · norm_num
      · simpa using hV.width_pos
      · exact hy₀
  · obtain ⟨y₀, hy₀⟩ := exists_level_of_height_neg g (x := a z) (by rw [← h₁]; norm_num)
    rw [← h₁] at hy₀
    have hm : (-(1 / 2 : ℝ), y₀) ∈ levelDomain g := .inl (show -(1 / 2 : ℝ) < 0 by norm_num)
    have hl := isLocalDiffeomorphAt_level g hm
    have hli := hl.localInverse_isLocalDiffeomorphAt
    have hsrc := hl.localInverse_mem_source
    have hfix : hl.localInverse (level g (-(1 / 2), y₀)) = (-(1 / 2), y₀) :=
      hl.localInverse_left_inv hl.localInverse_mem_target
    rw [hy₀] at hli hsrc hfix
    set q : X → ℝ × N.carrier := fun y => hl.localInverse (a y)
    have hq : ContMDiffWithinAt I (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ q s z :=
      hli.contMDiffAt.comp_contMDiffWithinAt z ha
    have hqc : ContinuousWithinAt q s z := hq.continuousWithinAt
    have hev : ∀ᶠ y in 𝓝[s] z, 0 ≤ (q y).1 + 1 / 2 ∧ (q y).1 + 1 / 2 < δ ∧
        level g (q y) = a y := by
      have h := hqc.eventually ((isOpen_lt continuous_fst continuous_const).mem_nhds
        (show (q z).1 < δ - 1 / 2 by rw [show q z = _ from hfix]; linarith [hV.width_pos]))
      filter_upwards [hs, h, hcont.eventually (hl.localInverse.open_source.mem_nhds hsrc)]
        with y hy hy' hys
      have he : level g (q y) = a y := hl.localInverse_right_inv hys
      have hh := height_level g (q := q y)
        (.inl (show (q y).1 < 0 by linarith [hV.width_le]))
      rw [he] at hh
      exact ⟨by linarith [hy.1], by linarith, he⟩
    have hval : ∀ y, 0 ≤ (q y).1 + 1 / 2 → (q y).1 + 1 / 2 < δ → level g (q y) = a y →
        invFun ι (a y) = V.inCollar (halfLineMk ((q y).1 + 1 / 2), (q y).2) := fun y h0 h1 he => by
      have hc : (halfLineMk ((q y).1 + 1 / 2)).1 0 = (q y).1 + 1 / 2 :=
        halfLineCoord_mk_of_nonneg h0
      refine Eq.trans (congrArg (invFun ι) ?_) (leftInverse_invFun hV.injective _)
      rw [hV.inCollar _ (hc.trans_lt h1), hc, add_sub_cancel_right, he]
    refine ((V.isLocalDiffeomorph_inCollar _).contMDiffAt.comp_contMDiffWithinAt z
      ((contMDiffWithinAt_halfLineMk_comp (hq.fst.add contMDiffWithinAt_const)
        (hev.mono fun y hy => hy.1) ?_).prodMk hq.snd)).congr_of_eventuallyEq
        (hev.mono fun y hy => hval y hy.1 hy.2.1 hy.2.2) (hval z ?_ ?_ ?_)
    all_goals try simp only [Pi.add_apply]
    all_goals rw [show q z = (-(1 / 2), y₀) from hfix]
    · norm_num
    · norm_num
    · simpa using hV.width_pos
    · exact hy₀

/-- Where the map has injective differential so has its reading. -/
theorem IsBand.injective_mfderivWithin_lift [Nonempty V.carrier] (hV : IsBand g V ι δ)
    {a : X → Carrier g} {s : Set X} {z : X}
    (hs : ∀ y ∈ s, height g (a y) ∈ Icc (-(1 / 2)) (1 / 2)) (hz : z ∈ s)
    (hu : UniqueMDiffWithinAt I s z) (ha : ContMDiffWithinAt I (𝓡 4) ∞ a s z)
    (hinj : Injective (mfderivWithin I (𝓡 4) a s z)) :
    Injective (mfderivWithin I (𝓡∂ 4) (invFun ι ∘ a) s z) := by
  have hl := hV.contMDiffWithinAt_lift (eventually_nhdsWithin_of_forall hs) (hs z hz) ha
  have hd := ((hV.contMDiff.mdifferentiableAt (x := (invFun ι ∘ a) z) (by simp)).hasMFDerivAt
    ).comp_hasMFDerivWithinAt z (hl.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have he : mfderivWithin I (𝓡 4) (ι ∘ (invFun ι ∘ a)) s z = mfderivWithin I (𝓡 4) a s z :=
    mfderivWithin_congr (fun y hy => hV.apply_lift (hs y hy)) (hV.apply_lift (hs z hz))
  intro v w hvw
  refine hinj ?_
  have h := hd.mfderivWithin hu
  rw [he] at h
  rw [h]
  exact congrArg (mfderiv (𝓡∂ 4) (𝓡 4) ι _) hvw

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

end
