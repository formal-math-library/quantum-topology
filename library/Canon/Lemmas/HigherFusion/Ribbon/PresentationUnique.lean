import Canon.Lemmas.HigherFusion.Ribbon.FramedFamily
import Canon.Lemmas.Tangle.CarrierReparam
import Canon.Lemmas.Tangle.FramedIsotopy

/-!
# Two presentations of one framed curve are fixed-end isotopic

Parametrised framed tangles that present the same oriented curve with the same normal field in
the same box have the same numbers of components, differ by a change of parametrisation, and
their framings are joined through the normal field.  So the class of a presentation depends only
on the curve and its normal field.

## Main results

* `HigherFusion.Ribbon.IsPresentation.counts_eq`: the numbers of components agree.
* `HigherFusion.Ribbon.IsPresentation.fixedEndIsotopic`: the presentations are isotopic with
  fixed ends.
-/

open Set Filter Topology Function Metric Module
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace HigherFusion.Ribbon

section Velocity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Set E} {v : E → E}

/-- A curve in `S` has its velocity along the tangent field. -/
theorem exists_smul_eq_deriv (hv : IsTangentField S v) {γ : ℝ → E} {J : Set ℝ} {t : ℝ}
    (hJ : UniqueDiffWithinAt ℝ J t) (ht : t ∈ J) (hγ : DifferentiableAt ℝ γ t)
    (hm : MapsTo γ J S) : ∃ r : ℝ, r • v (γ t) = deriv γ t := by
  obtain ⟨hv0, k, F, hk, ⟨hFc, hsurj, U, hU, hyU, hSU⟩, hFv⟩ := hv.2 _ (hm ht)
  have hkill : fderiv ℝ F (γ t) (deriv γ t) = 0 := by
    have h1 := ((hFc.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t
      hγ.hasDerivAt).hasDerivWithinAt (s := J)
    have hev : F ∘ γ =ᶠ[𝓝[J] t] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hγ.continuousAt (hU.mem_nhds hyU))] with u hu huU
      exact ((Set.ext_iff.1 hSU (γ u)).1 ⟨hm hu, huU⟩).1
    exact hJ.eq_deriv _ h1 ((hasDerivWithinAt_const t J (0 : Fin k → ℝ)).congr_of_eventuallyEq
      hev (((Set.ext_iff.1 hSU (γ t)).1 ⟨hm ht, hyU⟩).1))
  have hdim : finrank ℝ (LinearMap.ker (fderiv ℝ F (γ t)).toLinearMap) = 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ F (γ t)).toLinearMap
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_fin_fun] at h1
    omega
  obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one hdim
    (x := (⟨v (γ t), hFv⟩ : LinearMap.ker (fderiv ℝ F (γ t)).toLinearMap))
    (fun h => hv0 (congrArg Subtype.val h)) ⟨deriv γ t, hkill⟩
  exact ⟨r, congrArg Subtype.val hr⟩

end Velocity

section Segments

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Two fields joined to a third by segments of nowhere tangent vectors have a common margin:
replacing the third by a vector close to it keeps both segments nowhere tangent. -/
theorem exists_segment_margin {P : Type*} [NormedAddCommGroup P] {Q : Set P} (hQ : IsCompact Q)
    {w : P → V} (hw : Continuous w) (hw0 : ∀ p ∈ Q, w p ≠ 0) {ξ η : P → V}
    (hξ : ContinuousOn ξ Q) (hη : ContinuousOn η Q)
    (hseg : ∀ p ∈ Q, ∀ u ∈ segment ℝ (ξ p) (η p), ∀ r : ℝ, u ≠ r • w p) :
    ∃ δ > 0, ∀ p ∈ Q, ∀ m ∈ ball (ξ p) δ, ∀ u ∈ segment ℝ m (η p), ∀ r : ℝ, u ≠ r • w p := by
  let Z : P × ℝ → V := fun q => (1 - q.2) • ξ q.1 + q.2 • η q.1
  have hZ : ContinuousOn Z (Q ×ˢ Icc (0 : ℝ) 1) :=
    ((continuous_const.sub continuous_snd).continuousOn.smul
      (hξ.comp continuousOn_fst fun q hq => hq.1)).add
      (continuous_snd.continuousOn.smul (hη.comp continuousOn_fst fun q hq => hq.1))
  obtain ⟨δ, hδ, hball⟩ := exists_normal_margin (w := fun q : P × ℝ => w q.1)
    (hw.comp continuous_fst) (hQ.prod isCompact_Icc) (fun q hq => hw0 q.1 hq.1) hZ
    fun q hq => hseg q.1 hq.1 _ ⟨1 - q.2, q.2, by linarith [hq.2.2], hq.2.1, by ring, rfl⟩
  refine ⟨δ, hδ, fun p hp m hm u ⟨α, β, hα, hβ, hαβ, hu⟩ => hball (p, β) ⟨hp, hβ, by linarith⟩ u
    ?_⟩
  obtain rfl : α = 1 - β := by linarith
  rw [mem_ball, dist_eq_norm, ← hu]
  show ‖(1 - β) • m + β • η p - ((1 - β) • ξ p + β • η p)‖ < δ
  rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hα]
  calc (1 - β) * ‖m - ξ p‖ ≤ 1 * ‖m - ξ p‖ := by gcongr; linarith
    _ < δ := by rw [one_mul, ← dist_eq_norm]; exact hm

/-- A smooth intermediate field along an arc. -/
theorem exists_middle_arc {w ξ η η' : ℝ → V} {e : V} (hw : Continuous w)
    (hw0 : ∀ t ∈ Icc (0 : ℝ) 1, w t ≠ 0) (hξ : ContinuousOn ξ (Icc 0 1))
    (hη : Continuous η) (hη' : Continuous η') (h0 : ξ 0 = e) (h1 : ξ 1 = e)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ segment ℝ (ξ t) (η t), ∀ r : ℝ, u ≠ r • w t)
    (hseg' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ segment ℝ (ξ t) (η' t), ∀ r : ℝ, u ≠ r • w t) :
    ∃ μ : ℝ → V, ContDiff ℝ ∞ μ ∧ μ 0 = e ∧ μ 1 = e ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, μ t ≠ r • w t ∧
        (∀ u ∈ segment ℝ (μ t) (η t), u ≠ r • w t) ∧
        ∀ u ∈ segment ℝ (μ t) (η' t), u ≠ r • w t := by
  obtain ⟨δ, hδ, hb⟩ := exists_segment_margin isCompact_Icc hw hw0 hξ hη.continuousOn hseg
  obtain ⟨δ', hδ', hb'⟩ := exists_segment_margin isCompact_Icc hw hw0 hξ hη'.continuousOn hseg'
  obtain ⟨μ, hμ, hμe, hμd⟩ := exists_smooth_approx isCompact_Icc
    (B := ({0, 1} : Set ℝ)) (((Set.finite_singleton (1 : ℝ)).insert 0).isClosed) hξ
    (e := fun _ => e) contDiff_const
    (fun t ht => by rcases ht.2 with rfl | rfl <;> assumption) (lt_min hδ hδ')
  refine ⟨μ, hμ, hμe 0 ⟨left_mem_Icc.2 zero_le_one, .inl rfl⟩,
    hμe 1 ⟨right_mem_Icc.2 zero_le_one, .inr rfl⟩, fun t ht r => ?_⟩
  have hm : μ t ∈ ball (ξ t) δ := (hμd t ht).trans_le (min_le_left _ _)
  exact ⟨hb t ht _ hm _ (left_mem_segment ℝ _ _) r, fun u hu => hb t ht _ hm u hu r,
    fun u hu => hb' t ht _ ((hμd t ht).trans_le (min_le_right _ _)) u hu r⟩

/-- A smooth intermediate field along a closed curve. -/
theorem exists_middle_circle {w ξ η η' : ℝ → V} (hw : Continuous w) (hw0 : ∀ t, w t ≠ 0)
    (hwp : Periodic w 1) (hξ : Continuous ξ) (hξp : Periodic ξ 1) (hη : Continuous η)
    (hηp : Periodic η 1) (hη' : Continuous η') (hηp' : Periodic η' 1)
    (hseg : ∀ t, ∀ u ∈ segment ℝ (ξ t) (η t), ∀ r : ℝ, u ≠ r • w t)
    (hseg' : ∀ t, ∀ u ∈ segment ℝ (ξ t) (η' t), ∀ r : ℝ, u ≠ r • w t) :
    ∃ μ : ℝ → V, ContDiff ℝ ∞ μ ∧ Periodic μ 1 ∧ ∀ t, ∀ r : ℝ, μ t ≠ r • w t ∧
      (∀ u ∈ segment ℝ (μ t) (η t), u ≠ r • w t) ∧
      ∀ u ∈ segment ℝ (μ t) (η' t), u ≠ r • w t := by
  obtain ⟨δ, hδ, hb⟩ := exists_segment_margin (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) hw
    (fun t _ => hw0 t) hξ.continuousOn hη.continuousOn fun t _ => hseg t
  obtain ⟨δ', hδ', hb'⟩ := exists_segment_margin (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) hw
    (fun t _ => hw0 t) hξ.continuousOn hη'.continuousOn fun t _ => hseg' t
  obtain ⟨μ₀, hμ₀, -, hμd⟩ := exists_smooth_approx (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    isClosed_empty hξ.continuousOn (contDiff_const (c := (0 : V))) (fun p hp => hp.2.elim)
    (lt_min hδ hδ')
  let μ : ℝ → V := fun t => periodicBlend (fun p => μ₀ p.2) ((0 : ℝ), t)
  have hμs : ContDiff ℝ ∞ μ :=
    (contDiff_periodicBlend (hμ₀.comp contDiff_snd)).comp (contDiff_prodMk_right 0)
  have hper : ∀ {f : ℝ → V}, Periodic f 1 → ∀ t, f (Int.fract t) = f t := fun {f} hf t => by
    rw [← Int.self_sub_floor]
    simpa using hf.sub_int_mul_eq (x := t) ⌊t⌋
  refine ⟨μ, hμs, fun t => ?_, fun t r => ?_⟩
  · show periodicBlend _ _ = periodicBlend _ _
    simp only [periodicBlend, Int.fract_add_one]
  · have h0 := Int.fract_nonneg t
    have h1 := (Int.fract_lt_one t).le
    have hI : Int.fract t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, h1⟩
    have hin : μ t ∈ ball (ξ (Int.fract t)) (min δ δ') := by
      refine (convex_ball _ _) (hμd _ hI) ?_
        (sub_nonneg.2 (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _)
        (sub_add_cancel 1 _)
      have h := hμd (Int.fract t - 1) ⟨by linarith, by linarith⟩
      rw [← hξp (Int.fract t - 1), sub_add_cancel] at h
      exact h
    have hm : μ t ∈ ball (ξ (Int.fract t)) δ :=
      Metric.ball_subset_ball (min_le_left _ _) hin
    have hm' : μ t ∈ ball (ξ (Int.fract t)) δ' :=
      Metric.ball_subset_ball (min_le_right _ _) hin
    rw [← hper hwp t, ← hper hηp t, ← hper hηp' t]
    exact ⟨hb _ hI _ hm _ (left_mem_segment ℝ _ _) r, fun u hu => hb _ hI _ hm u hu r,
      fun u hu => hb' _ hI _ hm' u hu r⟩

end Segments

namespace IsPresentation

variable {a c a' c' : ℕ} {S : Set EuclideanThree} {W H : ℝ}
  {v ν : EuclideanThree → EuclideanThree}

/-- The arcs of a presentation lie in the curve. -/
theorem arc_mem {T : FramedTangleB a c} (h : IsPresentation T S W H v ν) (i : Fin a) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : toBox.symm (T.arc i t) ∈ S ∩ height ⁻¹' Icc 0 H := by
  have hm : T.arc i t ∈ T.carrier := .inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
  rw [h.carrier_eq] at hm
  obtain ⟨x, hx, e⟩ := hm
  rw [← e, toBox.symm_apply_apply]
  exact hx

/-- The closed curves of a presentation lie in the curve. -/
theorem circle_mem {T : FramedTangleB a c} (h : IsPresentation T S W H v ν) (j : Fin c) (t : ℝ) :
    toBox.symm (T.circle j t) ∈ S ∩ height ⁻¹' Icc 0 H := by
  have hm : T.circle j t ∈ T.carrier := .inr (mem_iUnion.2 ⟨j, mem_range_self t⟩)
  rw [h.carrier_eq] at hm
  obtain ⟨x, hx, e⟩ := hm
  rw [← e, toBox.symm_apply_apply]
  exact hx

/-- The velocity of an arc is a positive multiple of the field. -/
theorem arc_velocity {T : FramedTangleB a c} (h : IsPresentation T S W H v ν)
    (hv : IsTangentField S v) (i : Fin a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ r : ℝ, 0 < r ∧ deriv (T.arc i) t = r • toBox (v (toBox.symm (T.arc i t))) := by
  have hd := (T.arc_contDiff i).differentiable (by simp) t
  obtain ⟨r, hr⟩ := exists_smul_eq_deriv hv (γ := fun u => toBox.symm (T.arc i u))
    (uniqueDiffOn_Icc zero_lt_one t ht) ht (toBox.symm.differentiableAt.comp t hd)
    fun u hu => (h.arc_mem i hu).1
  have e : deriv (fun u => toBox.symm (T.arc i u)) t = toBox.symm (deriv (T.arc i) t) :=
    (toBox.symm.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv
  rw [e] at hr
  refine ⟨r, ?_, ?_⟩
  · have hf := h.arc_forward i t ht
    rw [← hr, real_inner_smul_left] at hf
    exact pos_of_mul_pos_left hf real_inner_self_nonneg
  · rw [← map_smul, hr, toBox.apply_symm_apply]

/-- The velocity of a closed curve is a positive multiple of the field. -/
theorem circle_velocity {T : FramedTangleB a c} (h : IsPresentation T S W H v ν)
    (hv : IsTangentField S v) (j : Fin c) (t : ℝ) :
    ∃ r : ℝ, 0 < r ∧ deriv (T.circle j) t = r • toBox (v (toBox.symm (T.circle j t))) := by
  have hd := (T.circle_contDiff j).differentiable (by simp) t
  obtain ⟨r, hr⟩ := exists_smul_eq_deriv hv (γ := fun u => toBox.symm (T.circle j u))
    uniqueDiffWithinAt_univ (mem_univ t) (toBox.symm.differentiableAt.comp t hd)
    fun u _ => (h.circle_mem j u).1
  have e : deriv (fun u => toBox.symm (T.circle j u)) t = toBox.symm (deriv (T.circle j) t) :=
    (toBox.symm.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv
  rw [e] at hr
  refine ⟨r, ?_, ?_⟩
  · have hf := h.circle_forward j t
    rw [← hr, real_inner_smul_left] at hf
    exact pos_of_mul_pos_left hf real_inner_self_nonneg
  · rw [← map_smul, hr, toBox.apply_symm_apply]

/-- Two presentations of one curve have as many arcs and as many closed curves. -/
theorem counts_eq {T : FramedTangleB a c} {T' : FramedTangleB a' c'}
    (h : IsPresentation T S W H v ν) (h' : IsPresentation T' S W H v ν) : a = a' ∧ c = c' := by
  classical
  have hc : T.carrier = T'.carrier := h.carrier_eq.trans h'.carrier_eq.symm
  have key : ∀ {a c a' c' : ℕ} {T : TangleB a c} {T' : TangleB a' c'}, T.width = T'.width →
      T.height = T'.height → T.carrier = T'.carrier → a ≤ a' ∧ c ≤ c' := by
    intro a c a' c' T T' hw hh hc
    choose f hf using fun m => TangleB.exists_component_eq hc m
    have hinj : Injective f := fun m m' e => by
      obtain ⟨x, hx⟩ := T.component_nonempty m
      exact T.eq_of_component_inter_nonempty ⟨x, hx, by rw [← hf m', ← e, hf m]; exact hx⟩
    have hl : ∀ i, ∃ i', f (.inl i) = .inl i' := fun i => by
      rcases hfi : f (.inl i) with i' | j'
      · exact ⟨i', rfl⟩
      · exfalso
        have h0 : T.arc i 0 ∈ T'.component (f (.inl i)) :=
          (hf _).symm ▸ ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
        rw [hfi] at h0
        obtain ⟨t, ht⟩ := h0
        have hbox := T'.circle_mem_openBox j' t
        rw [ht, ← hw, ← hh] at hbox
        exact TangleB.notMem_endLines_of_mem_openBox hbox (T.arc_zero_mem i)
    have hr : ∀ j, ∃ j', f (.inr j) = .inr j' := fun j => by
      rcases hfj : f (.inr j) with i' | j'
      · exfalso
        have h0 : T'.arc i' 0 ∈ T.component (.inr j) := by
          rw [← hf, hfj]; exact ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
        obtain ⟨t, ht⟩ := h0
        have hbox := T.circle_mem_openBox j t
        rw [ht, hw, hh] at hbox
        exact TangleB.notMem_endLines_of_mem_openBox hbox (T'.arc_zero_mem i')
      · exact ⟨j', rfl⟩
    choose g hg using hl
    choose k hk using hr
    refine ⟨?_, ?_⟩
    · simpa using Fintype.card_le_of_injective g fun i i' e =>
        Sum.inl_injective (hinj (by rw [hg, hg, e]))
    · simpa using Fintype.card_le_of_injective k fun i i' e =>
        Sum.inr_injective (hinj (by rw [hk, hk, e]))
  have hw : T.width = T'.width := h.width_eq.trans h'.width_eq.symm
  have hh : T.height = T'.height := h.height_eq.trans h'.height_eq.symm
  exact ⟨le_antisymm (key hw hh hc).1 (key hw.symm hh.symm hc.symm).1,
    le_antisymm (key hw hh hc).2 (key hw.symm hh.symm hc.symm).2⟩

/-- Two presentations of one curve differ by a change of parametrisation of the curves. -/
theorem isReparam {T T' : FramedTangleB a c} (h : IsPresentation T S W H v ν)
    (h' : IsPresentation T' S W H v ν) (hv : IsTangentField S v) :
    T.toTangleB.IsReparam T'.toTangleB := by
  have hw : T.width = T'.width := h.width_eq.trans h'.width_eq.symm
  have hh : T.height = T'.height := h.height_eq.trans h'.height_eq.symm
  have hsub : ∀ {T T' : FramedTangleB a c}, IsPresentation T S W H v ν →
      IsPresentation T' S W H v ν → T.orientedCarrier ⊆ T'.orientedCarrier := by
    intro T T' h h' q hq
    obtain ⟨x, hx, r, hr, rfl⟩ : ∃ x, x ∈ T.carrier ∧ ∃ r : ℝ, 0 < r ∧
        q = (x, r • toBox (v (toBox.symm x))) := by
      rcases hq with ⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩
      · obtain ⟨r, hr, e⟩ := h.arc_velocity hv i ht
        exact ⟨_, .inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩), k * r, mul_pos hk hr,
          by rw [e, smul_smul]⟩
      · obtain ⟨r, hr, e⟩ := h.circle_velocity hv j t
        exact ⟨_, .inr (mem_iUnion.2 ⟨j, mem_range_self t⟩), k * r, mul_pos hk hr,
          by rw [e, smul_smul]⟩
    rw [h.carrier_eq, ← h'.carrier_eq] at hx
    rcases hx with hx | hx
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨s, hs, e⟩ := h'.arc_velocity hv i ht
      exact .inl ⟨i, t, ht, r / s, div_pos hr hs, by
        rw [e, smul_smul, div_mul_cancel₀ _ hs.ne']⟩
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨s, hs, e⟩ := h'.circle_velocity hv j t
      exact .inr ⟨j, t, r / s, div_pos hr hs, by rw [e, smul_smul, div_mul_cancel₀ _ hs.ne']⟩
  exact TangleB.isReparam_of_orientedCarrier_eq hw hh ((hsub h h').antisymm (hsub h' h))

/-- **Two presentations are fixed-end isotopic.** -/
theorem fixedEndIsotopic {T T' : FramedTangleB a c} (h : IsPresentation T S W H v ν)
    (h' : IsPresentation T' S W H v ν) (hv : IsTangentField S v) (hν : ContinuousOn ν S)
    (hend : ∀ x ∈ S, height x = 0 ∨ height x = H → ν x = endVector) :
    T.FixedEndIsotopic T' := by
  classical
  obtain ⟨σ, τ, φ, ψ, hvia⟩ := h.isReparam h' hv
  have harcd : ∀ i, Continuous (deriv (T.arc i)) := fun i =>
    (T.arc_contDiff i).continuous_deriv (by simp)
  have hcd : ∀ j, Continuous (deriv (T.circle j)) := fun j =>
    (T.circle_contDiff j).continuous_deriv (by simp)
  have hface : ∀ i, toBox (ν (toBox.symm (T.arc i 0))) = (0, -1, 0) ∧
      toBox (ν (toBox.symm (T.arc i 1))) = (0, -1, 0) := fun i => by
    constructor <;>
    · rw [← toBox_endVector]
      refine congrArg toBox (hend _ (h.arc_mem i (by simp)).1 ?_)
      rw [← toBox_snd_snd, toBox.apply_symm_apply, ← h.height_eq]
      first | exact (T.arc_zero_mem i).2.2.2 | exact (T.arc_one_mem i).2.2.2
  let FA : Fin a → ℝ → ℝ × ℝ × ℝ := fun i t => T'.arcFrame (σ i) (invFun (φ i) t)
  let FC : Fin c → ℝ → ℝ × ℝ × ℝ := fun j t => T'.circleFrame (τ j) (invFun (ψ j) t)
  have hφd : ∀ i, TangleB.IsIncrDiffeo (φ i) := hvia.arc_diffeo
  have hψd : ∀ j, TangleB.IsIncrDiffeo (ψ j) := hvia.circle_diffeo
  have hinv : ∀ i, invFun (φ i) 0 = 0 ∧ invFun (φ i) 1 = 1 := fun i => ⟨by
    conv_lhs => rw [← hvia.arc_zero i]
    exact (hφd i).invFun_apply 0, by
    conv_lhs => rw [← hvia.arc_one i]
    exact (hφd i).invFun_apply 1⟩
  -- the segments from the normal field to the pulled-back frames of the second tangle
  have hA' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ segment ℝ (toBox (ν (toBox.symm (T.arc i t))))
      (FA i t), ∀ r : ℝ, u ≠ r • deriv (T.arc i) t := by
    intro i t ht u hu r e
    have hmem := (hφd i).invFun.mem_Icc (hinv i).1 (hinv i).2 ht
    have he : T'.arc (σ i) (invFun (φ i) t) = T.arc i t := by
      rw [hvia.arc_eq i hmem, (hφd i).apply_invFun]
    obtain ⟨p, hp, ep⟩ := h.arc_velocity hv i ht
    obtain ⟨q, hq, eq⟩ := h'.arc_velocity hv (σ i) hmem
    have h2 := h'.arc_frame (σ i) _ hmem u (by rw [he]; exact hu) (r * p / q)
    rw [he] at eq
    exact h2 (by rw [e, ep, eq, smul_smul, smul_smul, div_mul_cancel₀ _ hq.ne'])
  have hC' : ∀ j t, ∀ u ∈ segment ℝ (toBox (ν (toBox.symm (T.circle j t)))) (FC j t),
      ∀ r : ℝ, u ≠ r • deriv (T.circle j) t := by
    intro j t u hu r e
    have he : T'.circle (τ j) (invFun (ψ j) t) = T.circle j t := by
      rw [hvia.circle_eq j, (hψd j).apply_invFun]
    obtain ⟨p, hp, ep⟩ := h.circle_velocity hv j t
    obtain ⟨q, hq, eq⟩ := h'.circle_velocity hv (τ j) (invFun (ψ j) t)
    have h2 := h'.circle_frame (τ j) (invFun (ψ j) t) u (by rw [he]; exact hu) (r * p / q)
    rw [he] at eq
    exact h2 (by rw [e, ep, eq, smul_smul, smul_smul, div_mul_cancel₀ _ hq.ne'])
  choose μ hμ hμ0 hμ1 hμn using fun i => exists_middle_arc
    (ξ := fun t => toBox (ν (toBox.symm (T.arc i t)))) (harcd i) (T.arc_deriv_ne_zero i)
    (toBox.continuous.comp_continuousOn (hν.comp
      (toBox.symm.continuous.comp (T.arc_contDiff i).continuous).continuousOn
      fun t ht => (h.arc_mem i ht).1))
    (T.arcFrame_contDiff i).continuous
    ((T'.arcFrame_contDiff (σ i)).continuous.comp (hφd i).invFun.contDiff.continuous)
    (hface i).1 (hface i).2 (h.arc_frame i) (hA' i)
  have hdper : ∀ j, Periodic (deriv (T.circle j)) 1 := fun j t => by
    rw [← deriv_comp_add_const (f := T.circle j) 1 t]
    exact congrArg (fun f => deriv f t) (funext (T.circle_periodic j))
  have hψp : ∀ j t, invFun (ψ j) (t + 1) = invFun (ψ j) t + 1 := fun j =>
    (hψd j).invFun_add_one (hvia.circle_add_one j)
  choose ρ hρ hρp hρn using fun j => exists_middle_circle
    (ξ := fun t => toBox (ν (toBox.symm (T.circle j t)))) (hcd j) (T.circle_deriv_ne_zero j)
    (hdper j)
    (toBox.continuous.comp (hν.comp_continuous
      (toBox.symm.continuous.comp (T.circle_contDiff j).continuous)
      fun t => (h.circle_mem j t).1))
    (fun t => by simp only [T.circle_periodic j t])
    (T.circleFrame_contDiff j).continuous (T.circleFrame_periodic j)
    ((T'.circleFrame_contDiff (τ j)).continuous.comp (hψd j).invFun.contDiff.continuous)
    (fun t => by simp only [comp_apply, hψp, T'.circleFrame_periodic (τ j) _])
    (h.circle_frame j) (hC' j)
  let M : FramedTangleB a c :=
    { T.toTangleB with
      arcFrame := μ
      circleFrame := ρ
      arcFrame_not_tangent := fun i t ht r => (hμn i t ht r).1
      arcFrame_zero := hμ0
      arcFrame_one := hμ1
      arcFrame_contDiff := hμ
      circleFrame_not_tangent := fun j t r => (hρn j t r).1
      circleFrame_periodic := hρp
      circleFrame_contDiff := hρ }
  let T₂ : FramedTangleB a c :=
    { T.toTangleB with
      arcFrame := FA
      circleFrame := FC
      arcFrame_not_tangent := fun i t ht r =>
        hA' i t ht _ (right_mem_segment ℝ _ _) r
      arcFrame_zero := fun i => by
        show T'.arcFrame (σ i) (invFun (φ i) 0) = _
        rw [(hinv i).1, T'.arcFrame_zero]
      arcFrame_one := fun i => by
        show T'.arcFrame (σ i) (invFun (φ i) 1) = _
        rw [(hinv i).2, T'.arcFrame_one]
      arcFrame_contDiff := fun i => (T'.arcFrame_contDiff _).comp (hφd i).invFun.contDiff
      circleFrame_not_tangent := fun j t r => hC' j t _ (right_mem_segment ℝ _ _) r
      circleFrame_periodic := fun j t => by
        show T'.circleFrame (τ j) (invFun (ψ j) (t + 1)) = _
        rw [hψp, T'.circleFrame_periodic]
      circleFrame_contDiff := fun j => (T'.circleFrame_contDiff _).comp
        (hψd j).invFun.contDiff }
  have hseg : ∀ {x y : ℝ × ℝ × ℝ} {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      x + s • (y - x) ∈ segment ℝ x y := fun {x y s} hs =>
    ⟨1 - s, s, by linarith [hs.2], hs.1, by ring, by rw [smul_sub, sub_smul, one_smul]; abel⟩
  have h1 : T.FixedEndIsotopic M := FramedTangleB.fixedEndIsotopic_of_segment rfl
    (fun i t ht s hs r => (hμn i t ht r).2.1 _ (by
      rw [segment_symm]
      exact hseg hs))
    fun j t s hs r => (hρn j t r).2.1 _ (by
      rw [segment_symm]
      exact hseg hs)
  have h2 : M.FixedEndIsotopic T₂ := FramedTangleB.fixedEndIsotopic_of_segment rfl
    (fun i t ht s hs r => (hμn i t ht r).2.2 _ (hseg hs))
    fun j t s hs r => (hρn j t r).2.2 _ (hseg hs)
  have h3 : T₂.IsReparam T' := ⟨σ, τ, φ, ψ, hvia, fun i t _ => by
      show T'.arcFrame (σ i) t = T'.arcFrame (σ i) (invFun (φ i) (φ i t))
      rw [(hφd i).invFun_apply], fun j t => by
      show T'.circleFrame (τ j) t = T'.circleFrame (τ j) (invFun (ψ j) (ψ j t))
      rw [(hψd j).invFun_apply]⟩
  exact (h1.trans h2).trans h3.fixedEndIsotopic

end IsPresentation

end HigherFusion.Ribbon
