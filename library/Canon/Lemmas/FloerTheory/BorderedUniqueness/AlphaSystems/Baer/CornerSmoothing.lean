/-
A homeomorphism of the plane which smooths the corners of the cells of a frame.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.CornerFlattening
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.CornerFrame
import Canon.Lemmas.Jordan.PlaneCurve
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Smoothing the corners

The flattenings of the four corners, read in the translates of the chart of a frame, form one
homeomorphism of the plane which is smooth off the corners and makes the two segments at each
corner into a smooth curve.

## Main results

* `FloerTheory.BorderedUniqueness.Baer.CornerFrame.exists_smoothing`.
-/

open Set Filter Topology Metric Complex
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FloerTheory.BorderedUniqueness.Baer.CornerFrame

variable (K : CornerFrame)

/-- The chart moved to a corner, with its inverse. -/
private theorem exists_cornerChart (c : ℂ) :
    ∃ g : OpenPartialHomeomorph ℂ ℂ, g.source = ball 0 1 ∧
      (∀ a, g a = c + K.chart a) ∧ ContDiffOn ℝ ∞ g g.source ∧
      (∀ z ∈ g.target, ContDiffAt ℝ ∞ g.symm z) ∧
      (∀ z ∈ g.target, Function.Injective (fderiv ℝ g.symm z)) := by
  have hcont : ContinuousOn (fun a => c + K.chart a) (ball 0 1) :=
    continuousOn_const.add K.smooth.continuousOn
  have hderiv : ∀ a ∈ ball (0 : ℂ) 1, ∃ e : ℂ ≃L[ℝ] ℂ,
      HasStrictFDerivAt (fun a => c + K.chart a) (e : ℂ →L[ℝ] ℂ) a := fun a ha =>
    ⟨(LinearEquiv.ofInjectiveEndo _ (show Function.Injective (fderiv ℝ K.chart a).toLinearMap from
        K.injective_fderiv a ha)).toContinuousLinearEquiv,
      (((K.smooth.contDiffAt (isOpen_ball.mem_nhds ha)).hasStrictFDerivAt (by simp)).const_add
        c).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)⟩
  have hinj : InjOn (fun a => c + K.chart a) (ball 0 1) := fun a ha b hb e =>
    K.inj a ha b hb (by rw [add_left_cancel e, sub_self]; exact zero_mem _)
  have hopen : ∀ a ∈ ball (0 : ℂ) 1, ∀ s ∈ 𝓝 a,
      (fun a => c + K.chart a) '' s ∈ 𝓝 (c + K.chart a) := fun a ha s hs => by
    obtain ⟨e, he⟩ := hderiv a ha
    exact he.map_nhds_eq_of_equiv ▸ image_mem_map hs
  set g := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hinj.toPartialEquiv (fun a => c + K.chart a) (ball 0 1)) hcont
    (fun U hU => by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨x, hx, rfl⟩
      have h1 : Subtype.val '' U ∈ 𝓝 (x : ℂ) :=
        (isOpen_ball.isOpenMap_subtype_val U hU).mem_nhds ⟨x, hx, rfl⟩
      have := hopen x x.2 _ h1
      rwa [image_image] at this) isOpen_ball
  refine ⟨g, rfl, fun a => rfl, contDiffOn_const.add K.smooth, fun z hz => ?_, fun z hz => ?_⟩
  · have ha : g.symm z ∈ ball (0 : ℂ) 1 := g.map_target hz
    obtain ⟨e, he⟩ := hderiv _ ha
    exact g.contDiffAt_symm (f₀' := e) hz he.hasFDerivAt
      (contDiffAt_const.add (K.smooth.contDiffAt (isOpen_ball.mem_nhds ha)))
  · have ha : g.symm z ∈ ball (0 : ℂ) 1 := g.map_target hz
    obtain ⟨e, he⟩ := hderiv _ ha
    rw [(g.hasFDerivAt_symm hz (show HasFDerivAt g (e : ℂ →L[ℝ] ℂ) (g.symm z) from
      he.hasFDerivAt)).fderiv]
    exact e.symm.injective

/-- **The smoothing.** -/
theorem exists_smoothing : ∃ Φ : ℂ ≃ₜ ℂ,
    (∀ p, Φ (corner p) = corner p) ∧
    (∀ z, z ∉ range corner → ContDiffAt ℝ ∞ Φ z ∧ ContDiffAt ℝ ∞ Φ.symm (Φ z)) ∧
    ∀ (p : Bool × Bool) (J : Set ℂ), (∀ᶠ z in 𝓝 (corner p), z ∈ J ↔ z ∈ K.rays p) →
      PlaneCurve.IsCurveAt (Φ '' J) (corner p) := by
  classical
  have hne : ∀ p : Bool × Bool,
      exp ((K.angle 0 p.1 : ℂ) * I) ≠ exp ((K.angle 1 p.2 : ℂ) * I) := fun p e => by
    have := K.angle_inj (a₁ := (0, p.1)) (a₂ := (1, p.2)) e
    simp at this
  choose φ hout hφ0 hφn hφs u hu hline using fun p =>
    exists_flattening (hne p) (ρ := 1 / 2) (by norm_num)
  choose g hgs hg hgsm hgi hgd using fun p => K.exists_cornerChart (corner p)
  have hdisj : ∀ p q, ∀ z ∈ (g p).target, z ∈ (g q).target → p = q := fun p q z hp hq => by
    have ha := (g p).map_target hp
    have hb := (g q).map_target hq
    rw [hgs] at ha hb
    have h1 := (g p).right_inv hp
    have h2 := (g q).right_inv hq
    rw [hg] at h1 h2
    have hl : K.chart ((g p).symm z) - K.chart ((g q).symm z) ∈ lattice := by
      rw [show K.chart ((g p).symm z) - K.chart ((g q).symm z) = corner q - corner p by
        linear_combination h1 - h2]
      exact sub_mem (corner_mem_lattice q) (corner_mem_lattice p)
    have e := K.inj _ ha _ hb hl
    rw [e] at h1
    exact corner_injective (add_right_cancel (h1.trans h2.symm))
  -- the flattenings keep the discs
  have hball : ∀ p (r : ℝ) a, a ∈ ball (0 : ℂ) r → φ p a ∈ ball (0 : ℂ) r ∧
      (φ p).symm a ∈ ball (0 : ℂ) r := fun p r a ha => by
    rw [mem_ball_zero_iff] at ha ⊢
    refine ⟨by rwa [hφn], mem_ball_zero_iff.2 ?_⟩
    rwa [← hφn p, (φ p).apply_symm_apply]
  let M : (Bool × Bool → ℂ → ℂ) → ℂ → ℂ := fun ψ z =>
    if hz : ∃ p, z ∈ (g p).target then g hz.choose (ψ hz.choose ((g hz.choose).symm z)) else z
  have hM : ∀ ψ p z, z ∈ (g p).target → M ψ z = g p (ψ p ((g p).symm z)) := fun ψ p z hz => by
    have hex : ∃ q, z ∈ (g q).target := ⟨p, hz⟩
    simp only [M, dif_pos hex]
    rw [hdisj _ _ z hex.choose_spec hz]
  -- away from the discs nothing moves
  let S : Set ℂ := ⋃ p, g p '' closedBall 0 (1 / 2)
  have hS : IsClosed S := (isCompact_iUnion fun p => (isCompact_closedBall (0 : ℂ) _
    ).image_of_continuousOn ((g p).continuousOn.mono (by
      rw [hgs]; exact closedBall_subset_ball (by norm_num)))).isClosed
  have hid : ∀ ψ : Bool × Bool → ℂ → ℂ, (∀ p a, 1 / 2 ≤ ‖a‖ → ψ p a = a) → ∀ z, z ∉ S →
      M ψ z = z := fun ψ hψ z hz => by
    by_cases hex : ∃ p, z ∈ (g p).target
    · obtain ⟨p, hp⟩ := hex
      rw [hM ψ p z hp, hψ p _ ?_, (g p).right_inv hp]
      by_contra! hlt
      exact hz (mem_iUnion.2 ⟨p, _, mem_closedBall_zero_iff.2 hlt.le, (g p).right_inv hp⟩)
    · simp only [M, dif_neg hex]
  have hSt : ∀ z ∈ S, ∃ p, z ∈ (g p).target := fun z hz => by
    obtain ⟨p, a, ha, rfl⟩ := mem_iUnion.1 hz
    exact ⟨p, (g p).map_source (by rw [hgs]; exact closedBall_subset_ball (by norm_num) ha)⟩
  let Φ₁ := M fun p => φ p
  let Φ₂ := M fun p => (φ p).symm
  have hout' : ∀ p a, 1 / 2 ≤ ‖a‖ → (φ p).symm a = a := fun p a ha =>
    (φ p).injective (by rw [(φ p).apply_symm_apply, hout p a ha])
  have hinv : ∀ ψ χ : Bool × Bool → ℂ → ℂ, (∀ p a, 1 / 2 ≤ ‖a‖ → ψ p a = a) →
      (∀ p a, 1 / 2 ≤ ‖a‖ → χ p a = a) → (∀ p a, a ∈ ball (0 : ℂ) 1 → χ p a ∈ ball (0 : ℂ) 1) →
      (∀ p a, ψ p (χ p a) = a) → ∀ z, M ψ (M χ z) = z := fun ψ χ hψ hχ hb hψχ z => by
    by_cases hex : ∃ p, z ∈ (g p).target
    · obtain ⟨p, hp⟩ := hex
      have hm : χ p ((g p).symm z) ∈ (g p).source := by
        rw [hgs]; exact hb p _ (hgs p ▸ (g p).map_target hp)
      rw [hM χ p z hp, hM ψ p _ ((g p).map_source hm), (g p).left_inv hm, hψχ,
        (g p).right_inv hp]
    · have hzS : z ∉ S := fun h => hex (hSt z h)
      rw [hid χ hχ z hzS, hid ψ hψ z hzS]
  have hcs : ∀ ψ : Bool × Bool → ℂ → ℂ, (∀ p, Continuous (ψ p)) →
      (∀ p a, a ∈ ball (0 : ℂ) 1 → ψ p a ∈ ball (0 : ℂ) 1) →
      (∀ p a, 1 / 2 ≤ ‖a‖ → ψ p a = a) → ∀ z, ContinuousAt (M ψ) z ∧
        ((∀ p a, a ≠ 0 → ContDiffAt ℝ ∞ (ψ p) a) → z ∉ range corner →
          ContDiffAt ℝ ∞ (M ψ) z) := fun ψ hψc hψb hψ z => by
    by_cases hex : ∃ p, z ∈ (g p).target
    · obtain ⟨p, hp⟩ := hex
      have heq : M ψ =ᶠ[𝓝 z] fun y => g p (ψ p ((g p).symm y)) := by
        filter_upwards [(g p).open_target.mem_nhds hp] with y hy using hM ψ p y hy
      have hm : ψ p ((g p).symm z) ∈ (g p).source := by
        rw [hgs]; exact hψb p _ (hgs p ▸ (g p).map_target hp)
      refine ⟨ContinuousAt.congr (ContinuousAt.comp (g := g p) (f := fun y => ψ p ((g p).symm y))
        (x := z) ((g p).continuousAt hm) (ContinuousAt.comp (g := ψ p) (f := (g p).symm) (x := z)
          (hψc p).continuousAt ((g p).continuousAt_symm hp))) heq.symm, fun hs hzc => ?_⟩
      have ha : (g p).symm z ≠ 0 := fun e => hzc ⟨p, by
        rw [← (g p).right_inv hp, e, hg, K.map_zero, add_zero]⟩
      exact (((hgsm p).contDiffAt ((g p).open_source.mem_nhds hm)).comp z
        ((hs p _ ha).comp z (hgi p z hp))).congr_of_eventuallyEq heq
    · have hzS : z ∉ S := fun h => hex (hSt z h)
      have heq : M ψ =ᶠ[𝓝 z] id := by
        filter_upwards [hS.isOpen_compl.mem_nhds hzS] with y hy using hid ψ hψ y hy
      exact ⟨continuousAt_id.congr heq.symm, fun _ _ => contDiffAt_id.congr_of_eventuallyEq heq⟩
  have h21 : ∀ z, Φ₂ (Φ₁ z) = z := hinv _ _ hout' hout (fun p a ha => (hball p 1 a ha).1)
    fun p a => (φ p).symm_apply_apply a
  have h12 : ∀ z, Φ₁ (Φ₂ z) = z := hinv _ _ hout hout' (fun p a ha => (hball p 1 a ha).2)
    fun p a => (φ p).apply_symm_apply a
  have h1 := hcs (fun p => φ p) (fun p => (φ p).continuous) (fun p a ha => (hball p 1 a ha).1) hout
  have h2 := hcs (fun p => (φ p).symm) (fun p => (φ p).symm.continuous)
    (fun p a ha => (hball p 1 a ha).2) hout'
  let Φ : ℂ ≃ₜ ℂ :=
    { toFun := Φ₁
      invFun := Φ₂
      left_inv := h21
      right_inv := h12
      continuous_toFun := continuous_iff_continuousAt.2 fun z => (h1 z).1
      continuous_invFun := continuous_iff_continuousAt.2 fun z => (h2 z).1 }
  have h0 : ∀ p, g p 0 = corner p := fun p => by rw [hg, K.map_zero, add_zero]
  have hct : ∀ p, corner p ∈ (g p).target := fun p =>
    h0 p ▸ (g p).map_source (by rw [hgs]; exact mem_ball_self one_pos)
  have hfix : ∀ p, Φ (corner p) = corner p := fun p => by
    show Φ₁ (corner p) = _
    rw [show Φ₁ (corner p) = g p (φ p ((g p).symm (corner p))) from hM (fun q => φ q) p _ (hct p)]
    rw [show (g p).symm (corner p) = 0 by
      rw [← h0 p, (g p).left_inv (by rw [hgs]; exact mem_ball_self one_pos)], hφ0, h0]
  refine ⟨Φ, hfix, fun z hz => ⟨(h1 z).2 (fun p a ha => (hφs p a ha).1) hz,
    (h2 (Φ z)).2 (fun p a ha => (hφs p a ha).2) ?_⟩, fun p J hJ => ?_⟩
  · rintro ⟨q, hq⟩
    exact hz ⟨q, Φ.injective ((hfix q).trans hq)⟩
  -- at a corner the image of the segments is a line in the chart
  obtain ⟨N, hNJ, hNo, hNc⟩ := _root_.eventually_nhds_iff.1 hJ
  let L : ℂ →L[ℝ] ℝ := reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ).flip (conj (u p)))
  refine ⟨(g p).target ∩ ((g p).symm ⁻¹' ball 0 (1 / 4)) ∩ Φ.symm ⁻¹' N,
    fun z => L ((g p).symm z),
    ((g p).continuousOn_symm.isOpen_inter_preimage (g p).open_target isOpen_ball).inter
      (hNo.preimage Φ.symm.continuous),
    ⟨⟨hct p, ?_⟩, ?_⟩, fun z hz => (L.contDiff.contDiffAt.comp z (hgi p z hz.1.1)).contDiffWithinAt,
    ?_, ?_⟩
  · rw [mem_preimage, ← h0 p, (g p).left_inv (by rw [hgs]; exact mem_ball_self one_pos)]
    exact mem_ball_self (by norm_num)
  · show Φ.symm (corner p) ∈ N
    rw [Φ.symm_apply_eq.2 (hfix p).symm]
    exact hNc
  · intro hd
    rw [fderiv_fun_comp _ L.differentiableAt ((hgi p _ (hct p)).differentiableAt (by simp)),
      ContinuousLinearMap.fderiv] at hd
    obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (g p).symm (corner p)).toLinearMap)).1 (hgd p _ (hct p)) (u p)
    have := congrArg (fun T : ℂ →L[ℝ] ℝ => T v) hd
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, zero_apply]
      at this
    rw [show (fderiv ℝ (g p).symm (corner p)) v = u p from hv] at this
    simp [L] at this
    simp [← normSq_apply, normSq_eq_norm_sq, hu] at this
  · ext z
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
    refine and_congr_left fun ⟨⟨hz, hzb⟩, hzN⟩ => ?_
    set a := (g p).symm z
    have ha1 : a ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hzb
    set b := (φ p).symm a
    have hb : b ∈ ball (0 : ℂ) (1 / 4) := (hball p _ a hzb).2
    have hb1 : b ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hb
    have hsymm : Φ.symm z = g p b := hM (fun q => (φ q).symm) p z hz
    rw [← Homeomorph.preimage_symm, mem_preimage, hNJ _ hzN, hsymm]
    have hlin : L a = 0 ↔ (φ p b * conj (u p)).re = 0 := by
      simp [L, b, mul_comm]
    rw [hlin, hline p b (by rw [mem_ball_zero_iff] at hb; linarith)]
    have hr : ∀ (θ : ℝ) (r : ℝ), r ∈ Ico (0 : ℝ) 1 →
        g p b = corner p + K.chart (r * exp (θ * I)) → b = ‖b‖ * exp (θ * I) := fun θ r hr e => by
      have hn : ‖(r : ℂ) * exp (θ * I)‖ = r := by
        rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr.1]
      rw [hg] at e
      have he := K.inj b hb1 _ (by rw [mem_ball_zero_iff, hn]; exact hr.2)
        (by rw [add_left_cancel e, sub_self]; exact zero_mem _)
      rw [he, hn]
    constructor
    · rintro ⟨r, hr', e | e⟩
      exacts [Or.inl (hr _ r hr' e), Or.inr (hr _ r hr' e)]
    · have hn : ‖b‖ ∈ Ico (0 : ℝ) 1 := ⟨norm_nonneg b, mem_ball_zero_iff.1 hb1⟩
      rintro (e | e)
      · refine ⟨‖b‖, hn, Or.inl ?_⟩
        rw [hg, CornerFrame.dir, ← e]
      · refine ⟨‖b‖, hn, Or.inr ?_⟩
        rw [hg, CornerFrame.dir, ← e]

end FloerTheory.BorderedUniqueness.Baer.CornerFrame

end
