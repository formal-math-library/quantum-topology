/-
Arcs that leave a disc along a radius.
-/
import Canon.Lemmas.Jordan.ConvexCrosscut
import Canon.Lemmas.FurtherProofs.InstantonKnot.OneGenus.LineChart
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

/-!
# Arcs that leave a disc

An arc that starts on the boundary circle of an embedded disc and stays outside is straightened near
the disc by a homeomorphism that fixes the disc.  So the disc with its radius to the arc looks like
a small disc about its centre: some homeomorphism stretches the small disc over the whole disc and
carries the arc, prolonged by the radius, to itself.

## Main results

* `InstantonKnot.exists_homeomorph_flatten`: the arc becomes radial near the disc.
* `InstantonKnot.exists_homeomorph_expand`: the small disc is stretched over the disc.
-/

open Set Metric Topology Filter

namespace FurtherProofs.InstantonKnot

/-- Polar coordinates of the plane, the radius being the exponential of the first coordinate. -/
private noncomputable def polar (z : ℂ) : ℂ := Complex.exp ⟨z.re, 2 * Real.arctan z.im⟩

private theorem norm_polar (z : ℂ) : ‖polar z‖ = Real.exp z.re := Complex.norm_exp _

private theorem polar_ofReal (x : ℝ) : polar x = Real.exp x := by
  rw [polar, Complex.ofReal_im, Real.arctan_zero, mul_zero, Complex.ofReal_exp]
  rfl

private theorem isOpenEmbedding_polar : IsOpenEmbedding polar := by
  have hc : Continuous polar := Complex.continuous_exp.comp
    (Complex.equivRealProdCLM.symm.continuous.comp (Complex.continuous_re.prodMk
      (continuous_const.mul (Real.continuous_arctan.comp Complex.continuous_im))))
  have hi : Function.Injective polar := fun z w h => by
    have h1 := Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (show -Real.pi < 2 * Real.arctan z.im by linarith [Real.neg_pi_div_two_lt_arctan z.im])
      (show 2 * Real.arctan z.im ≤ Real.pi by linarith [Real.arctan_lt_pi_div_two z.im])
      (show -Real.pi < 2 * Real.arctan w.im by linarith [Real.neg_pi_div_two_lt_arctan w.im])
      (show 2 * Real.arctan w.im ≤ Real.pi by linarith [Real.arctan_lt_pi_div_two w.im]) h
    rw [Complex.mk.injEq] at h1
    exact Complex.ext h1.1 (Real.arctan_injective (mul_left_cancel₀ two_ne_zero h1.2))
  exact .of_continuous_injective_isOpenMap hc hi fun U hU =>
    Complex.isOpen_image_of_continuousOn_of_injOn hU hc.continuousOn hi.injOn

variable {X : Type*} [TopologicalSpace X] [T2Space X] {E : ℂ → X} {γ : ℝ → X} {W : Set X}

/-- **An arc that leaves a disc leaves it along the radius**, up to a homeomorphism that fixes the
disc and rests outside a neighbourhood of the start. -/
theorem exists_homeomorph_flatten (hE : IsOpenEmbedding E) (hc : ContinuousOn γ (Icc 0 1))
    (hi : InjOn γ (Icc 0 1)) (h0 : γ 0 = E 1)
    (hγ : ∀ t ∈ Ioc (0 : ℝ) 1, γ t ∉ E '' closedBall 0 1) (hW : IsOpen W) (hEW : E 1 ∈ W) :
    ∃ (Ψ : X ≃ₜ X) (δ : ℝ), 0 < δ ∧ (∀ x ∈ E '' closedBall 0 1, Ψ x = x) ∧ (∀ x ∉ W, Ψ x = x) ∧
      ∀ v, ‖v‖ ≤ 1 + δ → (E v ∈ Ψ '' (γ '' Icc 0 1) ↔ ∃ x : ℝ, 1 ≤ x ∧ v = x) := by
  set f : ℂ → X := E ∘ polar with hf
  have hfo : IsOpenEmbedding f := hE.comp isOpenEmbedding_polar
  have hf0 : f 0 = γ 0 := by
    rw [h0, hf, Function.comp_apply, show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, polar_ofReal]
    simp
  have hfre : ∀ z, f z ∈ E '' closedBall 0 1 ↔ z.re ≤ 0 := fun z => by
    rw [hf, Function.comp_apply, hE.injective.mem_set_image, mem_closedBall_zero_iff, norm_polar,
      Real.exp_le_one_iff]
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  -- a square about the start that misses the end
  obtain ⟨r, hr, hrW⟩ : ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, |z.re| ≤ r → |z.im| ≤ r →
      f z ∈ W ∧ f z ≠ γ 1 := by
    have h1 : f ⁻¹' (W \ {γ 1}) ∈ 𝓝 (0 : ℂ) := hfo.continuous.continuousAt.preimage_mem_nhds
      ((hW.sdiff isClosed_singleton).mem_nhds ⟨by rwa [hf0, h0], fun h =>
        zero_ne_one (hi h01 h11 (hf0.symm.trans h))⟩)
    obtain ⟨ρ, hρ, hρW⟩ := Metric.mem_nhds_iff.1 h1
    refine ⟨ρ / 3, by positivity, fun z h2 h3 => hρW (mem_ball_zero_iff.2 ?_)⟩
    linarith [Complex.norm_le_abs_re_add_abs_im z]
  set V := Ioo (-r) r ×ℂ Ioo (-r) r with hV
  have hVo : IsOpen (f '' V) := hfo.isOpenMap _ (isOpen_Ioo.reProdIm isOpen_Ioo)
  have hV1 : γ 1 ∉ f '' V := by
    rintro ⟨z, hz, hz1⟩
    exact (hrW z (abs_le.2 ⟨hz.1.1.le, hz.1.2.le⟩) (abs_le.2 ⟨hz.2.1.le, hz.2.2.le⟩)).2 hz1
  -- the first exit from the square
  obtain ⟨t, ⟨ht, htV⟩, hmin⟩ := (isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc hVo.isClosed_compl)
      inter_subset_left).exists_isLeast ⟨1, h11, hV1⟩
  have hlt : ∀ s ∈ Ico 0 t, γ s ∈ f '' V := fun s hs => by
    by_contra h
    exact hs.2.not_ge (hmin ⟨⟨hs.1, hs.2.le.trans ht.2⟩, h⟩)
  have ht0 : 0 < t := by
    refine ht.1.lt_of_ne fun h => htV ?_
    rw [← h, ← hf0]
    exact ⟨0, by simp [hV, Complex.mem_reProdIm, hr], rfl⟩
  have hsub : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ht.2
  have hVS : V ⊆ Icc (-r) r ×ℂ Icc (-r) r := fun z hz =>
    ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hcl : ∀ s ∈ Icc 0 t, γ s ∈ f '' (Icc (-r) r ×ℂ Icc (-r) r) := by
    have h1 := MapsTo.closure_of_continuousOn (f := γ) hlt (by
      rw [closure_Ico ht0.ne]; exact hc.mono hsub)
    rw [closure_Ico ht0.ne] at h1
    exact fun s hs => closure_minimal (image_mono hVS)
      ((isCompact_Icc.reProdIm isCompact_Icc).image hfo.continuous).isClosed (h1 hs)
  -- the part of the arc in the square, in coordinates
  let P := hfo.toOpenPartialHomeomorph f
  set p : ℝ → ℂ := fun s => P.symm (γ s) with hp
  have hpS : ∀ s ∈ Icc 0 t, f (p s) = γ s ∧ p s ∈ Icc (-r) r ×ℂ Icc (-r) r := fun s hs => by
    obtain ⟨z, hz, hzs⟩ := hcl s hs
    have : p s = z := (hzs ▸ P.left_inv (by simp [P]) : P.symm (γ s) = z)
    exact ⟨this ▸ hzs, this ▸ hz⟩
  have hpV : ∀ s ∈ Ico 0 t, p s ∈ V := fun s hs => by
    obtain ⟨z, hz, hzs⟩ := hlt s hs
    rwa [hfo.injective ((hpS s ⟨hs.1, hs.2.le⟩).1.trans hzs.symm)]
  have hp0 : p 0 = 0 := hfo.injective ((hpS 0 ⟨le_rfl, ht0.le⟩).1.trans hf0.symm)
  have hpre : ∀ s ∈ Ioc 0 t, 0 < (p s).re := fun s hs => by
    by_contra! h
    rw [← hfre, (hpS s ⟨hs.1.le, hs.2⟩).1] at h
    exact hγ s ⟨hs.1, hs.2.trans ht.2⟩ h
  have hL : Jordan.IsArc (p '' Icc 0 t) (p 0) (p t) := .of_Icc ht0
    (P.continuousOn_symm.comp (hc.mono hsub) fun s hs => by
      rw [← (hpS s hs).1]; simp [P])
    fun s hs u hu h => hi (hsub hs) (hsub hu) (by rw [← (hpS s hs).1, h, (hpS u hu).1])
  have htt : t ∈ Icc 0 t := ⟨ht0.le, le_rfl⟩
  have hre := hpre t ⟨ht0, le_rfl⟩
  obtain ⟨h2, h3⟩ := (hpS t htt).2
  have hnV : p t ∉ V := fun h => htV ⟨_, h, (hpS t htt).1⟩
  -- the straight start
  set z : ℝ → ℂ := fun s => ⟨(p t).re * s, (p t).im * max 0 (2 * s - 1)⟩ with hz
  have hL' : Jordan.IsArc (z '' Icc 0 1) (z 0) (z 1) := .of_Icc one_pos
    (Complex.equivRealProdCLM.symm.continuous.comp
      (by fun_prop : Continuous fun s => ((p t).re * s, (p t).im * max 0 (2 * s - 1)))).continuousOn
    fun s _ u _ h => mul_left_cancel₀ hre.ne' (congrArg Complex.re h)
  have hz0 : z 0 = 0 := Complex.ext (by simp [hz]) (by simp [hz])
  have hz1 : z 1 = p t := Complex.ext (by simp [hz]) (by norm_num [hz])
  set A := Icc 0 r ×ℂ Icc (-r) r with hA
  have hAi : interior A = Ioo 0 r ×ℂ Ioo (-r) r := by
    rw [hA, Complex.interior_reProdIm, interior_Icc, interior_Icc]
  have hAc : IsCompact A := isCompact_Icc.reProdIm isCompact_Icc
  have hAv : Convex ℝ A := ((convex_Icc 0 r).linear_preimage Complex.reLm).inter
    ((convex_Icc (-r) r).linear_preimage Complex.imLm)
  obtain ⟨Φ, hΦ, hΦL⟩ := Jordan.exists_homeomorph_crosscut_of_convex hAv hAc hL
    (by rwa [hz0, hz1, ← hp0] at hL') (by
      rw [hAc.isClosed.frontier_eq, hAi, hp0]
      exact ⟨⟨⟨le_rfl, hr.le⟩, by simpa using hr.le⟩, fun h => lt_irrefl _ h.1.1⟩)
    (by
      rw [hAc.isClosed.frontier_eq, hAi]
      exact ⟨⟨⟨hre.le, h2.2⟩, h3⟩, fun h => hnV ⟨⟨by linarith [h.1.1], h.1.2⟩, h.2⟩⟩)
    (by
      rintro _ ⟨s, hs, rfl⟩
      rw [hAi]
      rcases hs.1.eq_or_lt with rfl | h4
      · exact .inr (.inl rfl)
      rcases hs.2.eq_or_lt with rfl | h5
      · exact .inr (.inr rfl)
      obtain ⟨h6, h7⟩ := hpV s ⟨hs.1, h5⟩
      exact .inl ⟨⟨hpre s ⟨h4, hs.2⟩, h6.2⟩, h7⟩)
    (by
      rintro _ ⟨s, hs, rfl⟩
      rw [hAi]
      rcases hs.1.eq_or_lt with rfl | h4
      · exact .inr (.inl (hz0.trans hp0.symm))
      rcases hs.2.eq_or_lt with rfl | h5
      · exact .inr (.inr hz1)
      refine .inl ⟨⟨mul_pos hre h4, (mul_lt_of_lt_one_right hre h5).trans_le h2.2⟩, abs_lt.1 ?_⟩
      show |(p t).im * max 0 (2 * s - 1)| < r
      rw [abs_mul, abs_of_nonneg (le_max_left 0 (2 * s - 1))]
      have h6 : max 0 (2 * s - 1) < 1 := max_lt one_pos (by linarith)
      nlinarith [abs_le.2 h3, abs_nonneg (p t).im, le_max_left 0 (2 * s - 1)])
  obtain ⟨Ψ, hΨf, hΨ⟩ := Surface.exists_homeomorph_extend_plane hfo Φ hAc
    fun z hz => hΦ z fun h => hz (interior_subset h)
  have hΨE : ∀ x ∈ E '' closedBall 0 1, Ψ x = x := fun x hx => by
    by_cases h : x ∈ f '' A
    · obtain ⟨z, hz, rfl⟩ := h
      rw [hΨf, hΦ]
      rw [hAi]
      exact fun h => ((hfre z).1 hx).not_gt h.1.1
    · exact hΨ x h
  have hΨL : Ψ '' (γ '' Icc 0 t) = f '' (z '' Icc 0 1) := by
    rw [← hΦL, image_image, image_image, image_image]
    exact image_congr fun s hs => by rw [← hΨf, (hpS s hs).1]
  -- the rest of the arc keeps a distance from the disc
  obtain ⟨δ, hδ, hδE⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (((isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc ht.1 le_rfl))).image
      Ψ.continuous).isClosed.isOpen_compl.preimage hE.continuous) (by
      rintro v hv ⟨-, ⟨s, hs, rfl⟩, h⟩
      refine hγ s ⟨ht0.trans_le hs.1, hs.2⟩ ⟨v, hv, ?_⟩
      exact Ψ.injective ((hΨE _ ⟨v, hv, rfl⟩).trans h.symm))
  rw [thickening_closedBall hδ zero_le_one] at hδE
  have hzr : ∀ s ≤ (1 / 2 : ℝ), z s = ((p t).re * s : ℝ) := fun s hs => Complex.ext rfl (by
    show (p t).im * max 0 (2 * s - 1) = 0
    rw [max_eq_left (by linarith), mul_zero])
  refine ⟨Ψ, min (δ / 2) (Real.exp ((p t).re / 2) - 1), lt_min (half_pos hδ)
    (sub_pos.2 (Real.one_lt_exp_iff.2 (half_pos hre))), hΨE, fun x hx => hΨ x ?_, fun v hv => ?_⟩
  · rintro ⟨w, hw, rfl⟩
    exact hx (hrW w (abs_le.2 ⟨by linarith [hw.1.1], hw.1.2⟩) (abs_le.2 hw.2)).1
  have hvδ := min_le_left (δ / 2) (Real.exp ((p t).re / 2) - 1)
  have hvr := min_le_right (δ / 2) (Real.exp ((p t).re / 2) - 1)
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hsv⟩
    rcases le_total s t with h | h
    · obtain ⟨_, ⟨u, hu, rfl⟩, huv⟩ : E v ∈ f '' (z '' Icc 0 1) := by
        rw [← hΨL, ← hsv]
        exact ⟨_, ⟨s, ⟨hs.1, h⟩, rfl⟩, rfl⟩
      have hv' : polar (z u) = v := hE.injective huv
      have h4 : (z u).re ≤ (p t).re / 2 := by
        rw [← Real.exp_le_exp, ← norm_polar, hv']
        linarith
      have h5 : u ≤ 1 / 2 := by
        have : (p t).re * u ≤ (p t).re * (1 / 2) := h4.trans_eq (by ring)
        exact le_of_mul_le_mul_left this hre
      rw [hzr u h5, polar_ofReal] at hv'
      exact ⟨_, Real.one_le_exp (mul_nonneg hre.le hu.1), hv'.symm⟩
    · refine absurd ⟨_, ⟨s, ⟨h, hs.2⟩, rfl⟩, hsv⟩ (hδE (mem_ball_zero_iff.2 ?_))
      linarith
  · rintro ⟨x, hx, rfl⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hv
    have hx0 : 0 < x := by linarith
    have h4 : Real.log x ≤ (p t).re / 2 := (Real.log_le_iff_le_exp hx0).2 (by linarith)
    have h5 : Real.log x / (p t).re ≤ 1 / 2 := by
      rw [div_le_iff₀ hre]
      linarith
    have h6 : E x ∈ f '' (z '' Icc 0 1) := by
      refine ⟨_, ⟨Real.log x / (p t).re, ⟨div_nonneg (Real.log_nonneg hx) hre.le, by linarith⟩,
        rfl⟩, ?_⟩
      rw [hzr _ h5, mul_div_cancel₀ _ hre.ne', hf, Function.comp_apply, polar_ofReal,
        Real.exp_log hx0]
    rw [← hΨL] at h6
    exact image_mono (image_mono hsub) h6

/-- **Stretching a small disc over a disc**, so that an arc that leaves the disc, prolonged to its
centre, is carried to itself. -/
theorem exists_homeomorph_expand (hE : IsOpenEmbedding E) (hc : ContinuousOn γ (Icc 0 1))
    (hi : InjOn γ (Icc 0 1)) (h0 : γ 0 = E 1)
    (hγ : ∀ t ∈ Ioc (0 : ℝ) 1, γ t ∉ E '' closedBall 0 1) (hW : IsOpen W)
    (hEW : E '' closedBall 0 1 ⊆ W) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ σ : X ≃ₜ X, (∀ v, ‖v‖ ≤ ε → σ (E v) = E ((ε⁻¹ : ℝ) * v)) ∧ (∀ x ∉ W, σ x = x) ∧
      σ '' (E '' (Complex.ofReal '' Icc 0 1) ∪ γ '' Icc 0 1) =
        E '' (Complex.ofReal '' Icc 0 1) ∪ γ '' Icc 0 1 := by
  obtain ⟨Ψ, δ, hδ, hΨE, hΨW, hΨ⟩ := exists_homeomorph_flatten hE hc hi h0 hγ hW
    (hEW ⟨1, by simp, rfl⟩)
  obtain ⟨η, hη, hηW⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open
    (hW.preimage hE.continuous) (image_subset_iff.1 hEW)
  rw [cthickening_closedBall hη.le zero_le_one] at hηW
  set R := 1 + min δ η with hR
  have hR1 : 1 < R := lt_add_of_pos_right 1 (lt_min hδ hη)
  obtain ⟨S, hS, hSR, hSc⟩ := exists_homeomorph_scale hε (hε1.trans hR1) one_pos hR1
  obtain ⟨ρ, hρE, hρ⟩ := Surface.exists_homeomorph_extend_plane hE S (isCompact_closedBall 0 R)
    fun z hz => hSR z (not_le.1 (mt mem_closedBall_zero_iff.2 hz)).le
  have hΨE' : ∀ v, ‖v‖ ≤ 1 → Ψ (E v) = E v := fun v hv =>
    hΨE _ ⟨v, mem_closedBall_zero_iff.2 hv, rfl⟩
  refine ⟨(Ψ.trans ρ).trans Ψ.symm, fun v hv => ?_, fun x hx => ?_, ?_⟩
  · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hΨE' v (hv.trans hε1.le), hρE, hS v hv,
      one_div, Homeomorph.symm_apply_eq, hΨE']
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hε,
      mul_one]
    exact hv
  · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hΨW x hx, hρ x, Homeomorph.symm_apply_eq,
      hΨW x hx]
    rintro ⟨v, hv, rfl⟩
    exact hx (hηW (closedBall_subset_closedBall (by linarith [min_le_right δ η]) hv))
  · set L := E '' (Complex.ofReal '' Icc 0 1) ∪ γ '' Icc 0 1 with hL
    have hK : ∀ v, ‖v‖ ≤ R → (E v ∈ Ψ '' L ↔ ∃ x : ℝ, 0 ≤ x ∧ v = x) := by
      intro v hv
      have h1 : Ψ '' (E '' (Complex.ofReal '' Icc 0 1)) = E '' (Complex.ofReal '' Icc 0 1) := by
        rw [image_image]
        refine image_congr ?_
        rintro _ ⟨x, hx, rfl⟩
        exact hΨE' x (by rw [Complex.norm_real, Real.norm_of_nonneg hx.1]; exact hx.2)
      rw [hL, image_union, h1, mem_union, hE.injective.mem_set_image,
        hΨ v (by linarith [min_le_left δ η])]
      constructor
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        exacts [⟨x, hx.1, rfl⟩, ⟨x, by linarith, rfl⟩]
      · rintro ⟨x, hx, rfl⟩
        exact (le_total x 1).imp (fun h => ⟨x, ⟨hx, h⟩, rfl⟩) fun h => ⟨x, h, rfl⟩
    have hρK : ∀ x, ρ x ∈ Ψ '' L ↔ x ∈ Ψ '' L := by
      intro x
      by_cases hx : x ∈ E '' closedBall 0 R
      · obtain ⟨v, hv, rfl⟩ := hx
        rw [mem_closedBall_zero_iff] at hv
        have hSv : ‖S v‖ ≤ R := by
          by_contra! h
          rw [S.injective (hSR _ h.le)] at h
          exact h.not_ge hv
        rw [hρE, hK _ hSv, hK v hv]
        obtain ⟨c, hc, hcv⟩ := hSc v
        rw [hcv]
        constructor
        · rintro ⟨x, hx, hxv⟩
          rcases hc.eq_or_lt with rfl | hc
          · obtain ⟨d, -, hd⟩ := hSc 0
            have h1 : v = 0 := S.injective (by rw [hcv, hd]; simp)
            exact ⟨0, le_rfl, by rw [h1, Complex.ofReal_zero]⟩
          · refine ⟨x / c, by positivity, ?_⟩
            rw [Complex.ofReal_div, ← hxv, mul_div_cancel_left₀ _ (by exact_mod_cast hc.ne')]
        · rintro ⟨x, hx, rfl⟩
          exact ⟨c * x, mul_nonneg hc hx, by push_cast; rfl⟩
      · rw [hρ x hx]
    have h1 : ρ '' (Ψ '' L) = Ψ '' L := by
      ext y
      rw [← ρ.apply_symm_apply y, ρ.injective.mem_set_image, hρK]
    rw [show ⇑((Ψ.trans ρ).trans Ψ.symm) = Ψ.symm ∘ ρ ∘ Ψ from rfl, image_comp, image_comp, h1,
      image_image]
    simp

end FurtherProofs.InstantonKnot
