/-
Smooth lines of the plane that are the real axis far out, closed up at infinity.
-/
import Canon.Lemmas.Jordan.InversionDomain
import Canon.Lemmas.Jordan.SmoothDisc

/-!
# Long curves

A long curve is a closed connected smooth curve of the plane which is the real axis far out.  An
inversion about a point above it makes it a smooth Jordan curve through this point, round near it.
The inside of this curve comes from the part of the plane below the long curve.

## Main definitions

* `FurtherProofs.BorderedSlides.IsLongCurve`: long curves.
* `FurtherProofs.BorderedSlides.closedCurve`: the closed curve.

## Main results

* `FurtherProofs.BorderedSlides.IsLongCurve.exists_jordanCurve`: it is a Jordan curve.
* `FurtherProofs.BorderedSlides.IsLongCurve.exists_ball_sides`: its sides near infinity.
-/

open Set Function Filter Topology Metric
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.BorderedSlides

open PlaneCurve (inversion IsCurveAt)

/-- A closed connected smooth curve of the plane that is the real axis far out. -/
structure IsLongCurve (L : Set ℂ) : Prop where
  isClosed : IsClosed L
  isPreconnected : IsPreconnected L
  isCurveAt : ∀ p ∈ L, IsCurveAt L p
  exists_radius : ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → (z ∈ L ↔ z.im = 0)

/-- The height of a point after the inversion about `I`. -/
theorem im_inversion {w : ℂ} (hw : w ≠ Complex.I) :
    (inversion Complex.I w).im = (Complex.normSq w - w.im) / Complex.normSq (w - Complex.I) := by
  have h : Complex.normSq (w - Complex.I) ≠ 0 := by
    rw [Ne, map_eq_zero]; exact sub_ne_zero.2 hw
  rw [inversion, one_div, ← map_inv₀, eq_div_iff h]
  simp only [Complex.add_im, Complex.I_im, Complex.conj_im, Complex.inv_im, neg_div, neg_neg]
  rw [add_mul, div_mul_cancel₀ _ h]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im]
  ring

/-- The inversion carries a small punctured disc about its centre far out. -/
theorem lt_norm_inversion {R : ℝ} (hR : 0 < R + 1) {w : ℂ} (hw : w ∈ ball Complex.I (R + 1)⁻¹)
    (hne : w ≠ Complex.I) : R < ‖inversion Complex.I w‖ := by
  have h1 : R + 1 < ‖w - Complex.I‖⁻¹ := by
    rw [lt_inv_comm₀ hR (norm_pos_iff.2 (sub_ne_zero.2 hne))]
    exact mem_ball_iff_norm.1 hw
  have h2 := norm_sub_le (inversion Complex.I w) Complex.I
  rw [PlaneCurve.norm_inversion_sub, Complex.norm_I] at h2
  linarith

/-- The closed curve that a long curve and the point at infinity become under the inversion. -/
def closedCurve (L : Set ℂ) : Set ℂ := insert Complex.I (inversion Complex.I '' L)

variable {L E : Set ℂ}

/-- The closed curve off the point at infinity. -/
theorem mem_closedCurve_iff {w : ℂ} (hw : w ≠ Complex.I) :
    w ∈ closedCurve L ↔ inversion Complex.I w ∈ L := by
  rw [closedCurve, mem_insert_iff, PlaneCurve.image_inversion, mem_preimage, or_iff_right hw]

namespace IsLongCurve

/-- The closed curve is round near the point at infinity. -/
theorem exists_ball_closedCurve (h : IsLongCurve L) : ∃ r > 0, ∀ w ∈ ball Complex.I r,
    (w ∈ closedCurve L ↔ Complex.normSq w - w.im = 0) := by
  obtain ⟨R, hR⟩ := h.exists_radius
  refine ⟨(|R| + 1)⁻¹, by positivity, fun w hw => ?_⟩
  rcases eq_or_ne w Complex.I with rfl | hne
  · simp [closedCurve]
  have h1 := (le_abs_self R).trans_lt (lt_norm_inversion (by positivity) hw hne)
  have h5 : Complex.normSq (w - Complex.I) ≠ 0 := by
    rw [Ne, map_eq_zero]; exact sub_ne_zero.2 hne
  rw [mem_closedCurve_iff hne, hR _ h1, im_inversion hne, div_eq_zero_iff, or_iff_left h5]

/-- The closed curve is smooth. -/
theorem isCurveAt_closedCurve (h : IsLongCurve L) {p : ℂ}
    (hp : p ∈ closedCurve L) : IsCurveAt (closedCurve L) p := by
  rcases eq_or_ne p Complex.I with rfl | hne
  · obtain ⟨r, hr, hball⟩ := h.exists_ball_closedCurve
    refine ⟨ball Complex.I r, fun w => Complex.normSq w - w.im, isOpen_ball, mem_ball_self hr,
      ?_, fun h0 => ?_, ?_⟩
    · have h1 : ContDiff ℝ ∞ fun w : ℂ => Complex.normSq w - w.im := by
        simp only [Complex.normSq_apply]
        exact ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
          (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)).sub Complex.imCLM.contDiff
      exact h1.contDiffOn
    · have h1 : ContDiff ℝ ∞ fun w : ℂ => Complex.normSq w - w.im := by
        simp only [Complex.normSq_apply]
        exact ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
          (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)).sub Complex.imCLM.contDiff
      have h2 : HasDerivAt (fun t : ℝ => t • Complex.I) Complex.I 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const Complex.I
      have h3 := ((h1.differentiable (by simp) ((1 : ℝ) • Complex.I)).hasFDerivAt).comp_hasDerivAt
        (𝕜 := ℝ) (1 : ℝ) h2
      rw [one_smul, h0] at h3
      have h4 : HasDerivAt (fun t : ℝ => t * t - t) (1 * 1 + 1 * 1 - 1) 1 :=
        ((hasDerivAt_id' (1 : ℝ)).mul (hasDerivAt_id' (1 : ℝ))).sub (hasDerivAt_id' (1 : ℝ))
      have h5 : ((fun w : ℂ => Complex.normSq w - w.im) ∘ fun t : ℝ => t • Complex.I) =
          fun t : ℝ => t * t - t := by
        funext t
        simp [Complex.normSq_apply]
      rw [h5] at h3
      have := h3.unique h4
      norm_num at this
    · ext w
      exact ⟨fun ⟨h1, h2⟩ => ⟨(hball w h2).1 h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(hball w h2).2 h1, h2⟩⟩
  · have hpL := (mem_closedCurve_iff hne).1 hp
    have hI' : inversion Complex.I p ≠ Complex.I := PlaneCurve.inversion_ne hne
    have h1 := (h.isCurveAt _ hpL).inversion hI'
    rw [PlaneCurve.inversion_inversion hne] at h1
    refine h1.of_inter_eq (isOpen_compl_singleton (x := Complex.I)) hne ?_
    ext w
    simp only [mem_inter_iff, mem_compl_iff, mem_singleton_iff, and_congr_left_iff]
    intro hw
    rw [mem_closedCurve_iff hw, PlaneCurve.image_inversion, mem_preimage]

/-- The closed curve is compact. -/
theorem isCompact_closedCurve (h : IsLongCurve L) (hI : Complex.I ∉ L) :
    IsCompact (closedCurve L) := by
  refine isCompact_of_isClosed_isBounded ?_ ?_
  · rw [← isOpen_compl_iff]
    have : (closedCurve L)ᶜ = {Complex.I}ᶜ ∩ inversion Complex.I ⁻¹' Lᶜ := by
      ext w
      rcases eq_or_ne w Complex.I with rfl | hw
      · simp [closedCurve]
      · simp [mem_closedCurve_iff hw, hw]
    rw [this]
    exact (PlaneCurve.continuousOn_inversion _).isOpen_inter_preimage isOpen_compl_singleton
      h.isClosed.isOpen_compl
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 h.isClosed.isOpen_compl Complex.I hI
    refine (isBounded_closedBall (x := Complex.I) (r := r⁻¹)).subset ?_
    rintro w (rfl | ⟨z, hz, rfl⟩)
    · exact mem_closedBall_self (inv_pos.2 hr).le
    · rw [mem_closedBall_iff_norm, PlaneCurve.norm_inversion_sub]
      refine inv_anti₀ hr ?_
      by_contra! hlt
      exact hball (mem_ball_iff_norm.2 hlt) hz

/-- The closed curve is connected. -/
theorem isPreconnected_closedCurve (h : IsLongCurve L) (hI : Complex.I ∉ L) :
    IsPreconnected (closedCurve L) := by
  refine (h.isPreconnected.image _ ((PlaneCurve.continuousOn_inversion Complex.I).mono
    fun z hz => (ne_of_mem_of_not_mem hz hI : z ≠ Complex.I))).subset_closure (subset_insert _ _) ?_
  refine insert_subset (Metric.mem_closure_iff.2 fun ε hε => ?_) subset_closure
  obtain ⟨R, hR⟩ := h.exists_radius
  set x : ℝ := |R| + ε⁻¹ + 1
  have hx : |R| + ε⁻¹ < x := by simp [x]
  have hx0 : 0 < x := by positivity
  refine ⟨_, ⟨(x : ℂ), (hR _ ?_).2 (Complex.ofReal_im x), rfl⟩, ?_⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
    linarith [le_abs_self R, inv_pos.2 hε]
  · rw [dist_comm, dist_eq_norm, PlaneCurve.norm_inversion_sub]
    refine inv_lt_of_inv_lt₀ hε ?_
    have := Complex.abs_re_le_norm ((x : ℂ) - Complex.I)
    rw [Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero, abs_of_pos hx0] at this
    linarith [abs_nonneg R]

/-- **The closed curve is a smooth Jordan curve.** -/
theorem exists_jordanCurve (h : IsLongCurve L) (hI : Complex.I ∉ L) :
    ∃ γ : Circle → ℂ, Continuous γ ∧ Injective γ ∧ range γ = closedCurve L := by
  obtain ⟨𝒞, hfin, hU, hdisj, h𝒞⟩ := PlaneCurve.exists_circles (h.isCompact_closedCurve hI)
    fun p hp => h.isCurveAt_closedCurve hp
  have hcl : ∀ C ∈ 𝒞, IsClosed C := fun C hC => by
    obtain ⟨⟨γ, hγ, -, rfl⟩, -⟩ := h𝒞 C hC
    exact (isCompact_range hγ).isClosed
  obtain ⟨C, hC, hIC⟩ : ∃ C ∈ 𝒞, Complex.I ∈ C := by
    have : Complex.I ∈ ⋃₀ 𝒞 := hU ▸ mem_insert _ _
    exact this
  obtain ⟨⟨γ, hγ, hγi, rfl⟩, -⟩ := h𝒞 C hC
  refine ⟨γ, hγ, hγi, Subset.antisymm (hU ▸ subset_sUnion_of_mem hC) ?_⟩
  have hrest : IsClosed (⋃₀ (𝒞 \ {range γ})) := by
    rw [sUnion_eq_biUnion]
    exact (hfin.subset sdiff_subset).isClosed_biUnion fun D hD => hcl D hD.1
  have hdis : Disjoint (range γ) (⋃₀ (𝒞 \ {range γ})) := by
    rw [disjoint_sUnion_right]
    exact fun D hD => hdisj hC hD.1 fun e => hD.2 e.symm
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 (h.isPreconnected_closedCurve hI) _ _
    (hcl _ hC) hrest ?_ ?_).resolve_right fun h1 => hdis.le_bot ⟨hIC, h1 (mem_insert _ _)⟩
  · rw [← hU]
    rintro w ⟨D, hD, hwD⟩
    by_cases e : D = range γ
    · exact Or.inl (e ▸ hwD)
    · exact Or.inr ⟨D, ⟨hD, e⟩, hwD⟩
  · rw [hdis.inter_eq, inter_empty]

end IsLongCurve

/-- The height of a point over the circle that the real axis becomes under the inversion. -/
def circleHeight (w : ℂ) : ℝ := Complex.normSq w - w.im

/-- The inversion carries the height over the axis to the height over the circle. -/
theorem sign_circleHeight {w : ℂ} (hw : w ≠ Complex.I) :
    SignType.sign (circleHeight w) = SignType.sign (inversion Complex.I w).im := by
  have h : 0 < Complex.normSq (w - Complex.I) := Complex.normSq_pos.2 (sub_ne_zero.2 hw)
  rw [im_inversion hw, div_eq_mul_inv, sign_mul, sign_pos (inv_pos.2 h), mul_one, circleHeight]

/-- The points below the circle form a round disc. -/
theorem norm_sub_half (w : ℂ) : ‖w - Complex.I / 2‖ ^ 2 = circleHeight w + (1 / 2) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, circleHeight]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.I_re, Complex.I_im]
  ring

/-- The half of a ring is connected. -/
theorem isPreconnected_halfRing {R : ℝ} (hR : 0 < R) :
    IsPreconnected {z : ℂ | R < ‖z‖ ∧ 0 < z.im} := by
  have h : {z : ℂ | R < ‖z‖ ∧ 0 < z.im} =
      Complex.exp '' ({u | Real.log R < u.re} ∩ ({u | 0 < u.im} ∩ {u | u.im < Real.pi})) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      have hz : z ≠ 0 := fun h => by simp [h] at h2
      refine ⟨Complex.log z, ⟨?_, ?_, ?_⟩, Complex.exp_log hz⟩
      · show Real.log R < (Complex.log z).re
        rw [Complex.log_re]
        exact Real.log_lt_log hR h1
      · show 0 < (Complex.log z).im
        rw [Complex.log_im]
        exact lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h2.le)
          fun e => h2.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
      · show (Complex.log z).im < Real.pi
        rw [Complex.log_im]
        exact Complex.arg_lt_pi_iff.2 (Or.inr h2.ne')
    · rintro ⟨u, ⟨h1, h2, h3⟩, rfl⟩
      constructor
      · rw [Complex.norm_exp]
        exact (Real.log_lt_iff_lt_exp hR).1 h1
      · rw [Complex.exp_im]
        exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h2 h3)
  rw [h]
  exact (((convex_halfSpace_re_gt _).inter ((convex_halfSpace_im_gt _).inter
    (convex_halfSpace_im_lt _))).isPreconnected).image _ Complex.continuous_exp.continuousOn

namespace IsLongCurve

variable (h : IsLongCurve L) (hE : IsPreconnected E) (hd : Disjoint L E)
include h hE hd

/-- A connected set off the curve that contains the centre of the inversion goes outside. -/
theorem inversion_mem_outside (hI : Complex.I ∈ E) {z : ℂ} (hz : z ∈ E) (hne : z ≠ Complex.I) :
    inversion Complex.I z ∈ Jordan.outside (closedCurve L) := by
  have hIL : Complex.I ∉ L := fun h => hd.le_bot ⟨h, hI⟩
  have hK := h.isCompact_closedCurve hIL
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall Complex.I
  set r : ℝ := (|R| + 1)⁻¹
  have hr : 0 < r := by positivity
  have hball : ∀ w ∈ ball Complex.I r, w ≠ Complex.I →
      inversion Complex.I w ∈ Jordan.outside (closedCurve L) := fun w hw hwI => by
    refine Jordan.compl_closedBall_subset_outside hR ?_
    rw [mem_compl_iff, mem_closedBall_iff_norm, PlaneCurve.norm_inversion_sub, not_le]
    have hpos : 0 < ‖w - Complex.I‖ := norm_pos_iff.2 (sub_ne_zero.2 hwI)
    have : |R| + 1 < ‖w - Complex.I‖⁻¹ := by
      rw [lt_inv_comm₀ (by positivity) hpos]
      exact mem_ball_iff_norm.1 hw
    linarith [le_abs_self R]
  have hcont := PlaneCurve.continuousOn_inversion Complex.I
  set A : Set ℂ := {Complex.I}ᶜ ∩ inversion Complex.I ⁻¹' Jordan.inside (closedCurve L)
  set B : Set ℂ := ({Complex.I}ᶜ ∩ inversion Complex.I ⁻¹' Jordan.outside (closedCurve L)) ∪
    ball Complex.I r
  have hA : IsOpen A :=
    hcont.isOpen_inter_preimage isOpen_compl_singleton (Jordan.isOpen_inside hK.isClosed)
  have hB : IsOpen B := (hcont.isOpen_inter_preimage isOpen_compl_singleton
    (Jordan.isOpen_outside hK.isClosed)).union isOpen_ball
  have hAB : Disjoint A B := by
    refine Set.disjoint_left.2 fun w hw hwB => ?_
    rcases hwB with hwB | hwB
    · exact (Jordan.disjoint_inside_outside _).le_bot ⟨hw.2, hwB.2⟩
    · exact (Jordan.disjoint_inside_outside _).le_bot ⟨hw.2, hball w hwB hw.1⟩
  have hsub : E ⊆ A ∪ B := fun w hw => by
    rcases eq_or_ne w Complex.I with rfl | hwI
    · exact Or.inr (Or.inr (mem_ball_self hr))
    have : inversion Complex.I w ∉ closedCurve L := fun hm => by
      rw [mem_closedCurve_iff (PlaneCurve.inversion_ne hwI),
        PlaneCurve.inversion_inversion hwI] at hm
      exact hd.le_bot ⟨hm, hw⟩
    rcases Jordan.mem_inside_or_mem_outside this with h1 | h1
    exacts [Or.inl ⟨hwI, h1⟩, Or.inr (Or.inl ⟨hwI, h1⟩)]
  rcases hE.subset_right_of_subset_union hA hB hAB hsub ⟨_, hI, Or.inr (mem_ball_self hr)⟩ hz
    with h1 | h1
  exacts [h1.2, hball z h1 hne]

/-- Near the point at infinity the inside of the closed curve lies below the circle. -/
theorem exists_ball_sides (hray : ∀ y : ℝ, 1 ≤ y → (y : ℂ) * Complex.I ∈ E) :
    ∃ r > 0, ∀ w ∈ ball Complex.I r,
      (circleHeight w < 0 → w ∈ Jordan.inside (closedCurve L)) ∧
      (0 < circleHeight w → w ∈ Jordan.outside (closedCurve L)) := by
  have hI : Complex.I ∈ E := by simpa using hray 1 le_rfl
  have hIL : Complex.I ∉ L := fun h => hd.le_bot ⟨h, hI⟩
  have hK := h.isCompact_closedCurve hIL
  obtain ⟨R', hR'⟩ := h.exists_radius
  set R : ℝ := |R'| + 1
  have hR0 : 1 ≤ R := by simp [R]
  have hL : ∀ z : ℂ, R < ‖z‖ → z.im ≠ 0 → inversion Complex.I z ∉ closedCurve L := fun z hz h0 => by
    have hzI : z ≠ Complex.I := by rintro rfl; rw [Complex.norm_I] at hz; linarith
    rw [mem_closedCurve_iff (PlaneCurve.inversion_ne hzI), PlaneCurve.inversion_inversion hzI,
      hR' z (by linarith [le_abs_self R'])]
    exact h0
  have hcont : ∀ S : Set ℂ, (∀ z ∈ S, R < ‖z‖) → ContinuousOn (inversion Complex.I) S := fun S hS =>
    (PlaneCurve.continuousOn_inversion _).mono fun z hz => by
      rintro rfl
      have := hS _ hz
      rw [Complex.norm_I] at this
      linarith
  have hunion : ∀ S : Set ℂ, (∀ z ∈ S, R < ‖z‖ ∧ z.im ≠ 0) → inversion Complex.I '' S ⊆
      Jordan.inside (closedCurve L) ∪ Jordan.outside (closedCurve L) := by
    rintro S hS _ ⟨z, hz, rfl⟩
    exact Jordan.mem_inside_or_mem_outside (hL z (hS z hz).1 (hS z hz).2)
  -- the upper half ring
  have hup : ∀ z : ℂ, R < ‖z‖ → 0 < z.im →
      inversion Complex.I z ∈ Jordan.outside (closedCurve L) := fun z hz h0 => by
    refine (((isPreconnected_halfRing (zero_lt_one.trans_le hR0)).image _
      (hcont _ fun z hz => hz.1)).subset_right_of_subset_union (Jordan.isOpen_inside hK.isClosed)
      (Jordan.isOpen_outside hK.isClosed) (Jordan.disjoint_inside_outside _)
      (hunion _ fun z hz => ⟨hz.1, hz.2.ne'⟩) ?_) ⟨z, ⟨hz, h0⟩, rfl⟩
    have h1 : ((R + 1 : ℝ) : ℂ) * Complex.I ∈ E := hray _ (by linarith)
    have h2 : ‖((R + 1 : ℝ) : ℂ) * Complex.I‖ = R + 1 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    refine ⟨_, ⟨_, ⟨by rw [h2]; linarith, by simp; linarith⟩, rfl⟩,
      h.inversion_mem_outside hE hd hI h1 fun e => ?_⟩
    rw [e, Complex.norm_I] at h2
    linarith
  -- the lower half ring
  have hlow : ∀ z : ℂ, R < ‖z‖ → z.im < 0 →
      inversion Complex.I z ∈ Jordan.inside (closedCurve L) := fun z hz h0 => by
    have hS : IsPreconnected {z : ℂ | R < ‖z‖ ∧ z.im < 0} := by
      convert (isPreconnected_halfRing (zero_lt_one.trans_le hR0)).image _
        Complex.continuous_conj.continuousOn using 1
      ext z
      constructor
      · exact fun hz => ⟨conj z, ⟨by rw [RCLike.norm_conj]; exact hz.1,
          by rw [Complex.conj_im]; exact neg_pos.2 hz.2⟩, Complex.conj_conj z⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨by rw [RCLike.norm_conj]; exact hu.1,
          by rw [Complex.conj_im]; exact neg_neg_iff_pos.2 hu.2⟩
    refine ((hS.image _ (hcont _ fun z hz => hz.1)).subset_left_of_subset_union
      (Jordan.isOpen_inside hK.isClosed)
      (Jordan.isOpen_outside hK.isClosed) (Jordan.disjoint_inside_outside _)
      (hunion _ fun z hz => ⟨hz.1, hz.2.ne⟩) ?_) ⟨z, ⟨hz, h0⟩, rfl⟩
    obtain ⟨γ, hγ, hγi, hγr⟩ := h.exists_jordanCurve hIL
    have h1 : Complex.I ∈ closure (Jordan.inside (closedCurve L)) := by
      refine frontier_subset_closure ?_
      rw [← hγr, Jordan.frontier_inside_range hγ hγi, hγr]
      exact mem_insert _ _
    obtain ⟨w, hw, hwI⟩ := Metric.mem_closure_iff.1 h1 (R + 1)⁻¹ (by positivity)
    have hne : w ≠ Complex.I := by
      rintro rfl
      exact hw.1 (mem_insert _ _)
    have h2 := lt_norm_inversion (by linarith) (mem_ball'.2 hwI) hne
    have h3 : inversion Complex.I (inversion Complex.I w) = w := PlaneCurve.inversion_inversion hne
    refine ⟨w, ⟨_, ⟨h2, lt_of_le_of_ne ?_ ?_⟩, h3⟩, hw⟩
    · by_contra! h0
      have := hup _ h2 h0
      rw [h3] at this
      exact (Jordan.disjoint_inside_outside _).le_bot ⟨hw, this⟩
    · intro h0
      have : inversion Complex.I w ∈ L := (hR' _ (by linarith [le_abs_self R'])).2 h0
      exact hw.1 ((mem_closedCurve_iff hne).2 this)
  refine ⟨(R + 1)⁻¹, by positivity, fun w hw => ?_⟩
  rcases eq_or_ne w Complex.I with rfl | hne
  · simp [circleHeight]
  have h2 := lt_norm_inversion (by linarith) hw hne
  have h3 : inversion Complex.I (inversion Complex.I w) = w := PlaneCurve.inversion_inversion hne
  have h4 := sign_circleHeight hne
  constructor
  · intro h0
    rw [sign_neg h0, eq_comm, sign_eq_neg_one_iff] at h4
    exact h3 ▸ hlow _ h2 h4
  · intro h0
    rw [sign_pos h0, eq_comm, sign_eq_one_iff] at h4
    exact h3 ▸ hup _ h2 h4

end IsLongCurve

end FurtherProofs.BorderedSlides

end
