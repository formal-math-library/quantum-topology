/-
The closed curve of an arc of the half plane with its corners flattened.
-/
import Canon.Lemmas.FurtherTheory.CurveFloer.VerticalEnds
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.CornerFlattening
import Canon.Lemmas.Jordan.PlaneCurve

/-!
# Flattened corners

An arc of the closed half plane and the interval between its ends form a closed curve with two
corners.  A diffeomorphism makes the arc vertical at its ends, and then one homeomorphism, which
depends on the ends alone and is smooth off them, makes lines of both corners.

## Main definitions

* `FurtherTheory.CurveFloer.IsCornerMap`: the homeomorphisms that flatten two corners.

## Main results

* `FurtherTheory.CurveFloer.exists_isCornerMap`: they exist.
* `FurtherTheory.CurveFloer.IsUpperArc.exists_flattened`: the closed curve becomes smooth.
-/

open Complex Set Filter Metric Function FloerAnalysis.CPT
open scoped Topology ContDiff ComplexConjugate

noncomputable section

namespace FurtherTheory.CurveFloer

/-- An embedded arc is a smooth curve at its inner points. -/
theorem isCurveAt_arc {u : ℝ → ℂ} {s t τ₀ : ℝ} (hu : ContDiff ℝ ∞ u) (hinj : InjOn u (uIcc s t))
    (hτ : τ₀ ∈ uIoo s t) (hd : deriv u τ₀ ≠ 0) : PlaneCurve.IsCurveAt (u '' uIcc s t) (u τ₀) := by
  set d := deriv u τ₀ with hdd
  set E : ℂ → ℂ := fun x => u (τ₀ + x.re) + (x.im : ℂ) * (I * d) with hE
  have hEs : ContDiff ℝ ∞ E := (hu.comp (contDiff_const.add reCLM.contDiff)).add
    ((ofRealCLM.contDiff.comp imCLM.contDiff).mul contDiff_const)
  have hEd : HasFDerivAt E (reCLM.smulRight d + (ofRealCLM.comp imCLM).smulRight (I * d)) 0 := by
    have h2 : HasDerivAt u d (τ₀ + (0 : ℂ).re) := by
      rw [zero_re, add_zero]
      exact (hu.differentiable (by simp) τ₀).hasDerivAt
    refine ((h2.hasFDerivAt.comp (0 : ℂ) ((reCLM.hasFDerivAt (x := 0)).const_add τ₀)).add
      ((ofRealCLM.comp imCLM).hasFDerivAt.mul_const (I * d))).congr_fderiv ?_
    ext x
    simp [mul_comm]
  have hdet : planeDet (fderiv ℝ E 0) ≠ 0 := by
    have := normSq_pos.2 hd
    rw [normSq_apply] at this
    rw [hEd.fderiv]
    simp [planeDet]
    exact this.ne'
  obtain ⟨B₀, hB₀, hBi⟩ := exists_injOn_nhds hEs.contDiffAt hdet
  obtain ⟨B, hB, hBo, h0B⟩ : ∃ B : Set ℂ, (∀ x ∈ B, x ∈ B₀ ∧ planeDet (fderiv ℝ E x) ≠ 0 ∧
      τ₀ + x.re ∈ uIoo s t) ∧ IsOpen B ∧ (0 : ℂ) ∈ B := by
    have h1 : ∀ᶠ x in 𝓝 (0 : ℂ), planeDet (fderiv ℝ E x) ≠ 0 :=
      (continuous_planeDet.comp (hEs.continuous_fderiv (by simp))).continuousAt.eventually_ne hdet
    have h2 : ∀ᶠ x in 𝓝 (0 : ℂ), τ₀ + x.re ∈ uIoo s t :=
      (by fun_prop : Continuous fun x : ℂ => τ₀ + x.re).continuousAt.eventually
        (isOpen_Ioo.mem_nhds (by
          show τ₀ + (0 : ℂ).re ∈ uIoo s t
          rwa [zero_re, add_zero]))
    have h3 : ∀ᶠ x in 𝓝 (0 : ℂ), x ∈ B₀ := hB₀
    exact _root_.eventually_nhds_iff.1 (h3.and (h1.and h2))
  obtain ⟨hUo, hψ⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv hBo hEs.contDiffOn
    (hBi.mono fun x hx => (hB x hx).1) fun x hx => bijective_of_planeDet_ne_zero (hB x hx).2.1
  set ψ := invFunOn E B
  have hψE : ∀ x ∈ B, ψ (E x) = x := fun x hx =>
    (hBi.mono fun x hx => (hB x hx).1).leftInvOn_invFunOn hx
  have hE0 : E 0 = u τ₀ := by simp [hE]
  have hEr : ∀ r : ℝ, E r = u (τ₀ + r) := fun r => by simp [hE]
  -- other times stay away
  set T : Set ℝ := {τ | ((τ - τ₀ : ℝ) : ℂ) ∈ B} with hT
  have hTo : IsOpen T := hBo.preimage (by fun_prop)
  have hcl : IsClosed (u '' (uIcc s t \ T)) :=
    ((isCompact_uIcc.diff hTo).image hu.continuous).isClosed
  have hmem : u τ₀ ∈ E '' B ∩ (u '' (uIcc s t \ T))ᶜ :=
    ⟨hE0 ▸ mem_image_of_mem E h0B, fun ⟨τ, h, he⟩ => h.2 (by
      rw [hinj h.1 (uIoo_subset_uIcc_self hτ) he]
      simpa [hT] using h0B)⟩
  refine ⟨E '' B ∩ (u '' (uIcc s t \ T))ᶜ, fun z => (ψ z).im, hUo.inter hcl.isOpen_compl, hmem,
    imCLM.contDiff.comp_contDiffOn (hψ.mono inter_subset_left), fun h => ?_, ?_⟩
  · have hψd := (hψ.contDiffAt (hUo.mem_nhds hmem.1)).differentiableAt (by simp)
    have h1 : fderiv ℝ (fun z => (ψ z).im) (u τ₀) = imCLM.comp (fderiv ℝ ψ (u τ₀)) :=
      (imCLM.hasFDerivAt.comp (u τ₀) hψd.hasFDerivAt).fderiv
    have h2 : (fderiv ℝ ψ (u τ₀)).comp (fderiv ℝ E 0) = ContinuousLinearMap.id ℝ ℂ := by
      rw [← hE0] at hψd ⊢
      rw [← fderiv_comp (0 : ℂ) hψd (hEs.differentiable (by simp) 0)]
      have h3 : ψ ∘ E =ᶠ[𝓝 0] id := eventually_of_mem (hBo.mem_nhds h0B) hψE
      rw [h3.fderiv_eq, fderiv_id]
    rw [h1] at h
    have h3 := DFunLike.congr_fun h (fderiv ℝ E 0 I)
    have h4 := DFunLike.congr_fun h2 I
    simp only [ContinuousLinearMap.comp_apply] at h3 h4
    rw [h4] at h3
    simp at h3
  · ext z
    constructor
    · rintro ⟨⟨τ, hτ', rfl⟩, hz⟩
      refine ⟨?_, hz⟩
      have hτT : τ ∈ T := by_contra fun h => hz.2 ⟨τ, ⟨hτ', h⟩, rfl⟩
      have h1 := hψE _ hτT
      rw [hEr, add_sub_cancel] at h1
      show (ψ (u τ)).im = 0
      rw [h1, ofReal_im]
    · rintro ⟨hz0, ⟨x, hx, rfl⟩, hz⟩
      refine ⟨?_, ⟨x, hx, rfl⟩, hz⟩
      have h1 : x.im = 0 := by
        have : (ψ (E x)).im = 0 := hz0
        rwa [hψE x hx] at this
      have h2 : x = (x.re : ℂ) := Complex.ext rfl (by simpa using h1)
      rw [h2, hEr]
      exact mem_image_of_mem u (uIoo_subset_uIcc_self (hB x hx).2.2)

/-- A homeomorphism that is smooth both ways near a point carries smooth curves to smooth
curves. -/
theorem isCurveAt_image {X : Set ℂ} {z : ℂ} (h : PlaneCurve.IsCurveAt X z) (K : ℂ ≃ₜ ℂ)
    (hK : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ K x ∧ ContDiffAt ℝ ∞ K.symm (K x)) :
    PlaneCurve.IsCurveAt (K '' X) (K z) := by
  obtain ⟨U, f, hU, hzU, hf, hdf, hX⟩ := h
  obtain ⟨O, hKO, hO, hz⟩ := _root_.eventually_nhds_iff.1 hK
  refine ⟨K '' (U ∩ O), f ∘ K.symm, K.isOpenMap _ (hU.inter hO), mem_image_of_mem K ⟨hzU, hz⟩, ?_,
    fun h0 => hdf ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine (ContDiffAt.comp (K x) ?_ (hKO x hx.2).2).contDiffWithinAt
    rw [K.symm_apply_apply]
    exact hf.contDiffAt (hU.mem_nhds hx.1)
  · have h1 : DifferentiableAt ℝ (f ∘ K.symm) (K z) := by
      refine DifferentiableAt.comp (K z) ?_ ((hKO z hz).2.differentiableAt (by simp))
      rw [K.symm_apply_apply]
      exact (hf.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
    have h2 := fderiv_comp z h1 ((hKO z hz).1.differentiableAt (by simp))
    rw [h0, ContinuousLinearMap.zero_comp] at h2
    rw [← h2]
    congr 1
    ext x
    simp
  · ext w
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
      obtain rfl := K.injective hyx
      refine ⟨?_, mem_image_of_mem K hy⟩
      have := (hX.subset ⟨hx, hy.1⟩).1
      simpa using this
    · rintro ⟨h0, x, hx, rfl⟩
      refine ⟨mem_image_of_mem K (hX.symm.subset ⟨?_, hx.1⟩).1, mem_image_of_mem K hx⟩
      simpa using h0

/-- A homeomorphism makes a line of a horizontal ray and a vertical one. -/
theorem exists_corner {P σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {N : Set ℂ} (hN : IsOpen N)
    (hP : (P : ℂ) ∈ N) :
    ∃ (F : ℂ ≃ₜ ℂ) (v : ℂ), (∀ z ∉ N, F z = z) ∧ F P = P ∧
      (∀ z : ℂ, z ≠ P → ContDiffAt ℝ ∞ F z ∧ ContDiffAt ℝ ∞ F.symm (F z)) ∧ ‖v‖ = 1 ∧
      ∀ᶠ z in 𝓝 (P : ℂ), inner ℝ v (F z - P) = 0 ↔
        (z.im = 0 ∧ 0 ≤ σ * (z.re - P)) ∨ (z.re = P ∧ 0 ≤ z.im) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hN P hP
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, exp (θ * I) = σ := by
    rcases hσ with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨Real.pi, by rw [exp_pi_mul_I]; simp⟩
  have hI : exp ((Real.pi / 2 : ℝ) * I) = I := by
    push_cast
    exact exp_pi_div_two_mul_I
  obtain ⟨Φ, h1, h2, h3, h4, v, hv, h5⟩ :=
    FloerTheory.BorderedUniqueness.Baer.exists_flattening (θ₁ := θ) (θ₂ := Real.pi / 2)
      (by
        rw [hθ, hI]
        intro h
        have := congrArg Complex.im h
        simp at this) hρ
  rw [hθ, hI] at h5
  let F : ℂ ≃ₜ ℂ :=
    { toFun := fun z => Φ (z - P) + P
      invFun := fun z => Φ.symm (z - P) + P
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hsub : ∀ z : ℂ, ContDiffAt ℝ ∞ (fun w : ℂ => w - P) z := fun z =>
    contDiffAt_id.sub contDiffAt_const
  refine ⟨F, v, fun z hz => ?_, ?_, fun z hz => ⟨?_, ?_⟩, hv, ?_⟩
  · show Φ (z - P) + P = z
    rw [h1, sub_add_cancel]
    by_contra h
    exact hz (hball (mem_ball_iff_norm.2 (not_le.1 h)))
  · show Φ (P - P) + P = P
    rw [sub_self, h2, zero_add]
  · exact ((h4 _ (sub_ne_zero.2 hz)).1.comp z (hsub z)).add contDiffAt_const
  · have h0 : Φ (z - P) ≠ 0 := norm_ne_zero_iff.1 (by
      rw [h3]
      exact norm_ne_zero_iff.2 (sub_ne_zero.2 hz))
    have h6 : ContDiffAt ℝ ∞ Φ.symm (F z - P) := by
      show ContDiffAt ℝ ∞ Φ.symm (Φ (z - P) + P - P)
      rw [add_sub_cancel_right]
      exact (h4 _ h0).2
    exact (h6.comp (F z) (hsub _)).add contDiffAt_const
  · filter_upwards [closedBall_mem_nhds (P : ℂ) (half_pos hρ)] with z hz
    have h6 : inner ℝ v (F z - P) = (Φ (z - P) * conj v).re := by
      show inner ℝ v (Φ (z - P) + P - P) = _
      rw [add_sub_cancel_right, Complex.inner, mul_comm]
    rw [h6, h5 _ (mem_closedBall_iff_norm.1 hz)]
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    refine or_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h => ?_, fun h => ?_⟩
    · have hr := congrArg Complex.re h
      have hi := congrArg Complex.im h
      rw [← ofReal_mul, ofReal_re, sub_re, ofReal_re] at hr
      rw [← ofReal_mul, ofReal_im, sub_im, ofReal_im, sub_zero] at hi
      refine ⟨hi, ?_⟩
      rw [hr, mul_comm, mul_assoc, hσσ, mul_one]
      exact norm_nonneg _
    · have h7 : z - P = ((z.re - P : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h.1])
      have h8 : ‖z - P‖ = σ * (z.re - P) := by
        rw [h7, norm_real, Real.norm_eq_abs, ← abs_of_nonneg h.2, abs_mul]
        rcases hσ with rfl | rfl <;> simp
      rw [h8, ← ofReal_mul, mul_comm, ← mul_assoc, hσσ, one_mul, h7]
    · have hr := congrArg Complex.re h
      have hi := congrArg Complex.im h
      simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        sub_im, sub_zero, mul_im, add_zero] at hr hi
      exact ⟨by linarith, by rw [hi]; exact norm_nonneg _⟩
    · have h7 : z - P = (z.im : ℂ) * I := Complex.ext (by simp [h.1]) (by simp)
      rw [h7, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg h.2]

/-- A homeomorphism of the plane that makes a line of the horizontal and the vertical ray at each
end of an interval of the axis: `v` gives the normals of the two lines. -/
structure IsCornerMap (a b : ℝ) (F : ℂ ≃ₜ ℂ) (v : Bool → ℂ) : Prop where
  apply_left : F a = a
  apply_right : F b = b
  contDiffAt : ∀ z : ℂ, z ≠ a → z ≠ b → ContDiffAt ℝ ∞ F z ∧ ContDiffAt ℝ ∞ F.symm (F z)
  norm_normal : ∀ i, ‖v i‖ = 1
  left_iff : ∀ᶠ z in 𝓝 (a : ℂ), inner ℝ (v true) (F z - a) = 0 ↔
    (z.im = 0 ∧ a ≤ z.re) ∨ (z.re = a ∧ 0 ≤ z.im)
  right_iff : ∀ᶠ z in 𝓝 (b : ℂ), inner ℝ (v false) (F z - b) = 0 ↔
    (z.im = 0 ∧ z.re ≤ b) ∨ (z.re = b ∧ 0 ≤ z.im)

/-- Such a homeomorphism exists. -/
theorem exists_isCornerMap {a b : ℝ} (hab : a ≠ b) : ∃ F v, IsCornerMap a b F v := by
  obtain ⟨N, N', hN, hN', haN, hbN', hNN⟩ := t2_separation (ofReal_injective.ne hab)
  obtain ⟨F, v, h1, h2, h3, h4, h5⟩ := exists_corner (P := a) (σ := 1) (.inl rfl) hN haN
  obtain ⟨F', v', h1', h2', h3', h4', h5'⟩ := exists_corner (P := b) (σ := -1) (.inr rfl) hN' hbN'
  have haF' : F' a = a := h1' _ (disjoint_left.1 hNN haN)
  have hbF : F b = b := h1 _ (disjoint_right.1 hNN hbN')
  refine ⟨F'.trans F, fun i => if i then v else v', ⟨?_, ?_, fun z hza hzb => ⟨?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · rw [Homeomorph.trans_apply, haF', h2]
  · rw [Homeomorph.trans_apply, h2', hbF]
  · exact (h3 _ fun h => hza (F'.injective (h.trans haF'.symm))).1.comp z (h3' z hzb).1
  · have e1 := (h3 _ fun h => hza (F'.injective (h.trans haF'.symm))).2
    have e2 : ContDiffAt ℝ ∞ F'.symm (F.symm (F (F' z))) := by
      rw [F.symm_apply_apply]
      exact (h3' z hzb).2
    exact e2.comp (F (F' z)) e1
  · rintro (_ | _)
    exacts [h4', h4]
  · filter_upwards [h5, hN.mem_nhds haN] with z hz hzN
    rw [Homeomorph.trans_apply, h1' z (disjoint_left.1 hNN hzN), if_pos rfl, hz, one_mul,
      sub_nonneg]
  · filter_upwards [h5', hN'.mem_nhds hbN'] with z hz hzN
    have hz' : F' z ∈ N' := by
      by_contra h
      have := F'.injective (h1' _ h)
      exact h (this.symm ▸ hzN)
    rw [Homeomorph.trans_apply, h1 _ (disjoint_right.1 hNN hz'), if_neg (by simp), hz, neg_one_mul,
      neg_sub, sub_nonneg]

/-- The closed curve of an arc is smooth off the ends of the arc. -/
theorem IsUpperArc.isCurveAt {u : ℝ → ℂ} {s t : ℝ} (hu : IsUpperArc u s t) {z : ℂ}
    (hz : z ∈ upperCurve u s t) (hs : z ≠ u s) (ht : z ≠ u t) :
    PlaneCurve.IsCurveAt (upperCurve u s t) z := by
  have hacl : IsClosed (u '' uIcc s t) := (isCompact_uIcc.image hu.contDiff.continuous).isClosed
  have hscl : IsClosed (segment ℝ (u t) (u s)) :=
    (Jordan.isArc_segment hu.apply_ne.symm).isCompact.isClosed
  by_cases hzA : z ∈ u '' uIcc s t
  · obtain ⟨τ, hτ, rfl⟩ := hzA
    have hi : τ ∈ uIoo s t := by
      rcases eq_or_eq_or_mem_uIoo hτ with rfl | rfl | hi
      exacts [absurd rfl hs, absurd rfl ht, hi]
    refine (isCurveAt_arc hu.contDiff hu.injOn hi (hu.deriv_ne τ hτ)).of_inter_eq hscl.isOpen_compl
      (fun h => (hu.im_pos τ hi).ne' ((mem_segment_iff hu.end_im hu.start_im).1 h).1) ?_
    rw [upperCurve, union_inter_distrib_right, inter_compl_self, union_empty]
  · have hseg := (mem_segment_iff hu.end_im hu.start_im).1 (hz.resolve_left hzA)
    have hi : z.re ∈ uIoo (u t).re (u s).re := by
      rcases eq_or_eq_or_mem_uIoo hseg.2 with h | h | h
      · exact absurd (Complex.ext h (hseg.1.trans hu.end_im.symm)) ht
      · exact absurd (Complex.ext h (hseg.1.trans hu.start_im.symm)) hs
      · exact h
    refine ⟨(u '' uIcc s t)ᶜ ∩ {w | w.re ∈ uIoo (u t).re (u s).re}, fun w => w.im,
      hacl.isOpen_compl.inter (isOpen_Ioo.preimage continuous_re), ⟨hzA, hi⟩,
      imCLM.contDiff.contDiffOn, fun h => ?_, ?_⟩
    · have h1 : fderiv ℝ (fun w : ℂ => w.im) z = imCLM := imCLM.hasFDerivAt.fderiv
      rw [h1] at h
      have := DFunLike.congr_fun h I
      simp at this
    · ext w
      constructor
      · rintro ⟨hw, hw1, hw2⟩
        exact ⟨((mem_segment_iff hu.end_im hu.start_im).1 (hw.resolve_left hw1)).1, hw1, hw2⟩
      · rintro ⟨hw, hw1, hw2⟩
        exact ⟨.inr ((mem_segment_iff hu.end_im hu.start_im).2 ⟨hw, uIoo_subset_uIcc_self hw2⟩),
          hw1, hw2⟩

/-- A set that is a line near a point is a smooth curve there. -/
theorem isCurveAt_of_eventually {X : Set ℂ} {p v : ℂ} (hv : ‖v‖ = 1)
    (h : ∀ᶠ z in 𝓝 p, z ∈ X ↔ inner ℝ v (z - p) = 0) : PlaneCurve.IsCurveAt X p := by
  obtain ⟨U, hU, hUo, hp⟩ := _root_.eventually_nhds_iff.1 h
  have hd : HasFDerivAt (fun z => inner ℝ v (z - p)) (innerSL ℝ v) p :=
    (innerSL ℝ v).hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p)
  refine ⟨U, fun z => inner ℝ v (z - p), hUo, hp,
    ((innerSL ℝ v).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn, fun h0 => ?_, ?_⟩
  · rw [hd.fderiv] at h0
    have := congrArg norm h0
    rw [innerSL_apply_norm, hv, norm_zero] at this
    exact one_ne_zero this
  · ext z
    exact ⟨fun hz => ⟨(hU z hz.2).1 hz.1, hz.2⟩, fun hz => ⟨(hU z hz.2).2 hz.1, hz.2⟩⟩

/-- The closed curve meets the axis in the interval. -/
theorem IsUpperArc.mem_upperCurve_of_im_eq {u : ℝ → ℂ} {s t : ℝ} (hu : IsUpperArc u s t) {z : ℂ}
    (hz : z.im = 0) : z ∈ upperCurve u s t ↔ z.re ∈ uIcc (u s).re (u t).re := by
  have h := mem_segment_iff (z := z) hu.end_im hu.start_im
  rw [uIcc_comm] at h
  refine ⟨fun h1 => ?_, fun h1 => .inr (h.2 ⟨hz, h1⟩)⟩
  rcases h1 with h1 | h1
  · rcases hu.eq_or_eq_of_im h1 hz with rfl | rfl
    exacts [left_mem_uIcc, right_mem_uIcc]
  · exact (h.1 h1).2

/-- The closed curve is the arc above the axis. -/
theorem IsUpperArc.mem_upperCurve_of_im_pos {u : ℝ → ℂ} {s t : ℝ} (hu : IsUpperArc u s t) {z : ℂ}
    (hz : 0 < z.im) : z ∈ upperCurve u s t ↔ z ∈ u '' uIcc s t :=
  or_iff_left fun h => hz.ne' ((mem_segment_iff hu.end_im hu.start_im).1 h).1

/-- **The flattened curve.**  The closed curve of an arc becomes a smooth curve after a
diffeomorphism of the half plane that makes the ends vertical and the flattening of the corners. -/
theorem IsUpperArc.exists_flattened {u : ℝ → ℂ} {s t : ℝ} (hu : IsUpperArc u s t)
    (hlt : (u s).re < (u t).re) {F : ℂ ≃ₜ ℂ} {v : Bool → ℂ}
    (hF : IsCornerMap (u s).re (u t).re F v) :
    ∃ (H : ℂ ≃ₜ ℂ) (γ : Circle → ℂ), ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ H.symm ∧
      (∀ z, 0 < planeDet (fderiv ℝ H z)) ∧ (∀ z, z.im = 0 → H z = z) ∧
      (∀ z, SignType.sign (H z).im = SignType.sign z.im) ∧ Continuous γ ∧ Injective γ ∧
      range γ = H.symm.trans F '' upperCurve u s t ∧
      (∀ p ∈ range γ, PlaneCurve.IsCurveAt (range γ) p) ∧
      (∀ᶠ z in 𝓝 (u s), z ∈ range γ ↔ inner ℝ (v true) (z - u s) = 0) ∧
      (∀ᶠ z in 𝓝 (u t), z ∈ range γ ↔ inner ℝ (v false) (z - u t) = 0) ∧
      ∀ z, z.im < 0 → F z ∈ Jordan.outside (range γ) := by
  set a := (u s).re with ha
  set b := (u t).re with hb
  have hus : u s = (a : ℂ) := Complex.ext (by simp [ha]) (by simp [hu.start_im])
  have hut : u t = (b : ℂ) := Complex.ext (by simp [hb]) (by simp [hu.end_im])
  obtain ⟨Θ, hΘ, hax, hsign, hs, ht⟩ := hu.exists_vertical
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  let H : ℂ ≃ₜ ℂ :=
    { toFun := Θ 1
      invFun := Θ' 1
      left_inv := fun z => (hinv 1 z).1
      right_inv := fun z => (hinv 1 z).2
      continuous_toFun := (hΘ.contDiff 1).continuous
      continuous_invFun := (hΘ'.contDiff 1).continuous }
  set K : ℂ ≃ₜ ℂ := H.symm.trans F with hK
  obtain ⟨γ, hγ, hγi, hγr⟩ := hu.isJordanCurve
  have hr : range (K ∘ γ) = K '' upperCurve u s t := by rw [range_comp, hγr]
  have hmem : ∀ z, F z ∈ range (K ∘ γ) ↔ Θ 1 z ∈ upperCurve u s t := fun z => by
    have : F z = K (Θ 1 z) := congrArg F (hinv 1 z).1.symm
    rw [hr, this, K.injective.mem_set_image]
  have hneg : ∀ z, z.im < 0 → Θ 1 z ∉ upperCurve u s t := fun z hz h => by
    have h1 : 0 ≤ (Θ 1 z).im := hu.upperCurve_subset h
    have h2 := hsign 1 z
    rw [sign_neg hz, sign_eq_neg_one_iff] at h2
    exact absurd h1 (not_le.2 h2)
  have hpos : ∀ z, 0 < z.im → (Θ 1 z ∈ upperCurve u s t ↔ Θ 1 z ∈ u '' uIcc s t) := fun z hz => by
    have h2 := hsign 1 z
    rw [sign_pos hz, sign_eq_one_iff] at h2
    exact hu.mem_upperCurve_of_im_pos h2
  -- the corners before the flattening
  have hleft : ∀ᶠ z in 𝓝 (a : ℂ), Θ 1 z ∈ upperCurve u s t ↔
      (z.im = 0 ∧ a ≤ z.re) ∨ (z.re = a ∧ 0 ≤ z.im) := by
    have hab : ∀ᶠ z in 𝓝 (a : ℂ), z.re < b :=
      continuous_re.continuousAt.eventually_lt_const (by simpa using hlt)
    rw [hus] at hs
    filter_upwards [hs, hab] with z hz hzb
    rcases lt_trichotomy z.im 0 with h | h | h
    · exact iff_of_false (hneg z h) fun h1 => h1.elim (fun h1 => h.ne h1.1) fun h1 => h.not_ge h1.2
    · rw [hax 1 z h, hu.mem_upperCurve_of_im_eq h, uIcc_of_lt hlt, mem_Icc]
      exact ⟨fun h1 => .inl ⟨h, h1.1⟩,
        fun h1 => ⟨h1.elim (fun h1 => h1.2) fun h1 => h1.1.ge, hzb.le⟩⟩
    · rw [hpos z h, hz h.le, ofReal_re]
      exact ⟨fun h1 => .inr ⟨h1, h.le⟩,
        fun h1 => h1.elim (fun h1 => absurd h1.1 h.ne') fun h1 => h1.1⟩
  have hright : ∀ᶠ z in 𝓝 (b : ℂ), Θ 1 z ∈ upperCurve u s t ↔
      (z.im = 0 ∧ z.re ≤ b) ∨ (z.re = b ∧ 0 ≤ z.im) := by
    have hab : ∀ᶠ z in 𝓝 (b : ℂ), a < z.re :=
      continuous_re.continuousAt.eventually_const_lt (by simpa using hlt)
    rw [hut] at ht
    filter_upwards [ht, hab] with z hz hzb
    rcases lt_trichotomy z.im 0 with h | h | h
    · exact iff_of_false (hneg z h) fun h1 => h1.elim (fun h1 => h.ne h1.1) fun h1 => h.not_ge h1.2
    · rw [hax 1 z h, hu.mem_upperCurve_of_im_eq h, uIcc_of_lt hlt, mem_Icc]
      exact ⟨fun h1 => .inl ⟨h, h1.2⟩,
        fun h1 => ⟨hzb.le, h1.elim (fun h1 => h1.2) fun h1 => h1.1.le⟩⟩
    · rw [hpos z h, hz h.le, ofReal_re]
      exact ⟨fun h1 => .inr ⟨h1, h.le⟩,
        fun h1 => h1.elim (fun h1 => absurd h1.1 h.ne') fun h1 => h1.1⟩
  have htrans : ∀ {P : ℂ}, F P = P → Tendsto F.symm (𝓝 P) (𝓝 P) := fun {P} h => by
    have := F.symm.continuous.tendsto P
    rwa [F.symm_apply_eq.2 h.symm] at this
  have hflat : ∀ᶠ z in 𝓝 (u s), z ∈ range (K ∘ γ) ↔ inner ℝ (v true) (z - u s) = 0 := by
    rw [hus]
    filter_upwards [(htrans hF.apply_left).eventually (hleft.and hF.left_iff)] with z hz
    rw [F.apply_symm_apply] at hz
    rw [hz.2, ← hz.1, ← hmem, F.apply_symm_apply]
  have hflat' : ∀ᶠ z in 𝓝 (u t), z ∈ range (K ∘ γ) ↔ inner ℝ (v false) (z - u t) = 0 := by
    rw [hut]
    filter_upwards [(htrans hF.apply_right).eventually (hright.and hF.right_iff)] with z hz
    rw [F.apply_symm_apply] at hz
    rw [hz.2, ← hz.1, ← hmem, F.apply_symm_apply]
  refine ⟨H, K ∘ γ, hΘ.contDiff 1, hΘ'.contDiff 1,
    fun z => det_eq_planeDet _ ▸ hΘ.det_fderiv_pos 1 z, hax 1, hsign 1, K.continuous.comp hγ,
    K.injective.comp hγi, hr, fun p hp => ?_, hflat, hflat', fun z hz => ?_⟩
  · rw [hr] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    have hHs : ∀ {w : ℂ}, w.im = 0 → H.symm w = w := fun {w} hw =>
      H.symm_apply_eq.2 (hax 1 w hw).symm
    by_cases hzs : z = u s
    · have : K z = u s := by
        rw [hK, Homeomorph.trans_apply, hzs, hHs hu.start_im, hus, hF.apply_left]
      rw [this]
      exact isCurveAt_of_eventually (hF.norm_normal true) hflat
    by_cases hzt : z = u t
    · have : K z = u t := by
        rw [hK, Homeomorph.trans_apply, hzt, hHs hu.end_im, hut, hF.apply_right]
      rw [this]
      exact isCurveAt_of_eventually (hF.norm_normal false) hflat'
    rw [hr]
    refine isCurveAt_image (hu.isCurveAt hz hzs hzt) K ?_
    filter_upwards [isOpen_ne.mem_nhds hzs, isOpen_ne.mem_nhds hzt] with x hxs hxt
    have h1 : H.symm x ≠ (a : ℂ) := fun h => hxs (by
      rw [← hus, H.symm_apply_eq] at h
      exact h.trans (hax 1 _ hu.start_im))
    have h2 : H.symm x ≠ (b : ℂ) := fun h => hxt (by
      rw [← hut, H.symm_apply_eq] at h
      exact h.trans (hax 1 _ hu.end_im))
    have h3 := hF.contDiffAt _ h1 h2
    exact ⟨h3.1.comp x (hΘ'.contDiff 1).contDiffAt,
      (hΘ.contDiff 1).contDiffAt.comp (K x) h3.2⟩
  · have h1 : F z = K (Θ 1 z) := congrArg F (hinv 1 z).1.symm
    have h2 : F z ∉ range (K ∘ γ) := fun h => hneg z hz ((hmem z).1 h)
    refine (Jordan.mem_inside_or_mem_outside h2).resolve_left fun h => ?_
    rw [hr, Jordan.inside_image, h1, K.injective.mem_set_image] at h
    have h3 := hsign 1 z
    rw [sign_neg hz, sign_eq_neg_one_iff] at h3
    exact absurd (hu.im_pos_of_mem_inside h) (not_lt.2 h3.le)

end FurtherTheory.CurveFloer
