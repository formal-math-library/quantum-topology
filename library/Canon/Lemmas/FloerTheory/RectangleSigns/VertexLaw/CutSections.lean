/-
The pieces at an infinite end cut off late and glued.
-/
import Canon.Lemmas.FloerApplications.Signs.CutSection
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.GluedCutSection
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.Readings
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndPotentials
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexFrame
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.GluedFirst
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberRepFamily
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedEnds

/-!
# The pieces at an infinite end cut off

The solutions of a rectangle and a disc joined at an infinite end, multiplied by a cut-off that
vanishes late at both infinite ends, are near them in the norm of the sections.  Moved apart and
added they are for long necks the field glued at that end, a decaying section near the spliced
section, in a chart family glued from the two.

## Main definitions

* `FloerTheory.RectangleSigns.cutField`: a field cut off late at both infinite ends.

## Main results

* `FloerTheory.RectangleSigns.exists_cut_sections`: cuts are near in norm.
* `FloerTheory.RectangleSigns.rep_frameSections_shiftPair`: the values of the glued section.
* `FloerTheory.RectangleSigns.exists_cut_vertex`: the cuts and the glued section near the spliced
  one.
* `FloerTheory.RectangleSigns.isGluedChart_last`, `FloerTheory.RectangleSigns.isGluedChart_first`:
  the glued chart family.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer
open FloerAnalysis FloerAnalysis.Punctured
open FarFloer.Signs (middleCutoff middleCutoff_eq_one middleCutoff_eq_zero isCutoff_middleCutoff
  contDiff_middleCutoff exists_bound_middleCutoff exists_slope_middleCutoff shiftPair
  exists_norm_shiftPair_sub_le)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- A field cut off late at both infinite ends: one up to the time `N`, zero beyond `N + 1`. -/
def cutField (N : ℝ) (f : ℝ × ℝ → Fin d → ℂ) (a : ℝ × ℝ) : Fin d → ℂ :=
  middleCutoff N a.2 • f a

/-- It vanishes late. -/
theorem cutField_eq_zero (f : ℝ × ℝ → Fin d → ℂ) {N : ℝ} {a : ℝ × ℝ} (h : N + 1 ≤ |a.2|) :
    cutField N f a = 0 := by
  rw [cutField, middleCutoff_eq_zero h, zero_smul]

/-- It is no larger. -/
theorem norm_cutField_le (N : ℝ) (f : ℝ × ℝ → Fin d → ℂ) (a : ℝ × ℝ) :
    ‖cutField N f a‖ ≤ ‖f a‖ := by
  rw [cutField, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) ((isCutoff_middleCutoff N).abs_le_one _)

/-- The late cut-off is a cut-off of the strip without punctures before it. -/
theorem isShiftCut_middleCutoff {C : Finset ℝ} {N : ℝ} (hN : ∀ c ∈ C, |c| + 1 ≤ N) :
    IsShiftCut C C (middleCutoff N) 0 := by
  refine ⟨isCutoff_middleCutoff N, fun c hc t ht => ?_, fun c _ => by simp⟩
  have hc' : |c| + 1 ≤ N := hN c (hc.elim id fun h => by simpa using h)
  rw [middleCutoff_eq_one (R := N) (t := c) (by linarith),
    middleCutoff_eq_one (R := N) (t := t) (by linarith [abs_sub_abs_le_abs_sub t c])]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The sections of strips with the same punctures are the same. -/
theorem exists_rep_eq_of_punctures {C C' : Finset ℝ} {hC : IsSpaced C} {hC' : IsSpaced C'}
    (e : C = C') (ξ : PuncturedSections d hC p) :
    ∃ ξ' : PuncturedSections d hC' p, rep ξ' = rep ξ := by
  subst e
  exact ⟨ξ, rfl⟩

/-- **Cuts are near in norm.** -/
theorem exists_cut_sections (hp' : p ≠ ⊤) {C : Finset ℝ} {hC : IsSpaced C}
    (ξ : PuncturedSections d hC p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℝ, ∀ N ≥ N₀, ∃ η : PuncturedSections d hC p,
      rep η = cutField N (rep ξ) ∧ ‖η - ξ‖ ≤ δ := by
  obtain ⟨K, hK⟩ := exists_slope_middleCutoff
  set A := (1 + 2 * √(1 + 9 * (C.card : ℝ)) + |K|) * (1 + 9 * (C.card : ℝ)) + 1 with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨u, hu, hue⟩ := GLUA.exists_tail hp' (ξ : Lp (TR.Jet d) p (puncturedMeasure C))
    (A := fun r => {t : ℝ | r ≤ |t|})
    (fun r => measurableSet_le measurable_const continuous_abs.measurable)
    fun t => (eventually_gt_atTop |t|).mono fun r hr => by simpa using hr
  obtain ⟨r, hr⟩ := eventually_atTop.1
    ((tendsto_zero_iff_norm_tendsto_zero.1 hu).eventually_le_const (div_pos hδ hA0))
  refine ⟨max r (∑ c ∈ C, (|c| + 1)), fun N hN => ?_⟩
  have hcut := isShiftCut_middleCutoff (C := C) (N := N) fun c hc =>
    ((Finset.single_le_sum (f := fun c => |c| + 1) (fun c _ => by positivity) hc).trans
      (le_max_right _ _)).trans hN
  set η := shiftSections (hC' := hC) hcut ξ with hη
  refine ⟨η, funext fun a => ?_, ?_⟩
  · by_cases ha : a ∈ puncturedStrip C
    · refine eqOn_puncturedStrip_of_ae ?_ (continuousOn_rep _) (((contDiff_middleCutoff
        N).continuous.comp continuous_snd).continuousOn.smul (continuousOn_rep ξ)) ha
      filter_upwards [rep_shiftSections_ae (hC' := hC) hcut ξ] with x hx
      simpa [moveTime, hη] using hx
    · rw [rep_of_notMem _ ha, cutField, rep_of_notMem _ ha, smul_zero]
  · have e : shiftJets hcut (ξ : Lp (TR.Jet d) p (puncturedMeasure C)) - ξ =
        shiftJets hcut (u N) - u N := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (shiftJets hcut (ξ : Lp (TR.Jet d) p (puncturedMeasure C)))
          (ξ : Lp (TR.Jet d) p (puncturedMeasure C)),
        Lp.coeFn_sub (shiftJets hcut (u N)) (u N),
        coeFn_shiftJets hcut (ξ : Lp (TR.Jet d) p (puncturedMeasure C)),
        coeFn_shiftJets hcut (u N), hue N] with x e₁ e₂ e₃ e₄ e₅
      have hm : moveTime (0 : ℝ) x = x := by simp [moveTime]
      simp only [e₁, e₂, Pi.sub_apply, e₃, e₄, hm]
      rcases le_or_gt N |x.2| with hx | hx
      · rw [e₅ hx]
      · have hev : middleCutoff N =ᶠ[𝓝 x.2] fun _ => (1 : ℝ) := by
          filter_upwards [continuous_abs.continuousAt.eventually (eventually_lt_nhds hx)]
            with t ht using middleCutoff_eq_one (le_of_lt ht)
        have hu' : (scale C x : ℂ) * (unscale C x : ℂ) = 1 := by
          exact_mod_cast (scale_spec C x).2.2
        simp [Punctured.shiftField, hev.eq_of_nhds, hev.deriv_eq, hm, hu', jetPull_one]
    have hb := (norm_shiftJets_le (V := Fin d → ℂ) (p := p) hcut (K := |K|)
      fun t => (hK N t).trans (le_abs_self K))
    have huN : ‖u N‖ ≤ δ / A := hr N ((le_max_left _ _).trans hN)
    calc ‖η - ξ‖ = ‖shiftJets hcut (u N) - u N‖ := by
          rw [← e, Submodule.coe_norm, Submodule.coe_sub, hη, coe_shiftSections]
      _ ≤ (A - 1) * ‖u N‖ + ‖u N‖ := by
          refine norm_sub_le_of_le ?_ le_rfl
          rw [hA, add_sub_cancel_right]
          exact ContinuousLinearMap.le_of_opNorm_le _ hb _
      _ = A * ‖u N‖ := by ring
      _ ≤ A * (δ / A) := mul_le_mul_of_nonneg_left huN hA0.le
      _ = δ := mul_div_cancel₀ _ hA0.ne'

variable {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {j : Bool} {T N : ℝ}

/-- The move to the frame of the disc in the shifts of the pieces. -/
theorem add_glueShift_sub (j : Bool) (T : ℝ) (q : ℝ × ℝ) :
    moveTime (glueShift T !j) (q + (0, glueShift T j)) = discMove j T q := by
  cases j <;> ext <;> simp [moveTime, discMove, glueShift, GLUA.pieceShift]
  ring

/-- **The values of two late sections glued**, in the frame of the rectangle. -/
theorem rep_frameSections_shiftPair (hC₀ : C (!j) = ∅) (hL : IsLongNeck C T) (hT : N + 2 ≤ T)
    (hN : ∀ c ∈ C j, |c| + 1 ≤ N) (η : ∀ k, PuncturedSections d (hC k) p)
    (hη : ∀ k, ∀ q : ℝ × ℝ, N ≤ |q.2| → rep (η k) q = 0) :
    rep (frameSections hC hC₀ hL (shiftPair hL (η false) (η true))) =
      fun q => rep (η j) q + rep (η !j) (discMove j T q) := by
  funext q
  have hempty : puncturedStrip (C !j) = strip := by simp [puncturedStrip, hC₀]
  by_cases hq : q ∈ puncturedStrip (C j)
  · refine eqOn_puncturedStrip_of_ae ?_ (continuousOn_rep _) (g := fun q =>
      rep (η j) q + rep (η !j) (discMove j T q)) ((continuousOn_rep _).add
      ((continuousOn_rep (η !j)).comp (continuous_id.add continuous_const).continuousOn
        fun a ha => hempty ▸ discMove_mem_strip ha.1)) hq
    have key : ∀ k, ∀ᵐ x ∂puncturedMeasure (gluePunctures C T),
        rep (shiftSections (hC' := hL.isSpaced hC) (hL.isShiftCut_splice k) (η k)) x =
          rep (η k) (moveTime (glueShift T k) x) := fun k => by
      filter_upwards [rep_shiftSections_ae (hC' := hL.isSpaced hC) (hL.isShiftCut_splice k) (η k)]
        with x hx
      rw [hx]
      rcases le_or_gt N |(moveTime (glueShift T k) x).2| with h | h
      · rw [hη k _ h, smul_zero]
      · obtain ⟨h₁, h₂⟩ := abs_lt.1 h
        have hcut : spliceCut T k x.2 = 1 := by
          cases k
          · simp [moveTime, glueShift] at h₁ h₂
            exact GLUA.leftCutoff_eq_one (by linarith)
          · simp [moveTime, glueShift] at h₁ h₂
            exact GLUA.rightCutoff_eq_one (by linarith)
        rw [hcut, one_smul]
    filter_upwards [ae_moveTime (key j) (C j) (-glueShift T j),
      ae_moveTime (key !j) (C j) (-glueShift T j)] with x h₁ h₂
    rw [moveTime_frame] at h₁ h₂
    rw [add_glueShift_sub] at h₂
    have e : moveTime (glueShift T j) (x + (0, glueShift T j)) = x := by
      ext <;> simp [moveTime]
    rw [e] at h₁
    have hs : rep (frameSections hC hC₀ hL (shiftPair hL (η false) (η true))) x =
        rep (shiftSections (hC' := hL.isSpaced hC) (hL.isShiftCut_splice j) (η j))
            (x + (0, glueShift T j)) +
          rep (shiftSections (hC' := hL.isSpaced hC) (hL.isShiftCut_splice !j) (η !j))
            (x + (0, glueShift T j)) := by
      rw [rep_frameSections]
      cases j
      · rw [shiftPair, map_add]
        rfl
      · rw [shiftPair, map_add]
        exact add_comm _ _
    rw [hs, h₁, h₂]
  · rw [rep_of_notMem _ hq, rep_of_notMem _ hq, zero_add]
    by_cases hs : discMove j T q ∈ puncturedStrip (C !j)
    · refine (hη _ _ ?_).symm
      have hqs : q ∈ strip := ⟨by simpa [discMove] using hs.1.1, mem_univ _⟩
      obtain ⟨c, hc, h0⟩ : ∃ c ∈ C j, cornerSize c (Complex.equivRealProdCLM.symm q) = 0 := by
        by_contra! h
        exact hq ⟨hqs, h⟩
      have h1 := abs_sub_lt_of_cornerSize_lt (h0.trans_lt (by norm_num : (0 : ℝ) < 1 / 4))
      simp [Complex.equivRealProdCLM_symm_apply] at h1
      have h2 := hN c hc
      obtain ⟨h3, h4⟩ := abs_lt.1 h1
      obtain ⟨h5, h6⟩ := abs_le.1 (le_refl |c|)
      cases j
      · refine le_trans ?_ (neg_le_abs _)
        simp [discMove, GLUA.pieceShift]
        linarith
      · refine le_trans ?_ (le_abs_self _)
        simp [discMove, GLUA.pieceShift]
        linarith
    · rw [rep_of_notMem _ hs]

/-- Two late fields moved apart and added are the field glued at the end of the disc. -/
theorem add_discMove_eq_glue (hT : N ≤ T) {f g : ℝ × ℝ → Fin d → ℂ}
    (hf : ∀ q : ℝ × ℝ, N ≤ |q.2| → f q = 0) (hg : ∀ q : ℝ × ℝ, N ≤ |q.2| → g q = 0) :
    (fun q => f q + g (discMove j T q)) = bif j then glueStart T f g else glueEnd T f g := by
  funext q
  obtain ⟨s, t⟩ := q
  cases j
  · simp only [cond_false, glueEnd_apply]
    split_ifs with h
    · rw [hg _ (le_trans ?_ (neg_le_abs _)), add_zero]
      simp [discMove, GLUA.pieceShift]
      linarith
    · rw [hf _ (le_trans ?_ (le_abs_self _)), zero_add]
      · simp [discMove, GLUA.pieceShift]
      · simp only [not_le] at h ⊢
        linarith
  · simp only [cond_true, glueStart, glueEnd_apply, add_shift_cancel]
    split_ifs with h
    · rw [hf _ (le_trans ?_ (neg_le_abs _)), zero_add]
      · simp [discMove, GLUA.pieceShift]
      · simp at h
        simp only
        linarith
    · rw [hg _ (le_trans ?_ (le_abs_self _)), add_zero]
      simp [discMove, GLUA.pieceShift] at h ⊢
      linarith

/-- **A late cut of a decaying section decays.** -/
theorem IsDecayingSection.cutField {h ρ : ℝ} {hh : 1 / 5 ≤ h} {ξ η : RectangleW d hh}
    (hξ : IsDecayingSection hh ρ ξ) {N : ℝ} (hN : h + 1 ≤ N)
    (hη : rep η = cutField N (rep ξ)) : IsDecayingSection hh ρ η := by
  obtain ⟨r, hr, hle⟩ := hξ.norm_le
  obtain ⟨K, κ, hκ, hd⟩ := hξ.decay
  obtain ⟨L, hL⟩ := exists_slope_middleCutoff
  have hC := isSpaced_pair hh
  have hcd : ContDiff ℝ ∞ fun a : ℝ × ℝ => middleCutoff N a.2 :=
    (contDiff_middleCutoff N).comp contDiff_snd
  refine ⟨hη ▸ hcd.contDiffOn.smul hξ.smooth,
    ⟨r, hr, fun a => hη ▸ (norm_cutField_le N _ a).trans (hle a)⟩, (1 + |L|) * |K|, κ, hκ,
    hη ▸ ⟨(hcd.of_le (by simp)).contDiffOn.smul hd.contDiffOn,
      fun a ha he => Submodule.smul_mem _ _ (hd.edge_mem a ha he), fun a ha hfar => ?_,
      fun c hc y hy hexp => ?_⟩⟩
  · obtain ⟨b₀, b₁⟩ := hd.main_le a ha hfar
    have hK : ∀ {v e : ℝ}, 0 ≤ e → v ≤ K * e → v ≤ |K| * e := fun he hv =>
      hv.trans (mul_le_mul_of_nonneg_right (le_abs_self K) he)
    have hcd' : HasFDerivAt (fun a : ℝ × ℝ => middleCutoff N a.2)
        (deriv (middleCutoff N) a.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) a :=
      (((contDiff_middleCutoff N).differentiable (by simp)) a.2).hasDerivAt.comp_hasFDerivAt a
        hasFDerivAt_snd
    obtain ⟨g₀, g₁⟩ := norm_smul_jet_le (a := 1) (b := |L|) ha.1 hcd'.differentiableAt
      (((hd.contDiffOn a ha).differentiableWithinAt one_ne_zero).mono_of_mem_nhdsWithin
        (puncturedStrip_mem_nhdsWithin ha)) ((isCutoff_middleCutoff N).abs_le_one _)
      (by
        rw [hcd'.fderiv, norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _)).trans
          ((hL N a.2).trans (le_abs_self L)))
      (hK (Real.exp_nonneg _) b₀) (hK (Real.exp_nonneg _) b₁)
    rw [mul_assoc]
    exact ⟨g₀, g₁⟩
  · obtain ⟨b₀, b₁⟩ := hd.corner_le c hc y hy hexp
    have hlt : Real.exp (2 * π * y.2) < 1 / 12 := hexp.trans_lt (by norm_num)
    have hz : ∀ w ∈ strip, Real.exp (2 * π * w.2) < 1 / 12 →
        middleCutoff N (holoMap (cornerInv c) w).2 = 1 := fun w hw hd' => by
      have hre : (Complex.equivRealProdCLM.symm w).re ∈ Icc (0 : ℝ) 1 := by
        simpa [Complex.equivRealProdCLM_symm_apply] using hw.1
      have hne : Complex.exp (-(π * Complex.I * Complex.equivRealProdCLM.symm w)) ≠ 1 :=
        fun e => by
        have h' := congrArg norm e
        rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at h'
        simp [Complex.equivRealProdCLM_symm_apply, Real.pi_ne_zero] at h'
        rw [h'] at hd'
        norm_num at hd'
      have hsz := (cornerMap_cornerInv_closed (c := c) hre hne).2
      have him : (Complex.equivRealProdCLM.symm w).im = w.2 := by
        simp [Complex.equivRealProdCLM_symm_apply]
      have h1 : |(holoMap (cornerInv c) w).2 - c| < 1 / 4 := by
        have := abs_sub_lt_of_cornerSize_lt (c := c)
          (z := cornerInv c (Complex.equivRealProdCLM.symm w)) (by rw [hsz, him]; linarith)
        simpa [holoMap, Complex.equivRealProdCLM_apply] using this
      have hc' : c = 0 ∨ c = h := by simpa using hc
      refine middleCutoff_eq_one ?_
      rcases hc' with rfl | rfl
      · simp at h1
        linarith
      · linarith [abs_sub_abs_le_abs_sub (holoMap (cornerInv c) w).2 c,
          abs_of_nonneg (show (0 : ℝ) ≤ c by linarith)]
    have hev : (fun w => middleCutoff N (holoMap (cornerInv c) w).2 •
          rep ξ (holoMap (cornerInv c) w)) =ᶠ[𝓝[strip] y]
        fun w => rep ξ (holoMap (cornerInv c) w) :=
      mem_of_superset (inter_mem_nhdsWithin _ (isOpen_deep.mem_nhds hlt)) fun w hw => by
        simp [hz w hw.1 hw.2]
    have hKle : K * Real.exp (κ * y.2) ≤ (1 + |L|) * |K| * Real.exp (κ * y.2) :=
      mul_le_mul_of_nonneg_right ((le_abs_self K).trans
        (le_mul_of_one_le_left (abs_nonneg K) (by linarith [abs_nonneg L]))) (Real.exp_nonneg _)
    refine ⟨?_, ?_⟩
    · show ‖_ • _‖ ≤ _
      rw [hz y hy hlt, one_smul]
      exact b₀.trans hKle
    · show ‖fderivWithin ℝ (fun w => middleCutoff N (holoMap (cornerInv c) w).2 •
        rep ξ (holoMap (cornerInv c) w)) strip y‖ ≤ _
      rw [hev.fderivWithin_eq_of_mem hy]
      exact b₁.trans hKle

/-- **A decaying section of the rectangle and one of the disc, both late, glue to a decaying
section.** -/
theorem isDecayingSection_add_discMove {h ρ : ℝ} {hh : 1 / 5 ≤ h} {ξ ζ : RectangleW d hh}
    (hξ : IsDecayingSection hh ρ ξ) {f : ℝ × ℝ → Fin d → ℂ}
    (hf : Continuation.IsDecayingSection ρ f) (hf0 : ∀ q, q ∉ strip → f q = 0) (hρ : 0 < ρ)
    (hN : h + 1 ≤ N) (hT : N < T) (h₁ : ∀ q : ℝ × ℝ, N ≤ |q.2| → rep ξ q = 0)
    (h₂ : ∀ q : ℝ × ℝ, N ≤ |q.2| → f q = 0)
    (hζ : rep ζ = fun q => rep ξ q + f (discMove j T q)) : IsDecayingSection hh ρ ζ := by
  obtain ⟨r₁, hr₁, hle₁⟩ := hξ.norm_le
  obtain ⟨r₂, hr₂, hle₂⟩ := hf.small
  obtain ⟨K, κ, hκ, hd⟩ := hξ.decay
  have hC := isSpaced_pair hh
  have hfar : ∀ q : ℝ × ℝ, |q.2| < N → f (discMove j T q) = 0 := fun q hq => h₂ _ (by
    obtain ⟨ha, hb⟩ := abs_lt.1 hq
    cases j
    · refine le_trans ?_ (neg_le_abs _)
      simp [discMove, GLUA.pieceShift]
      linarith
    · refine le_trans ?_ (le_abs_self _)
      simp [discMove, GLUA.pieceShift]
      linarith)
  have hsm : ContDiffOn ℝ ∞ (rep ζ) (rectangleStrip h) := hζ ▸ hξ.smooth.add
    (hf.contDiffOn.comp (contDiff_id.add contDiff_const).contDiffOn
      fun q hq => discMove_mem_strip hq.1)
  have hshift : |2 * GLUA.pieceShift T j| = 2 * T := by
    cases j <;> simp [GLUA.pieceShift, abs_of_pos, show (0 : ℝ) < T by linarith]
  set R₀ := 2 * T + N + 1 with hR₀
  have hvan : ∀ q : ℝ × ℝ, R₀ - 1 / 2 ≤ |q.2| → rep ζ q = 0 := fun q hq => by
    have e : (discMove j T q).2 = q.2 + -(2 * GLUA.pieceShift T j) := by simp [discMove]
    simp only [hζ]
    rw [h₁ q (by linarith), h₂ _ ?_, zero_add]
    rw [e]
    linarith [abs_sub_abs_le_abs_sub q.2 (2 * GLUA.pieceShift T j),
      show |q.2 + -(2 * GLUA.pieceShift T j)| = |q.2 - 2 * GLUA.pieceShift T j| by
        rw [sub_eq_add_neg]]
  refine ⟨hsm, ⟨max (max r₁ r₂) 0, max_lt (max_lt hr₁ hr₂) hρ, fun q => ?_⟩, ?_⟩
  · simp only [hζ]
    rcases lt_or_ge |q.2| N with hq | hq
    · rw [hfar q hq, add_zero]
      exact (hle₁ q).trans ((le_max_left _ _).trans (le_max_left _ _))
    · rw [h₁ q hq, zero_add]
      by_cases hs : discMove j T q ∈ strip
      · exact (hle₂ _ hs).trans ((le_max_right _ _).trans (le_max_left _ _))
      · rw [hf0 _ hs, norm_zero]
        exact le_max_right _ _
  refine (exists_hasPuncturedDecay_of_ends hC
    ((hsm.of_le (by simp)).mono fun q hq => (rectangleStrip_eq h).symm ▸ hq)
    (fun q _ he => rep_mem_edge ζ he) (δ := κ) (R₀ := R₀) (K₀ := |K|) hκ ?_ ?_).elim
      fun K' hK' => ⟨K', κ, hκ, hK'.2⟩
  · intro q hq hR
    have hev : rep ζ =ᶠ[𝓝[strip] q] fun _ => (0 : Fin d → ℂ) := by
      filter_upwards [nhdsWithin_le_nhds ((continuous_snd.abs).continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (show R₀ - 1 / 2 < |q.2| by linarith)))] with a ha
      exact hvan a (le_of_lt ha)
    rw [hev.fderivWithin_eq (hvan q (by linarith)), hvan q (by linarith)]
    constructor <;> simp <;> positivity
  · intro c hc y hy hR
    have hnear : ∀ w : ℝ × ℝ, w.2 ≤ -1 → |(holoMap (cornerInv c) w).2| < N := fun w hw => by
      have h1 := abs_cornerInv_sub_lt (c := c) hw
      have hc' : c = 0 ∨ c = h := by simpa using hc
      rcases hc' with rfl | rfl
      · simp at h1
        linarith
      · linarith [abs_sub_abs_le_abs_sub (holoMap (cornerInv c) w).2 c,
          abs_of_nonneg (show (0 : ℝ) ≤ c by linarith)]
    have hN0 : 0 ≤ N := by linarith
    have hexp : Real.exp (2 * π * y.2) ≤ 1 / 16 := by
      have h16 : (16 : ℝ) ≤ Real.exp (-(2 * π * y.2)) := by
        refine le_trans ?_ (Real.add_one_le_exp _)
        nlinarith [Real.pi_gt_three]
      rw [show Real.exp (2 * π * y.2) = (Real.exp (-(2 * π * y.2)))⁻¹ by
        rw [← Real.exp_neg, neg_neg], one_div]
      exact inv_anti₀ (by norm_num) h16
    obtain ⟨b₀, b₁⟩ := hd.corner_le c hc y hy hexp
    have hev : (fun a => rep ζ (holoMap (cornerInv c) a)) =ᶠ[𝓝[strip] y]
        fun a => rep ξ (holoMap (cornerInv c) a) := by
      filter_upwards [nhdsWithin_le_nhds (continuous_snd.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (show y.2 < -1 by linarith)))] with a ha
      simp [hζ, hfar _ (hnear a (le_of_lt ha))]
    have hK' : K * Real.exp (κ * y.2) ≤ |K| * Real.exp (κ * y.2) :=
      mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_nonneg _)
    rw [hev.fderivWithin_eq_of_mem hy]
    exact ⟨(congrArg norm (hev.self_of_nhdsWithin hy)).trans_le (b₀.trans hK'), b₁.trans hK'⟩

section Vertex

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X} {x y z v w : X}
  {h ρ R : ℝ} {Φ : Bool → (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : Bool → (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Bool → Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Bool → Set ((ℝ × ℝ) × X)}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The glued family at the last end.** -/
theorem isGluedChart_last
    (H : IsJoinedRectangleVertex false Ta Tb Tc Td h x y z v w Φ Ψ V W ρ R) (T : ℝ) :
    IsGluedChart T R (glueVertex false T Φ) (Φ false) (Φ true) (V false) (V true) := by
  refine ⟨H.rectangle.isOpen_source, H.disc.isOpen_source, H.rectangle.contMDiffOn,
    H.disc.contMDiffOn, fun q hq ht => glueVertex_rectangle H.agree ?_ hq,
    fun q ht hq => ?_⟩
  · simpa [IsRectangleSide] using ht
  · have e : discMove false T q.1 = q.1 + (0, -(2 * T)) := by simp [discMove, GLUA.pieceShift]
    rw [glueVertex_disc H.agree (by simpa [IsDiscSide] using ht) (by rw [e]; exact hq), e]
    rfl

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The glued family at the first end**, moved on. -/
theorem isGluedChart_first
    (H : IsJoinedRectangleVertex true Ta Tb Tc Td h x y z v w Φ Ψ V W ρ R) (T : ℝ) :
    IsGluedChart T R (fun q => glueVertex true T Φ (q.1 + (0, -(2 * T)), q.2)) (Φ false) (Φ true)
      (V false) (V true) := by
  refine ⟨H.disc.isOpen_source, H.rectangle.isOpen_source, H.disc.contMDiffOn,
    H.rectangle.contMDiffOn, fun q hq ht => ?_, fun q ht hq => ?_⟩
  · have e : discMove true T (q.1 + (0, -(2 * T))) = q.1 := by
      simp [discMove, GLUA.pieceShift, add_assoc]
    rw [glueVertex_disc H.agree (by simp [IsDiscSide]; linarith) (by rw [e]; exact hq), e]
    rfl
  · exact glueVertex_rectangle H.agree (by simp [IsRectangleSide]; linarith) hq

end Vertex

variable {h ρ : ℝ} {m : Bool → ℕ}
  (P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) 4 (Fin (m k) → ℝ))

/-- **The cuts of the pieces and the glued section.**  Where the solution of the rectangle and
that of the disc decay, their late cuts are as near them as wished and decay, and for long necks
the glued cuts are a decaying section as near the spliced one as wished. -/
theorem exists_cut_vertex (hh : 1 / 5 ≤ h) (hCj : C j = {0, h}) (hC₀ : C (!j) = ∅)
    {ξ₁ : RectangleW d hh} (hξ₁ : rep ξ₁ = rep (P j).sol) (hdec₁ : IsDecayingSection hh ρ ξ₁)
    (hdec₂ : Continuation.IsDecayingSection ρ (rep (P !j).sol)) (hρ : 0 < ρ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ N₀ : ℝ, ∀ N ≥ N₀, h + 1 ≤ N ∧
      (∀ k, ∃ η : PuncturedSections d (hC k) 4,
        rep η = cutField N (rep (P k).sol) ∧ ‖η - (P k).sol‖ ≤ δ) ∧
      (∃ η₁ : RectangleW d hh, rep η₁ = cutField N (rep (P j).sol) ∧
        IsDecayingSection hh ρ η₁) ∧
      Continuation.IsDecayingSection ρ (cutField N (rep (P !j).sol)) ∧
      ∀ᶠ T in atTop, ∀ hL : IsLongNeck C T, ∃ (ξ : PuncturedSections d (hC j) 4)
        (ξ' : RectangleW d hh), rep ξ' = rep ξ ∧
        rep ξ = (bif j then glueStart T (cutField N (rep (P j).sol)) (cutField N (rep (P !j).sol))
          else glueEnd T (cutField N (rep (P j).sol)) (cutField N (rep (P !j).sol))) ∧
        ‖ξ - frameSections hC hC₀ hL (gluedSection P hL)‖ ≤ δ ∧
        IsDecayingSection hh ρ ξ' := by
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨Kf, hKf, hfr⟩ := exists_norm_frameSections_le (d := d) (p := 4) (hC := hC) hC₀
  obtain ⟨A, hA, hpair⟩ := exists_norm_shiftPair_sub_le P
  set a := (Kf + 1) * A with ha
  have ha0 : 0 < a := mul_pos (by linarith) (by linarith)
  obtain ⟨ε, hε, hεδ, hεa⟩ : ∃ ε > 0, ε ≤ δ ∧ a * (ε + ε) ≤ δ :=
    ⟨min δ (δ / (2 * a)), lt_min hδ (by positivity), min_le_left _ _, by
      calc a * (min δ (δ / (2 * a)) + min δ (δ / (2 * a))) ≤ a * (δ / (2 * a) + δ / (2 * a)) :=
            mul_le_mul_of_nonneg_left (add_le_add (min_le_right _ _) (min_le_right _ _)) ha0.le
        _ = δ := by field_simp; ring⟩
  obtain ⟨Na, hNa⟩ := exists_cut_sections hp' (P false).sol hε
  obtain ⟨Nb, hNb⟩ := exists_cut_sections hp' (P true).sol hε
  refine ⟨max (max Na Nb) (h + 1), fun N hN => ?_⟩
  have hN' : h + 1 ≤ N := (le_max_right _ _).trans hN
  choose η hη hηd using fun k : Bool => (show ∃ η : PuncturedSections d (hC k) 4,
      rep η = cutField N (rep (P k).sol) ∧ ‖η - (P k).sol‖ ≤ ε by
    cases k
    exacts [hNa N (((le_max_left _ _).trans (le_max_left _ _)).trans hN),
      hNb N (((le_max_right _ _).trans (le_max_left _ _)).trans hN)])
  obtain ⟨η₁, hη₁⟩ := exists_rep_eq_of_punctures (hC' := isSpaced_pair hh) hCj (η j)
  rw [hη] at hη₁
  have hd₁ : IsDecayingSection hh ρ η₁ := hdec₁.cutField hN' (by rw [hη₁, hξ₁])
  have hd₂ : Continuation.IsDecayingSection ρ (cutField N (rep (P !j).sol)) :=
    hdec₂.smul (contDiff_middleCutoff N) (isCutoff_middleCutoff N).abs_le_one
      (exists_bound_middleCutoff N)
  refine ⟨hN', fun k => ⟨η k, hη k, (hηd k).trans hεδ⟩, ⟨η₁, hη₁, hd₁⟩, hd₂, ?_⟩
  filter_upwards [eventually_ge_atTop (N + 3)] with T hT hL
  set ξ := frameSections hC hC₀ hL (shiftPair hL (η false) (η true)) with hξ
  have hzero : ∀ k, ∀ q : ℝ × ℝ, N + 1 ≤ |q.2| → rep (η k) q = 0 := fun k q hq => by
    rw [hη]
    exact cutField_eq_zero _ hq
  have hrep : rep ξ = fun q => cutField N (rep (P j).sol) q +
      cutField N (rep (P !j).sol) (discMove j T q) := by
    rw [hξ, rep_frameSections_shiftPair hC₀ hL (N := N + 1) (by linarith) (fun c hc => ?_) η hzero,
      hη, hη]
    have hc' : c = 0 ∨ c = h := by simpa [hCj] using hc
    rcases hc' with rfl | rfl
    · simp
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith
  obtain ⟨ξ', hξ'⟩ := exists_rep_eq_of_punctures (hC' := isSpaced_pair hh) hCj ξ
  refine ⟨ξ, ξ', hξ', hrep.trans (add_discMove_eq_glue (N := N + 1) (by linarith)
    (fun q hq => cutField_eq_zero _ hq) fun q hq => cutField_eq_zero _ hq), ?_, ?_⟩
  · rw [hξ, ← map_sub]
    refine ((hfr T hL _).1.trans (mul_le_mul_of_nonneg_left
      (hpair T (by linarith [hL.four_le]) hL _ _) hKf)).trans (le_trans ?_ hεa)
    rw [ha, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      (add_le_add (hηd false) (hηd true)) (by positivity) (by positivity)
  · refine isDecayingSection_add_discMove (j := j) hd₁ hd₂ (fun q hq => ?_) hρ
      (N := N + 1) (by linarith) (T := T) (by linarith) (fun q hq => ?_)
      (fun q hq => cutField_eq_zero _ hq) (by rw [hξ', hrep, hη₁])
    · rw [cutField, rep_of_notMem _ (fun hm => hq hm.1), smul_zero]
    · rw [hη₁]
      exact cutField_eq_zero _ hq

end FloerTheory.RectangleSigns

end
