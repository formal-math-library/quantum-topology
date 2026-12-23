/-
Values of sections of a long rectangle under the double turn.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.Coordinates
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.NormalSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleNear
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleSections
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Ends
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TestBorders

/-!
# The values of doubly turned sections at a long neck

As the height `H = 2 T` grows the doubly turned point of a point of the lower triangle tends, moved
down by `H`, to the image under the automorphism applied twice, and that of a point of the upper
triangle to the image under the automorphism.  So a value of a section turned twice, read on one
piece, tends to a value of the section read on the other piece.

## Main results

* `FloerTheory.RectangleSigns.norm_doubleTurn_lower_le`,
  `FloerTheory.RectangleSigns.norm_doubleTurn_upper_le`: the points.
* `FloerTheory.RectangleSigns.continuousOn_triangleEval_triangleStrip`: the values are norm continuous.
* `FloerTheory.RectangleSigns.tendsto_norm_eval_double_lower`,
  `FloerTheory.RectangleSigns.tendsto_norm_eval_double_upper`: **the values turned twice**.
-/

open MeasureTheory Set Filter Topology Complex
open HeegaardFloer (strip)
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured
open FloerAnalysis.Orientation (two_lt_four four_ne_top)
open FarFloer.Signs (TriangleW triangleEval triangleEval_apply rep_shiftSections mapsTo_cornerCoord
  mem_puncturedStrip_iff)
open FarFloer.ContactIndependence (triangleStrip)
open scoped Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- A point at the height zero and one at a height are the only punctures. -/
theorem mem_puncturedStrip_pair {H : ℝ} {x : ℝ × ℝ} :
    x ∈ puncturedStrip ({0, H} : Finset ℝ) ↔ x ∈ strip ∧ x ≠ (0, 0) ∧ x ≠ (0, H) := by
  rw [mem_puncturedStrip_iff]
  simp

/-- Points of the triangle late below a height lie off the two punctures. -/
theorem mem_puncturedStrip_of_abs_lt {H : ℝ} {x : ℝ × ℝ} (hx : x ∈ triangleStrip)
    (h : |x.2| < H) :
    x ∈ puncturedStrip ({0, H} : Finset ℝ) ∧
      moveTime (-H) x ∈ puncturedStrip ({0, H} : Finset ℝ) := by
  have hne : x ≠ (0, 0) := fun e => hx.2 (by rw [e]; rfl)
  refine ⟨mem_puncturedStrip_pair.2 ⟨hx.1, hne, fun e => ?_⟩,
    mem_puncturedStrip_pair.2 ⟨⟨hx.1.1, trivial⟩, fun e => ?_, fun e => ?_⟩⟩
  · rw [e] at h
    exact (le_abs_self H).not_gt h
  all_goals obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  all_goals simp only [moveTime] at e₁ e₂
  · rw [show x.2 = -H by linarith, abs_neg] at h
    exact (le_abs_self H).not_gt h
  · exact hne (Prod.ext e₁ (by simpa using e₂))

/-- The triangle is the strip without the puncture zero. -/
theorem mem_puncturedStrip_zero {x : ℝ × ℝ} :
    x ∈ puncturedStrip ({0} : Finset ℝ) ↔ x ∈ triangleStrip := by
  rw [puncturedStrip_zero]
  rfl

/-- The norm in the coordinates of the strip is at most the modulus. -/
theorem norm_equivRealProdCLM_le (z : ℂ) : ‖equivRealProdCLM z‖ ≤ ‖z‖ := by
  rw [equivRealProdCLM_apply, Prod.norm_def]
  exact max_le (abs_re_le_norm z) (abs_im_le_norm z)

variable {H : ℝ}

/-- **The doubly turned point below the middle**, in the open strip. -/
theorem norm_doubleTurn_lower_le (hH : 0 < H) {y : ℝ × ℝ} (hy : y ∈ interior strip)
    (hq : Real.exp (-(π * (H - y.2))) ≤ 1 / 2) :
    ‖moveTime H (holoMap (doubleTurn H) y) - cornerCoord (cornerCoord y)‖ ≤
      2 * Real.exp (-(π * (H - y.2))) := by
  have hn : ‖(Real.exp (-(π * H)) : ℂ) / cornerExp 0 (equivRealProdCLM.symm y)‖ =
      Real.exp (-(π * (H - y.2))) := by
    rw [norm_div, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_cornerExp_prod,
      ← Real.exp_sub]
    congr 1
    ring
  have h := (doubleTurn_near_lower hH (mem_interior_strip_iff.1 hy) (hn.trans_le hq)).1
  rw [hn] at h
  refine le_trans ?_ h
  refine le_of_eq_of_le (congrArg _ ?_) (norm_equivRealProdCLM_le _)
  rw [cornerCoord, cornerCoord, ← holoMap_sub_eq]
  simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply, map_sub]

/-- **The doubly turned point above the middle**, in the open strip, and its derivative. -/
theorem norm_doubleTurn_upper_le (hH : 0 < H) {u : ℝ × ℝ} (hu : u ∈ interior strip)
    (hq : Real.exp (-(π * (H + u.2))) ≤ 1 / 2) :
    ‖holoMap (doubleTurn H) (moveTime (-H) u) - cornerCoord u‖ ≤
        2 * Real.exp (-(π * (H + u.2))) ∧
      ‖doubleDeriv H (equivRealProdCLM.symm (moveTime (-H) u)) -
          cornerDeriv 0 (equivRealProdCLM.symm u)‖ ≤ 2 * Real.exp (-(π * (H + u.2))) := by
  set z := equivRealProdCLM.symm (moveTime (-H) u) with hzdef
  have hz : z ∈ complexStrip := by
    rw [hzdef, ← mem_interior_strip_iff, mem_interior_strip_iff]
    have := mem_interior_strip_iff.1 hu
    simpa [complexStrip, moveTime, equivRealProdCLM_symm_apply] using this
  have hn : ‖cornerExp 0 z‖ = Real.exp (-(π * (H + u.2))) := by
    rw [hzdef, norm_cornerExp_prod]
    simp [moveTime, add_comm]
  have hzu : z - H * I = equivRealProdCLM.symm u := by
    rw [hzdef, symm_moveTime]
    push_cast
    ring
  obtain ⟨h₁, h₂, -, -⟩ := doubleTurn_near_upper hH hz (hn.trans_le hq)
  rw [hn] at h₁ h₂
  refine ⟨le_trans ?_ h₁, ?_⟩
  · refine le_of_eq_of_le (congrArg _ ?_) (norm_equivRealProdCLM_le _)
    simp only [cornerCoord, holoMap, map_sub]
    rw [← hzu]
  · rwa [show cornerDeriv H z = cornerDeriv 0 (equivRealProdCLM.symm u) by
      rw [cornerDeriv, cornerDeriv, ← cornerExp_zero_sub_mul_I, hzu]] at h₂

/-- A bound on the open strip holds at the points of a set that continues it. -/
theorem norm_sub_le_of_near_interior {f g : ℝ × ℝ → ℝ × ℝ} {b : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hx : x ∈ strip) (hf : ContinuousWithinAt f (interior strip) x)
    (hg : ContinuousWithinAt g (interior strip) x) (hb : Continuous b)
    (h : ∀ᶠ y in 𝓝[interior strip] x, ‖f y - g y‖ ≤ b y) : ‖f x - g x‖ ≤ b x := by
  have hcl : x ∈ closure (interior (strip : Set (ℝ × ℝ))) := by
    rw [strip, interior_prod_eq, interior_Icc, interior_univ, closure_prod_eq,
      closure_Ioo zero_ne_one, closure_univ]
    exact ⟨hx.1, trivial⟩
  have : (𝓝[interior strip] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  exact le_of_tendsto_of_tendsto (hf.sub hg).norm hb.continuousWithinAt h

/-- **The doubly turned point of a point of the lower triangle.** -/
theorem tendsto_doubleTurn_lower {x : ℝ × ℝ} (hx : x ∈ triangleStrip) :
    Tendsto (fun T : NeckLength =>
      moveTime (2 * (T : ℝ)) (holoMap (doubleTurn (2 * (T : ℝ))) x)) atTop
      (𝓝[strip] cornerCoord (cornerCoord x)) := by
  have hlim : Tendsto (fun T : NeckLength => 2 * Real.exp (-(π * (2 * (T : ℝ) - x.2)))) atTop
      (𝓝 0) := by
    simpa [sub_eq_add_neg] using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_atTop_add_const_right atTop (-x.2)
        (tendsto_neckLength.const_mul_atTop two_pos)).const_mul_atTop Real.pi_pos)).const_mul 2)
  have hev : ∀ᶠ T : NeckLength in atTop, |x.2| < 2 * (T : ℝ) ∧
      2 * Real.exp (-(π * (2 * (T : ℝ) - x.2))) < 1 :=
    ((tendsto_neckLength.const_mul_atTop two_pos).eventually (eventually_gt_atTop |x.2|)).and
      (hlim.eventually (eventually_lt_nhds one_pos))
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim), ?_⟩
  · filter_upwards [hev] with T ⟨hT, hq⟩
    have hH : (0 : ℝ) < 2 * T := (abs_nonneg _).trans_lt hT
    refine norm_sub_le_of_near_interior (g := fun y => cornerCoord (cornerCoord y))
      (f := fun y => moveTime (2 * (T : ℝ)) (holoMap (doubleTurn (2 * (T : ℝ))) y))
      (b := fun y => 2 * Real.exp (-(π * (2 * (T : ℝ) - y.2)))) hx.1 ?_ ?_ (by fun_prop) ?_
    · exact ((show Continuous (moveTime (2 * (T : ℝ))) by unfold moveTime; fun_prop).continuousAt
        ).comp_continuousWithinAt (((continuousOn_holoMap_doubleTurn hH) x
          (mem_puncturedStrip_of_abs_lt hx hT).1).mono interior_strip_subset)
    · exact ((contDiffOn_cornerCoord.continuousOn.comp contDiffOn_cornerCoord.continuousOn
        mapsTo_cornerCoord) x hx).mono
        fun y hy => mem_puncturedStrip_zero.1 (interior_strip_subset hy)
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((show Continuous fun y : ℝ × ℝ => 2 * Real.exp (-(π * (2 * (T : ℝ) - y.2))) by
          fun_prop).continuousAt.eventually (eventually_lt_nhds hq))] with y hy hyq
      exact norm_doubleTurn_lower_le hH hy (by linarith)
  · filter_upwards [hev] with T ⟨hT, _⟩
    have hH : (0 : ℝ) < 2 * T := (abs_nonneg _).trans_lt hT
    exact ⟨(mapsTo_doubleTurn_puncturedStrip hH (mem_puncturedStrip_of_abs_lt hx hT).1).1.1,
      trivial⟩

/-- **The doubly turned point of a point of the upper triangle.** -/
theorem tendsto_doubleTurn_upper {x : ℝ × ℝ} (hx : x ∈ triangleStrip) :
    Tendsto (fun T : NeckLength =>
      holoMap (doubleTurn (2 * (T : ℝ))) (moveTime (-(2 * (T : ℝ))) x)) atTop
      (𝓝[strip] cornerCoord x) := by
  have hlim : Tendsto (fun T : NeckLength => 2 * Real.exp (-(π * (2 * (T : ℝ) + x.2)))) atTop
      (𝓝 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_atTop_add_const_right atTop x.2
        (tendsto_neckLength.const_mul_atTop two_pos)).const_mul_atTop Real.pi_pos)).const_mul 2)
  have hev : ∀ᶠ T : NeckLength in atTop, |x.2| < 2 * (T : ℝ) ∧
      2 * Real.exp (-(π * (2 * (T : ℝ) + x.2))) < 1 :=
    ((tendsto_neckLength.const_mul_atTop two_pos).eventually (eventually_gt_atTop |x.2|)).and
      (hlim.eventually (eventually_lt_nhds one_pos))
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim), ?_⟩
  · filter_upwards [hev] with T ⟨hT, hq⟩
    have hH : (0 : ℝ) < 2 * T := (abs_nonneg _).trans_lt hT
    have hm : Continuous (moveTime (-(2 * (T : ℝ)))) := by unfold moveTime; fun_prop
    refine norm_sub_le_of_near_interior (g := cornerCoord)
      (f := fun y => holoMap (doubleTurn (2 * (T : ℝ))) (moveTime (-(2 * (T : ℝ))) y))
      (b := fun y => 2 * Real.exp (-(π * (2 * (T : ℝ) + y.2)))) hx.1 ?_ ?_ (by fun_prop) ?_
    · refine ((continuousOn_holoMap_doubleTurn hH) _
        (mem_puncturedStrip_of_abs_lt hx hT).2).comp hm.continuousWithinAt fun y hy =>
          interior_strip_subset ?_
      rw [mem_interior_strip_iff, symm_moveTime]
      exact sub_mul_I_mem (mem_interior_strip_iff.1 hy) _
    · exact (contDiffOn_cornerCoord.continuousOn x hx).mono
        fun y hy => mem_puncturedStrip_zero.1 (interior_strip_subset hy)
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((show Continuous fun y : ℝ × ℝ => 2 * Real.exp (-(π * (2 * (T : ℝ) + y.2))) by
          fun_prop).continuousAt.eventually (eventually_lt_nhds hq))] with y hy hyq
      exact (norm_doubleTurn_upper_le hH hy (by linarith)).1
  · filter_upwards [hev] with T ⟨hT, _⟩
    have hH : (0 : ℝ) < 2 * T := (abs_nonneg _).trans_lt hT
    exact ⟨(mapsTo_doubleTurn_puncturedStrip hH (mem_puncturedStrip_of_abs_lt hx hT).2).1.1,
      trivial⟩

/-- Far below the middle of a neck a piece is seen alone. -/
theorem neckCuts_eq (T : NeckLength) {w t : ℝ} {j : Bool} (hw : 4 * w ≤ (T : ℝ))
    (ht : |t - glueShift (T : ℝ) j| ≤ w) :
    insCut (T : ℝ) j t = 1 ∧ partCut (T : ℝ) j t = 1 := by
  obtain ⟨h₁, -, h₂, -, -⟩ := cuts_eq_of_abs_le (show (4 : ℝ) < T from T.2).le hw ht j
  exact ⟨h₁.trans (if_pos rfl), h₂.trans (if_pos rfl)⟩

/-- **The values are norm continuous** on the triangle. -/
theorem continuousOn_triangleEval_triangleStrip :
    ContinuousOn (fun y => triangleEval two_lt_four four_ne_top y :
      ℝ × ℝ → TriangleW d →L[ℝ] (Fin d → ℂ)) triangleStrip := by
  intro y hy
  set T : NeckLength := ⟨4 * |y.2| + 9, show (4 : ℝ) < 4 * |y.2| + 9 by
    linarith [abs_nonneg y.2]⟩
  have hTv : (T : ℝ) = 4 * |y.2| + 9 := rfl
  have hnear : ∀ z ∈ triangleStrip, |z.2| < |y.2| + 1 →
      z ∈ puncturedStrip ({0, 2 * (T : ℝ)} : Finset ℝ) ∧
      triangleEval two_lt_four four_ne_top z = (sectionValue (neckHeight_le T) z).comp
        ((trianglePatching d T).cutW) := fun z hz hzy => by
    have hz' := (mem_puncturedStrip_of_abs_lt hz
      (show |z.2| < 2 * (T : ℝ) by linarith [abs_nonneg y.2])).1
    refine ⟨hz', ContinuousLinearMap.ext fun ξ => ?_⟩
    rw [ContinuousLinearMap.comp_apply, sectionValue_apply, triangleEval_apply]
    refine Eq.symm ((rep_shiftSections (isShiftCut_neckIns (isLongNeck_neckLength T)
      (gluePunctures_triangles (T : ℝ)) false) ξ hz').trans ?_)
    rw [(neckCuts_eq T (w := |y.2| + 1) (by linarith)
      (by simpa [glueShift] using hzy.le)).1, one_smul]
    simp [moveTime, glueShift]
  refine (((continuousOn_sectionValue _ (hnear y hy (lt_add_one _)).1).mono_of_mem_nhdsWithin
    ?_).clm_comp continuousWithinAt_const).congr_of_eventuallyEq ?_ (hnear y hy (lt_add_one _)).2
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((continuous_abs.comp continuous_snd).continuousAt.eventually
        (eventually_lt_nhds (lt_add_one |y.2|)))] with z hz hzy
    exact (hnear z hz hzy).1
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((continuous_abs.comp continuous_snd).continuousAt.eventually
        (eventually_lt_nhds (lt_add_one |y.2|)))] with z hz hzy
    exact (hnear z hz hzy).2

/-- Values at points that tend to a point, after maps with one bound, tend to the value there. -/
theorem tendsto_norm_eval_comp_sub {y₀ : ℝ × ℝ} (hy₀ : y₀ ∈ triangleStrip)
    {y : NeckLength → ℝ × ℝ} (hy : Tendsto y atTop (𝓝[strip] y₀))
    {R : ∀ T : NeckLength, RectangleW d (neckHeight_le T) →L[ℝ] TriangleW d} {c : ℝ}
    (hR : ∀ T, ‖R T‖ ≤ c) :
    Tendsto (fun T => ‖(triangleEval two_lt_four four_ne_top (y T)).comp (R T) -
      (triangleEval two_lt_four four_ne_top y₀).comp (R T)‖) atTop (𝓝 0) := by
  have hy' : Tendsto y atTop (𝓝[triangleStrip] y₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhds_of_tendsto_nhdsWithin hy, ?_⟩
    filter_upwards [(tendsto_nhdsWithin_iff.1 hy).2, (tendsto_nhds_of_tendsto_nhdsWithin hy
      ).eventually (isOpen_compl_singleton.mem_nhds hy₀.2)] with T h₁ h₂
    exact ⟨h₁, h₂⟩
  have h := (tendsto_iff_norm_sub_tendsto_zero (E := TriangleW d →L[ℝ] (Fin d → ℂ))).1
    (((continuousOn_triangleEval_triangleStrip (d := d)) y₀ hy₀).tendsto.comp hy')
  refine squeeze_zero (fun _ => ContinuousLinearMap.opNorm_nonneg _) (fun T => ?_)
    (by simpa using h.mul_const c)
  rw [← ContinuousLinearMap.sub_comp]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (hR T) (ContinuousLinearMap.opNorm_nonneg _))

/-- **A value on the lower piece of a section turned twice.** -/
theorem tendsto_norm_eval_double_lower {x : ℝ × ℝ} (hx : x ∈ triangleStrip) :
    Tendsto (fun T : NeckLength =>
      ‖(triangleEval two_lt_four four_ne_top x).comp ((trianglePatching d T).resW.comp
          (doubleSections (d := d) (neckHeight_le T)).toContinuousLinearMap) -
        (triangleEval two_lt_four four_ne_top (cornerCoord (cornerCoord x))).comp
          (trianglePatching d T).resW'‖) atTop (𝓝 0) := by
  set y₀ := cornerCoord (cornerCoord x)
  have hy₀ : y₀ ∈ triangleStrip := mapsTo_cornerCoord (mapsTo_cornerCoord hx)
  have hy := tendsto_doubleTurn_lower hx
  obtain ⟨c, -, hc⟩ := exists_norm_neck_le d 4 (C := fun _ => ({0} : Finset ℝ))
    fun _ => isSpaced_zero
  refine (tendsto_norm_eval_comp_sub (d := d) hy₀ hy (fun T => (hc T (isLongNeck_neckLength T)
    (isSpaced_pair (neckHeight_le T)) (gluePunctures_triangles (T : ℝ)) true).2.1)).congr' ?_
  have hy1 := (tendsto_nhds_of_tendsto_nhdsWithin hy).eventually
    ((continuous_abs.comp continuous_snd).continuousAt.eventually
      (eventually_lt_nhds (lt_add_one |y₀.2|)))
  have hy2 := (tendsto_nhds_of_tendsto_nhdsWithin hy).eventually
    (isOpen_compl_singleton.mem_nhds hy₀.2)
  filter_upwards [hy1, hy2, (tendsto_nhdsWithin_iff.1 hy).2,
    tendsto_neckLength.eventually_ge_atTop (4 * (|x.2| + |y₀.2| + 1))] with T h₁ h₂ h₃ hT
  have h₁' : |(moveTime (2 * (T : ℝ)) (holoMap (doubleTurn (2 * (T : ℝ))) x)).2| <
      |y₀.2| + 1 := h₁
  have hT' : |x.2| < 2 * (T : ℝ) := by linarith [abs_nonneg y₀.2, abs_nonneg x.2]
  have hx' := mem_puncturedStrip_of_abs_lt hx hT'
  congr 2
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, triangleEval_apply]
  refine ((rep_shiftSections (isShiftCut_neckRes (isLongNeck_neckLength T)
    (gluePunctures_triangles (T : ℝ)) true) w
      (mem_puncturedStrip_zero.2 ⟨h₃, h₂⟩)).trans ?_).trans
    (rep_shiftSections (isShiftCut_neckRes (isLongNeck_neckLength T)
      (gluePunctures_triangles (T : ℝ)) false) (doubleSections (neckHeight_le T) w)
        (mem_puncturedStrip_zero.2 hx)).symm
  rw [(neckCuts_eq T (w := |y₀.2| + 1) (by linarith [abs_nonneg x.2])
      (by simpa [glueShift, moveTime] using h₁'.le)).2,
    (neckCuts_eq T (w := |x.2|) (by linarith [abs_nonneg y₀.2]) (by simp [glueShift])).2,
    one_smul, one_smul,
    show moveTime (-glueShift (T : ℝ) false) x = x by simp [glueShift, moveTime],
    rep_doubleSections _ hx'.1]
  simp [glueShift, moveTime]

/-- **A value on the upper piece of a section turned twice.** -/
theorem tendsto_norm_eval_double_upper {x : ℝ × ℝ} (hx : x ∈ triangleStrip) :
    Tendsto (fun T : NeckLength =>
      ‖(triangleEval two_lt_four four_ne_top x).comp ((trianglePatching d T).resW'.comp
          (doubleSections (d := d) (neckHeight_le T)).toContinuousLinearMap) -
        (triangleEval two_lt_four four_ne_top (cornerCoord x)).comp
          (trianglePatching d T).resW‖) atTop (𝓝 0) := by
  set y₀ := cornerCoord x
  have hy₀ : y₀ ∈ triangleStrip := mapsTo_cornerCoord hx
  have hy := tendsto_doubleTurn_upper hx
  obtain ⟨c, -, hc⟩ := exists_norm_neck_le d 4 (C := fun _ => ({0} : Finset ℝ))
    fun _ => isSpaced_zero
  refine (tendsto_norm_eval_comp_sub (d := d) hy₀ hy (fun T => (hc T (isLongNeck_neckLength T)
    (isSpaced_pair (neckHeight_le T)) (gluePunctures_triangles (T : ℝ)) false).2.1)).congr' ?_
  have hy1 := (tendsto_nhds_of_tendsto_nhdsWithin hy).eventually
    ((continuous_abs.comp continuous_snd).continuousAt.eventually
      (eventually_lt_nhds (lt_add_one |y₀.2|)))
  have hy2 := (tendsto_nhds_of_tendsto_nhdsWithin hy).eventually
    (isOpen_compl_singleton.mem_nhds hy₀.2)
  filter_upwards [hy1, hy2, (tendsto_nhdsWithin_iff.1 hy).2,
    tendsto_neckLength.eventually_ge_atTop (4 * (|x.2| + |y₀.2| + 1))] with T h₁ h₂ h₃ hT
  have h₁' : |(holoMap (doubleTurn (2 * (T : ℝ))) (moveTime (-(2 * (T : ℝ))) x)).2| <
      |y₀.2| + 1 := h₁
  have hT' : |x.2| < 2 * (T : ℝ) := by linarith [abs_nonneg y₀.2, abs_nonneg x.2]
  have hx' := mem_puncturedStrip_of_abs_lt hx hT'
  congr 2
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, triangleEval_apply]
  refine ((rep_shiftSections (isShiftCut_neckRes (isLongNeck_neckLength T)
    (gluePunctures_triangles (T : ℝ)) false) w
      (mem_puncturedStrip_zero.2 ⟨h₃, h₂⟩)).trans ?_).trans
    (rep_shiftSections (isShiftCut_neckRes (isLongNeck_neckLength T)
      (gluePunctures_triangles (T : ℝ)) true) (doubleSections (neckHeight_le T) w)
        (mem_puncturedStrip_zero.2 hx)).symm
  rw [(neckCuts_eq T (w := |y₀.2| + 1) (by linarith [abs_nonneg x.2])
      (by simpa [glueShift] using h₁'.le)).2,
    (neckCuts_eq T (w := |x.2|) (by linarith [abs_nonneg y₀.2]) (by simp [glueShift])).2,
    one_smul, one_smul,
    show moveTime (-glueShift (T : ℝ) true) x = moveTime (-(2 * (T : ℝ))) x by simp [glueShift],
    rep_doubleSections _ hx'.2]
  simp [glueShift, moveTime]

end FloerTheory.RectangleSigns

end
