/-
Right-hand sides of two triangles under the double turn of a long rectangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.SideBorders
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleBound
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleValues

/-!
# Inserted right-hand sides under the double turn

At a long neck of two triangles the double turn carries a right-hand side inserted in the lower
piece nearly to the one turned by the automorphism and inserted in the upper piece, and one inserted
in the upper piece nearly to the one turned twice and inserted in the lower piece.  The maps have
one bound, so it is enough to see this for right-hand sides with compact support in the open strip,
where the doubly turned points and derivatives converge uniformly.

## Main results

* `FloerTheory.RectangleSigns.dense_innerTargets`: the dense right-hand sides of a triangle.
* `FloerTheory.RectangleSigns.tendsto_norm_doubleTarget_cutE_sub`: **for all right-hand sides**.
* `FloerTheory.RectangleSigns.changeFields_cornerMap_tgt`: the automorphism on good ones.
* `FloerTheory.RectangleSigns.tendsto_norm_doubleTarget_cutE_tgt`,
  `FloerTheory.RectangleSigns.tendsto_norm_doubleTarget_cutE'_tgt`: **both pieces**.
-/

open MeasureTheory Set Filter Topology Complex
open HeegaardFloer (strip)
open FloerAnalysis hiding triangleStrip openStrip_subset_triangleStrip
open FloerAnalysis.Punctured
open FloerAnalysis.Orientation (two_lt_four four_ne_top)
open FloerAnalysis.Gauge (mulI mulI_apply)
open FarFloer.Signs (TriangleE triangleSpaces triangleTargetSubmodule triangleTargetEmb_ae_eq
  rotateTarget rotateTarget_mem rotateTarget_apply rotateTarget_three rotationFactor
  cornerCoord_iterate_three mapsTo_cornerCoord openStrip_subset_triangleStrip norm_le_mul_norm_one)
open FarFloer.ContactIndependence (triangleStrip triangleWeight)
open scoped Real ENNReal ComplexConjugate

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- The action of a structure on a multiple. -/
theorem conjAction_ofReal_mul_smul (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (c : ℂ) (r s : ℝ)
    (v : Fin d → ℂ) : conjAction L (c * r) (s • v) = (r * s) • conjAction L c v := by
  simp only [conjAction_apply, map_smul, Complex.re_mul_ofReal, Complex.im_mul_ofReal]
  module

/-- Near numbers act nearly alike on near vectors. -/
theorem norm_conjAction_sub_le (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (c c' : ℂ)
    (v v' : Fin d → ℂ) : ‖conjAction L c v - conjAction L c' v'‖ ≤
      ‖c - c'‖ * (1 + ‖L‖) * ‖v‖ + ‖c'‖ * (1 + ‖L‖) * ‖v - v'‖ := by
  rw [show conjAction L c v - conjAction L c' v' =
      conjAction L (c - c') v + conjAction L c' (v - v') by
    simp only [conjAction_apply, Complex.sub_re, Complex.sub_im, map_sub]
    module]
  exact (norm_add_le _ _).trans (add_le_add
    (ContinuousLinearMap.le_of_opNorm_le _ (norm_conjAction_le L _) v)
    (ContinuousLinearMap.le_of_opNorm_le _ (norm_conjAction_le L _) (v - v')))

/-- **Scaled continuous maps of compact support in the open strip are dense.** -/
theorem dense_innerTargets : Dense {f : TriangleE d | ∃ g : ℝ × ℝ → Fin d → ℂ,
    Continuous g ∧ HasCompactSupport g ∧ tsupport g ⊆ openStrip ∧
      f =ᵐ[puncturedMeasure ({0} : Finset ℝ)] fun y => scale ({0} : Finset ℝ) y • g y} := by
  obtain ⟨M, hd, hM⟩ := exists_scaleMul (E := Fin d → ℂ) (μ := volume.restrict strip) (p := 4)
    (measurable_puncturedDensity {0}) (one_le_puncturedDensity {0}) (by norm_num) (by norm_num)
  have hs : Dense {v : Lp (Fin d → ℂ) 4 (volume.restrict strip : Measure (ℝ × ℝ)) |
      ∃ g : ℝ × ℝ → Fin d → ℂ, Continuous g ∧ HasCompactSupport g ∧ tsupport g ⊆ openStrip ∧
        v =ᵐ[volume.restrict strip] g} := by
    refine Metric.dense_iff.2 fun v r hr => ?_
    obtain ⟨w, ⟨G, hwG, hGc, hG⟩, hw⟩ := Metric.mem_closure_iff.1
      ((Lp.dense_hasCompactSupport_contDiff (E := ℝ × ℝ) (F := Fin d → ℂ) (p := 4)
        (μ := volume.restrict strip) (by norm_num)) v) (r / 2) (half_pos hr)
    obtain ⟨w', G', hc, hs, ht, he, hd⟩ :=
      exists_inner_close hG.continuous hGc hwG (show 0 < r / 4 by positivity)
    refine ⟨w', ?_, G', hc, hs, ht, he⟩
    rw [Metric.mem_ball]
    have hdd : dist w' w ≤ r / 4 := by rw [dist_comm, dist_eq_norm]; exact hd
    linarith [dist_triangle w' w v, dist_comm v w]
  refine (hd.dense_image M.continuous hs).mono ?_
  rintro _ ⟨v, ⟨g, hg, hgc, hgs, hvg⟩, rfl⟩
  refine ⟨g, hg, hgc, hgs, (hM v).trans ?_⟩
  filter_upwards [(withDensity_absolutelyContinuous _ _ :
    puncturedMeasure ({0} : Finset ℝ) ≪ volume.restrict strip).ae_le hvg] with y hy
  rw [hy]
  rfl

/-- **The comparison for compact supports.** -/
theorem eventually_norm_doubleTarget_cutE_sub_le {g : ℝ × ℝ → Fin d → ℂ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ openStrip) {f : TriangleE d}
    (hf : f =ᵐ[puncturedMeasure ({0} : Finset ℝ)] fun y => scale ({0} : Finset ℝ) y • g y)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T : NeckLength in atTop,
      ‖doubleTarget (pos_of_fifth_le (neckHeight_le T)) ((trianglePatching d T).cutE f) -
        (trianglePatching d T).cutE' (changeFields (A := fun _ => mulI d) isWeightChange_cornerMap
          (mulI_field_props d).1 f)‖ ≤ δ := by
  set K := tsupport g
  have hK : IsCompact K := hgc.isCompact
  have hopen : ∀ {y : ℝ × ℝ}, y ∈ openStrip → cornerCoord y ∈ openStrip := fun {y} hy => by
    rw [← interior_strip_eq_openStrip, mem_interior_strip_iff] at hy ⊢
    rw [cornerCoord, holoMap, ContinuousLinearEquiv.symm_apply_apply]
    exact mapsTo_cornerMap hy
  have hK₂ : IsCompact ((fun y => cornerCoord (cornerCoord y)) '' K) :=
    hK.image_of_continuousOn ((contDiffOn_cornerCoord.continuousOn.comp
      contDiffOn_cornerCoord.continuousOn mapsTo_cornerCoord).mono
        (hgs.trans openStrip_subset_triangleStrip))
  obtain ⟨r, hr, hrs⟩ := hK₂.exists_cthickening_subset_open
    (interior_strip_eq_openStrip ▸ isOpen_interior : IsOpen openStrip)
      (image_subset_iff.2 fun y hy => hopen (hopen (hgs hy)))
  set K' := Metric.cthickening r ((fun y => cornerCoord (cornerCoord y)) '' K)
  have hK' : IsCompact K' := hK₂.cthickening
  obtain ⟨R₀, hR₀⟩ := (hK.union hK').isBounded.exists_norm_le
  set R := |R₀|
  have hR : ∀ x ∈ K ∪ K', |x.2| ≤ R := fun x hx =>
    ((norm_snd_le x).trans (hR₀ x hx)).trans (le_abs_self R₀)
  obtain ⟨B₀, hB₀⟩ := hg.bounded_above_of_compact_support hgc
  set B := |B₀|
  have hB : ∀ y, ‖g y‖ ≤ B := fun y => (hB₀ y).trans (le_abs_self B₀)
  obtain ⟨D₀, hD₀⟩ := hK'.exists_bound_of_continuousOn
    (f := fun u : ℝ × ℝ => cornerDeriv 0 (equivRealProdCLM.symm u)) (by
      have he : Continuous fun u : ℝ × ℝ => cornerExp 0 (equivRealProdCLM.symm u) := by
        unfold cornerExp; fun_prop
      refine (he.continuousOn.div (continuousOn_const.sub he.continuousOn) fun u hu h => ?_)
      refine cornerExp_sub_one_ne_zero (c := 0) (z := equivRealProdCLM.symm u)
        (mem_interior_strip_iff.1 (interior_strip_eq_openStrip.symm ▸ hrs hu)) ?_
      linear_combination -h)
  set D := |D₀|
  have hD : ∀ u ∈ K', ‖cornerDeriv 0 (equivRealProdCLM.symm u)‖ ≤ D := fun u hu =>
    (hD₀ u hu).trans (le_abs_self D₀)
  obtain ⟨M, -, hM⟩ := exists_scaleMul (E := Fin d → ℂ) (μ := volume.restrict strip) (p := 4)
    (measurable_puncturedDensity {0}) (one_le_puncturedDensity {0}) (by norm_num) (by norm_num)
  set Θ : TriangleE d := M (indicatorConstLp 4 hK'.measurableSet
    ((Measure.restrict_apply_le _ _).trans_lt hK'.measure_lt_top).ne (fun _ : Fin d => (1 : ℂ)))
  have hΘ : Θ =ᵐ[puncturedMeasure ({0} : Finset ℝ)] fun y => scale ({0} : Finset ℝ) y •
      K'.indicator (fun _ (_ : Fin d) => (1 : ℂ)) y := by
    refine (hM _).trans ?_
    filter_upwards [(withDensity_absolutelyContinuous _ _ :
      puncturedMeasure ({0} : Finset ℝ) ≪ volume.restrict strip).ae_le
        (indicatorConstLp_coeFn (p := 4) (hs := hK'.measurableSet)
          (hμs := ((Measure.restrict_apply_le _ _).trans_lt hK'.measure_lt_top).ne)
          (c := fun _ : Fin d => (1 : ℂ)))] with y hy
    rw [hy]
    rfl
  obtain ⟨c, hc1, hc⟩ := exists_norm_neck_le d 4 (C := fun _ => ({0} : Finset ℝ))
    fun _ => isSpaced_zero
  set E := 1 + ‖mulI d‖
  set ε := δ / (c * ‖Θ‖ + 1)
  have hc0 : 0 ≤ c := zero_le_one.trans hc1
  have hε : 0 < ε := div_pos hδ (by positivity)
  obtain ⟨a, ha, hau⟩ := Metric.uniformContinuous_iff.1
    (hg.uniformContinuous_of_tendsto_cocompact (x := 0) hgc.is_zero_at_infty)
    (ε / (2 * ((D + 1) * E))) (by positivity)
  have hlim : Tendsto (fun T : NeckLength => 2 * Real.exp (-(π * (2 * (T : ℝ) - R)))) atTop
      (𝓝 0) := by
    simpa [sub_eq_add_neg] using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_atTop_add_const_right atTop (-R)
        (tendsto_neckLength.const_mul_atTop two_pos)).const_mul_atTop Real.pi_pos)).const_mul 2)
  filter_upwards [hlim.eventually (eventually_lt_nhds
      (show (0 : ℝ) < min (min r a) (min 1 (ε / (2 * (E * (B + 1))))) by positivity)),
    tendsto_neckLength.eventually_ge_atTop (4 * (R + 1))] with T hb hTR
  simp only [lt_min_iff] at hb
  obtain ⟨⟨hbr, hba⟩, hb1, hbε⟩ := hb
  set b := 2 * Real.exp (-(π * (2 * (T : ℝ) - R))) with hbdef
  set H := 2 * (T : ℝ) with hHdef
  have hH : 0 < H := pos_of_fifth_le (neckHeight_le T)
  have hS := isWeightChange_cornerMap
  have hT := isWeightChange_doubleTurn hH
  set hi₀ := isShiftCut_neckIns (isLongNeck_neckLength T) (gluePunctures_triangles (T : ℝ)) false
  set hi₁ := isShiftCut_neckIns (isLongNeck_neckLength T) (gluePunctures_triangles (T : ℝ)) true
  refine le_trans (Lp.norm_le_mul_norm_of_ae_le_mul (c := ε) (g := shiftValue hi₁ Θ) ?_) ?_
  swap
  · have hn := ContinuousLinearMap.le_of_opNorm_le _ (hc T (isLongNeck_neckLength T)
      (isSpaced_pair (neckHeight_le T)) (gluePunctures_triangles (T : ℝ)) true).2.2.1 Θ
    calc ε * ‖shiftValue hi₁ Θ‖ ≤ ε * (c * ‖Θ‖) := mul_le_mul_of_nonneg_left hn hε.le
      _ ≤ ε * (c * ‖Θ‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
      _ = δ := div_mul_cancel₀ _ (by positivity)
  filter_upwards [Lp.coeFn_sub (doubleTarget hH (shiftValue hi₀ f))
      (shiftValue hi₁ (changeFields (A := fun _ => mulI d) hS (mulI_field_props d).1 f)),
    coeFn_changeFields hT (A := fun _ => mulI d) (mulI_field_props d).1 (shiftValue hi₀ f),
    hT.ae_comp (coeFn_shiftValue_smul hi₀ f),
    hT.ae_comp (ae_moveTime hf ({0, H} : Finset ℝ) (glueShift (T : ℝ) false)),
    coeFn_shiftValue_smul hi₁ (changeFields (A := fun _ => mulI d) hS (mulI_field_props d).1 f),
    ae_moveTime (coeFn_changeFields hS (A := fun _ => mulI d) (mulI_field_props d).1 f)
      ({0, H} : Finset ℝ) (glueShift (T : ℝ) true),
    ae_moveTime (hS.ae_comp hf) ({0, H} : Finset ℝ) (glueShift (T : ℝ) true),
    coeFn_shiftValue_smul hi₁ Θ,
    ae_moveTime hΘ ({0, H} : Finset ℝ) (glueShift (T : ℝ) true),
    ae_mem_interior ({0, H} : Finset ℝ)] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ hx
  rw [show (trianglePatching d T).cutE f = shiftValue hi₀ f from rfl,
    show (trianglePatching d T).cutE' (changeFields (A := fun _ => mulI d) isWeightChange_cornerMap
      (mulI_field_props d).1 f) = shiftValue hi₁ (changeFields (A := fun _ => mulI d) hS
        (mulI_field_props d).1 f) from rfl,
    h₁, Pi.sub_apply, doubleTarget, doubleFields, ContinuousLinearEquiv.equivOfInverse_apply,
    h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉]
  simp only [glueShift, cond_true, cond_false, ← hHdef]
  set y := holoMap (doubleTurn H) x with hydef
  set u := moveTime H x with hudef
  have hy₀ : moveTime 0 y = y := by simp [moveTime]
  rw [hy₀]
  set σ := scale ({0, H} : Finset ℝ) x with hσdef
  have hσy := (scale_spec ({0, H} : Finset ℝ) y).2.2
  have hτy := (scale_spec ({0} : Finset ℝ) y).2.2
  have hτu := (scale_spec ({0} : Finset ℝ) u).2.2
  have hτc := (scale_spec ({0} : Finset ℝ) (holoMap (cornerMap 0) u)).2.2
  have eL : conjAction (mulI d) (changeFactor ({0, H} : Finset ℝ) {0, H} (doubleTurn H)
        (doubleDeriv H) x)
      (insCut (T : ℝ) false y.2 • Punctured.scaleRatio ({0} : Finset ℝ) {0, H} 0 y •
        scale ({0} : Finset ℝ) y • g y) =
      σ • insCut (T : ℝ) false y.2 •
        conjAction (mulI d) (doubleDeriv H (equivRealProdCLM.symm x)) (g y) := by
    rw [changeFactor, smul_smul, smul_smul, conjAction_ofReal_mul_smul, smul_smul]
    congr 1
    rw [Punctured.scaleRatio, hy₀, ← hydef, ← hσdef]
    linear_combination (σ * insCut (T : ℝ) false y.2 * (scale ({0, H} : Finset ℝ) y *
      unscale ({0, H} : Finset ℝ) y)) * hτy + (σ * insCut (T : ℝ) false y.2) * hσy
  have eR : insCut (T : ℝ) true x.2 • Punctured.scaleRatio ({0} : Finset ℝ) {0, H} H x •
      conjAction (mulI d) (changeFactor ({0} : Finset ℝ) {0} (cornerMap 0) (cornerDeriv 0) u)
        (scale ({0} : Finset ℝ) (holoMap (cornerMap 0) u) • g (holoMap (cornerMap 0) u)) =
      σ • insCut (T : ℝ) true x.2 •
        conjAction (mulI d) (cornerDeriv 0 (equivRealProdCLM.symm u)) (g (cornerCoord u)) := by
    rw [changeFactor, conjAction_ofReal_mul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    rw [Punctured.scaleRatio, ← hudef, ← hσdef]
    linear_combination (σ * insCut (T : ℝ) true x.2 * (scale ({0} : Finset ℝ) u *
      unscale ({0} : Finset ℝ) u)) * hτc + (σ * insCut (T : ℝ) true x.2) * hτu
  rw [eL, eR, ← smul_sub, smul_comm (insCut (T : ℝ) true x.2)
      (Punctured.scaleRatio ({0} : Finset ℝ) {0, H} H x), smul_comm (insCut (T : ℝ) true x.2),
    smul_smul (Punctured.scaleRatio ({0} : Finset ℝ) {0, H} H x),
    show Punctured.scaleRatio ({0} : Finset ℝ) {0, H} H x * scale ({0} : Finset ℝ) u = σ by
      rw [Punctured.scaleRatio, ← hudef]; linear_combination σ * hτu,
    norm_smul, norm_smul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hxz : equivRealProdCLM.symm x ∈ complexStrip := mem_interior_strip_iff.1 hx
  have hu : u ∈ interior strip := by
    rw [mem_interior_strip_iff, hudef, symm_moveTime]
    exact sub_mul_I_mem hxz H
  by_cases huK : u ∈ K'
  · have hu2 : |x.2 - H| ≤ R := hR u (Or.inr huK)
    rw [(neckCuts_eq T (w := R) (j := true) (by linarith) (by simpa [glueShift] using hu2)).1,
      one_smul, one_smul, indicator_of_mem huK]
    have hins : insCut (T : ℝ) false y.2 •
        conjAction (mulI d) (doubleDeriv H (equivRealProdCLM.symm x)) (g y) =
          conjAction (mulI d) (doubleDeriv H (equivRealProdCLM.symm x)) (g y) := by
      by_cases hyK : y ∈ K
      · rw [(neckCuts_eq T (w := R) (j := false) (by linarith)
          (by simpa [glueShift] using hR y (Or.inl hyK))).1, one_smul]
      · simp [image_eq_zero_of_notMem_tsupport hyK]
    rw [hins]
    refine norm_le_mul_norm_one ?_
    have hq : Real.exp (-(π * (H + u.2))) ≤ b / 2 := by
      rw [hbdef, mul_div_cancel_left₀ _ two_ne_zero]
      refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le))
      linarith [(abs_le.1 (hR u (Or.inr huK))).1]
    obtain ⟨hp, hd'⟩ := norm_doubleTurn_upper_le hH hu (by linarith)
    have hxu : moveTime (-H) u = x := by simp [hudef]
    rw [hxu, ← hydef] at hp
    rw [hxu] at hd'
    have hgg : ‖g y - g (cornerCoord u)‖ ≤ ε / (2 * ((D + 1) * E)) := by
      rw [← dist_eq_norm]
      exact (hau (by rw [dist_eq_norm]; linarith)).le
    refine (norm_conjAction_sub_le _ _ _ _ _).trans ?_
    have hbε' : b * (E * B) ≤ ε / 2 := by
      rw [lt_div_iff₀ (by positivity)] at hbε
      nlinarith [show (0 : ℝ) ≤ b * E from mul_nonneg (by positivity) (by positivity)]
    have h1 : ‖doubleDeriv H (equivRealProdCLM.symm x) -
        cornerDeriv 0 (equivRealProdCLM.symm u)‖ * E * ‖g y‖ ≤ b * E * B :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (hB y)
        (norm_nonneg _) (by positivity)
    have h2 : ‖cornerDeriv 0 (equivRealProdCLM.symm u)‖ * E * ‖g y - g (cornerCoord u)‖ ≤
        (D + 1) * E * (ε / (2 * ((D + 1) * E))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [hD u huK]) (by positivity)) hgg
        (norm_nonneg _) (by positivity)
    rw [show (D + 1) * E * (ε / (2 * ((D + 1) * E))) = ε / 2 by
      have : (D + 1) * E ≠ 0 := (mul_pos (by positivity) (by positivity)).ne'
      rw [← mul_div_assoc, mul_comm 2, ← div_div, mul_div_cancel_left₀ _ this]] at h2
    linarith
  · rw [indicator_of_notMem huK]
    have hgy : g y = 0 := image_eq_zero_of_notMem_tsupport fun hyK => huK (by
      have hyi : y ∈ interior strip := interior_strip_eq_openStrip.symm ▸ hgs hyK
      have hq : Real.exp (-(π * (H - y.2))) ≤ b / 2 := by
        rw [hbdef, mul_div_cancel_left₀ _ two_ne_zero]
        refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le))
        linarith [(abs_le.1 (hR y (Or.inl hyK))).2]
      have hn := norm_doubleTurn_lower_le hH hyi (by linarith)
      have hback : holoMap (doubleTurn H) y = x := by
        simp only [hydef, holoMap, ContinuousLinearEquiv.symm_apply_apply,
          doubleTurn_doubleTurn hH hxz, ContinuousLinearEquiv.apply_symm_apply]
      rw [hback, ← hudef] at hn
      refine Metric.mem_cthickening_of_dist_le u _ r _ (mem_image_of_mem _ hyK) ?_
      rw [dist_eq_norm]
      linarith)
    have hgc' : g (cornerCoord u) = 0 := image_eq_zero_of_notMem_tsupport fun hcK => huK (by
      refine Metric.self_subset_cthickening _ ⟨cornerCoord u, hcK, ?_⟩
      exact cornerCoord_iterate_three
        (openStrip_subset_triangleStrip (interior_strip_eq_openStrip ▸ hu)))
    simp [hgy, hgc']

/-- **The comparison for all right-hand sides of the lower piece.** -/
theorem tendsto_norm_doubleTarget_cutE_sub (f : TriangleE d) :
    Tendsto (fun T : NeckLength =>
      ‖doubleTarget (pos_of_fifth_le (neckHeight_le T)) ((trianglePatching d T).cutE f) -
        (trianglePatching d T).cutE' (changeFields (A := fun _ => mulI d) isWeightChange_cornerMap
          (mulI_field_props d).1 f)‖) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := exists_norm_doubleTarget_le d
  obtain ⟨c, hc1, hc⟩ := exists_norm_neck_le d 4 (C := fun _ => ({0} : Finset ℝ))
    fun _ => isSpaced_zero
  set S : TriangleE d →L[ℝ] TriangleE d :=
    changeFields (A := fun _ => mulI d) isWeightChange_cornerMap (mulI_field_props d).1
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  set N := |K| * c + c * ‖S‖ + 1
  have hc0 : 0 ≤ c := zero_le_one.trans hc1
  have hN : 0 < N := by positivity
  obtain ⟨f₀, ⟨g, hg, hgc, hgs, hf₀⟩, hd⟩ :=
    Metric.mem_closure_iff.1 (dense_innerTargets (d := d) f) (δ / (4 * N)) (by positivity)
  filter_upwards [eventually_norm_doubleTarget_cutE_sub_le hg hgc hgs hf₀
    (show 0 < δ / 4 by positivity)] with T h₀
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  rw [dist_eq_norm] at hd
  have hH := pos_of_fifth_le (neckHeight_le T)
  have hcut := hc T (isLongNeck_neckLength T) (isSpaced_pair (neckHeight_le T))
    (gluePunctures_triangles (T : ℝ))
  have h₁ : ‖doubleTarget hH ((trianglePatching d T).cutE (f - f₀))‖ ≤ |K| * c * ‖f - f₀‖ := by
    refine (hK hH _).trans ((mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.le_of_opNorm_le _ (hcut false).2.2.1 _) (abs_nonneg K)
  have h₂ : ‖(trianglePatching d T).cutE' (S (f - f₀))‖ ≤ c * ‖S‖ * ‖f - f₀‖ := by
    refine (ContinuousLinearMap.le_of_opNorm_le _ (hcut true).2.2.1 _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (S.le_opNorm _) hc0
  have e : doubleTarget hH ((trianglePatching d T).cutE f) - (trianglePatching d T).cutE' (S f) =
      (doubleTarget hH ((trianglePatching d T).cutE f₀) -
        (trianglePatching d T).cutE' (S f₀)) +
      (doubleTarget hH ((trianglePatching d T).cutE (f - f₀)) -
        (trianglePatching d T).cutE' (S (f - f₀))) := by
    simp only [map_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans_lt ?_
  have h₃ := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  have h₄ : N * ‖f - f₀‖ ≤ δ / 4 := by
    have := mul_le_mul_of_nonneg_left hd.le hN.le
    rwa [show N * (δ / (4 * N)) = δ / 4 by field_simp] at this
  nlinarith [norm_nonneg (f - f₀)]

/-- **The automorphism on good right-hand sides** is the change by the coordinate at the puncture.
-/
theorem changeFields_cornerMap_tgt (ψ : triangleTargetSubmodule d) :
    changeFields (A := fun _ => mulI d) isWeightChange_cornerMap (mulI_field_props d).1
        ((triangleSpaces d).tgt ψ) =
      (triangleSpaces d).tgt ⟨rotateTarget d ψ.1, rotateTarget_mem ψ.2⟩ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_changeFields isWeightChange_cornerMap (A := fun _ => mulI d)
      (mulI_field_props d).1 ((triangleSpaces d).tgt ψ),
    isWeightChange_cornerMap.ae_comp (triangleTargetEmb_ae_eq four_ne_top ψ),
    triangleTargetEmb_ae_eq four_ne_top ⟨rotateTarget d ψ.1, rotateTarget_mem ψ.2⟩,
    ae_mem_interior ({0} : Finset ℝ)] with u h₁ h₂ h₃ hu
  have hu' := openStrip_subset_triangleStrip (interior_strip_eq_openStrip ▸ hu)
  refine h₁.trans (Eq.trans ?_ h₃.symm)
  rw [show (triangleSpaces d).tgt ψ = FarFloer.Signs.triangleTargetEmb four_ne_top ψ from rfl, h₂,
    rotateTarget_apply _ hu', changeFactor, conjAction_ofReal_mul_smul]
  rw [show holoMap (cornerMap 0) u = cornerCoord u from rfl, FarFloer.Signs.scaleRatio,
    FarFloer.Signs.scaleRatio, rotationFactor]
  have hw := (FarFloer.Signs.triangleWeight_pos hu'.2).ne'
  have hσ := (scale_spec ({0} : Finset ℝ) (cornerCoord u)).2.2
  have hconj : ∀ (z : ℂ) (v : Fin d → ℂ), conjAction (mulI d) z v = conj z • v := fun z v => by
    ext i
    simp [Complex.ext_iff, sub_eq_add_neg]
  simp only [hconj, ← smul_smul, Complex.coe_smul]
  simp only [smul_smul]
  congr 1
  field_simp
  linear_combination (scale ({0} : Finset ℝ) u / triangleWeight (cornerCoord u)) * hσ

/-- **The lower piece under the double turn.** -/
theorem tendsto_norm_doubleTarget_cutE_tgt (ψ : triangleTargetSubmodule d) :
    Tendsto (fun T : NeckLength =>
      ‖doubleTarget (pos_of_fifth_le (neckHeight_le T))
          ((trianglePatching d T).cutE ((triangleSpaces d).tgt ψ)) -
        (trianglePatching d T).cutE'
          ((triangleSpaces d).tgt ⟨rotateTarget d ψ.1, rotateTarget_mem ψ.2⟩)‖) atTop (𝓝 0) := by
  simp only [← changeFields_cornerMap_tgt ψ]
  exact tendsto_norm_doubleTarget_cutE_sub _

/-- **The upper piece under the double turn.** -/
theorem tendsto_norm_doubleTarget_cutE'_tgt (ψ : triangleTargetSubmodule d) :
    Tendsto (fun T : NeckLength =>
      ‖doubleTarget (pos_of_fifth_le (neckHeight_le T))
          ((trianglePatching d T).cutE' ((triangleSpaces d).tgt ψ)) -
        (trianglePatching d T).cutE ((triangleSpaces d).tgt
          ⟨rotateTarget d (rotateTarget d ψ.1), rotateTarget_mem (rotateTarget_mem ψ.2)⟩)‖)
      atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := exists_norm_doubleTarget_le d
  set χ : triangleTargetSubmodule d :=
    ⟨rotateTarget d (rotateTarget d ψ.1), rotateTarget_mem (rotateTarget_mem ψ.2)⟩
  have h3 : (⟨rotateTarget d χ.1, rotateTarget_mem χ.2⟩ : triangleTargetSubmodule d) = ψ :=
    Subtype.ext (rotateTarget_three ψ.2.1)
  have h := tendsto_norm_doubleTarget_cutE_tgt χ
  rw [h3] at h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun T => ?_) (by simpa using h.const_mul K)
  have hH := pos_of_fifth_le (neckHeight_le T)
  have e : doubleTarget hH ((trianglePatching d T).cutE' ((triangleSpaces d).tgt ψ)) -
      (trianglePatching d T).cutE ((triangleSpaces d).tgt χ) =
      doubleTarget hH ((trianglePatching d T).cutE' ((triangleSpaces d).tgt ψ) -
        doubleTarget hH ((trianglePatching d T).cutE ((triangleSpaces d).tgt χ))) := by
    rw [map_sub]
    congr 1
    conv_lhs => rw [← (doubleTarget hH).symm_apply_apply
      ((trianglePatching d T).cutE ((triangleSpaces d).tgt χ)), doubleTarget_symm hH]
  rw [e]
  refine (hK hH _).trans_eq ?_
  rw [norm_sub_rev]

end FloerTheory.RectangleSigns

end
