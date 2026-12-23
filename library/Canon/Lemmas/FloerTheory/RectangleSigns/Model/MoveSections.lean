/-
The isomorphisms of the Banach spaces of two rectangle strips given by a move of the height.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.HeightMove
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.LocalMember
import Canon.Lemmas.FloerTheory.RectangleSigns.Setting
import Canon.Lemmas.FloerAnalysis.TR.AugmentedChart
import Canon.Lemmas.FloerAnalysis.TRI.VerticalChange

/-!
# Sections moved by a change of the height

A move `g` from the height `h` to the height `H` carries a section `ξ` of the strip of height `H`
to `ξ ∘ (s, g t)` on that of height `h`.  On stored jets, which are scaled derivatives, this
multiplies the derivatives by the ratio of the two scales and the one in the time by `g'` as well.
Right-hand sides are composed and multiplied by that ratio times `g'`.  Both operations are
isomorphisms of the Banach spaces and they compose as the moves do.

## Main definitions

* `FloerTheory.RectangleSigns.moveRatio`: the ratio of the scales.
* `FloerTheory.RectangleSigns.moveJets`, `FloerTheory.RectangleSigns.moveTarget`: the operators on
  the classes.
* `FloerTheory.RectangleSigns.moveSections`, `FloerTheory.RectangleSigns.moveFields`: the
  isomorphisms.

## Main results

* `FloerTheory.RectangleSigns.moveJets_mem`: a moved section is a section.
* `FloerTheory.RectangleSigns.moveJets_comp`: composition.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip)
open FloerAnalysis FloerAnalysis.Punctured
open FloerAnalysis.TR (Jet openStrip_subset_strip)
open scoped Real ContDiff ENNReal NNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h H L : ℝ} {f g : ℝ → ℝ}

/-- The ratio of the scales at a point and at its image. -/
def moveRatio (h H : ℝ) (g : ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  scale ({0, h} : Finset ℝ) x * unscale ({0, H} : Finset ℝ) (movePoint g x)

/-- The factor on stored jets. -/
def moveJetField (d : ℕ) (h H : ℝ) (g : ℝ → ℝ) (x : ℝ × ℝ) : Jet d →L[ℝ] Jet d :=
  ((ContinuousLinearMap.inl ℝ (Fin d → ℂ) _).comp (ContinuousLinearMap.fst ℝ _ _)) +
    moveRatio h H g x • (((ContinuousLinearMap.inr ℝ (Fin d → ℂ) _).comp
      ((ContinuousLinearMap.inl ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
        (ContinuousLinearMap.fst ℝ _ _))).comp (ContinuousLinearMap.snd ℝ (Fin d → ℂ) _)) +
    (moveRatio h H g x * deriv g x.2) • (((ContinuousLinearMap.inr ℝ (Fin d → ℂ) _).comp
      ((ContinuousLinearMap.inr ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
        (ContinuousLinearMap.snd ℝ _ _))).comp (ContinuousLinearMap.snd ℝ (Fin d → ℂ) _))

/-- The factor on jets in coordinates. -/
theorem moveJetField_apply (x : ℝ × ℝ) (z : Jet d) :
    moveJetField d h H g x z =
      (z.1, moveRatio h H g x • z.2.1, (moveRatio h H g x * deriv g x.2) • z.2.2) := by
  simp [moveJetField]

/-- A weak derivative along the two axes gives the one along every vector. -/
theorem hasWeakPartial_combination {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {U : Set (ℝ × ℝ)} {a b c : ℝ × ℝ → V}
    (ha : HasWeakPartial U (1, 0) a b) (hc : HasWeakPartial U (0, 1) a c) (v : ℝ × ℝ) :
    HasWeakPartial U v a fun x => v.1 • b x + v.2 • c x := by
  intro w hw hw' hs
  obtain ⟨h₁, h₂, he⟩ := ha w hw hw' hs
  obtain ⟨k₁, k₂, ke⟩ := hc w hw hw' hs
  have hd : ∀ x, fderiv ℝ w x v • a x =
      v.1 • (fderiv ℝ w x (1, 0) • a x) + v.2 • (fderiv ℝ w x (0, 1) • a x) := fun x => by
    conv_lhs => rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by
      ext <;> simp, map_add, map_smul, map_smul]
    simp [add_smul, smul_smul]
  simp only [hd, smul_add, smul_comm (w _)]
  refine ⟨(h₁.smul v.1).add (k₁.smul v.2), (h₂.smul v.1).add (k₂.smul v.2), ?_⟩
  rw [integral_add (h₁.fun_smul v.1) (k₁.fun_smul v.2),
    integral_add (h₂.fun_smul v.1) (k₂.fun_smul v.2)]
  simp only [integral_smul, he, ke, smul_neg, neg_add]

namespace IsHeightMove

variable (hg : IsHeightMove h H g) (hh : 1 / 5 ≤ h) (hH : 1 / 5 ≤ H)

include hg hh hH in
/-- A move carries the measure to at most a multiple of the measure. -/
theorem exists_map_le :
    ∃ c : ℝ≥0, Measure.map (movePoint g) (puncturedMeasure ({0, h} : Finset ℝ)) ≤
      (c : ℝ≥0∞) • puncturedMeasure ({0, H} : Finset ℝ) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨m, hm, hle⟩ := hg.speed
  have hmap : Measure.map (movePoint g) (volume.restrict strip) ≤
      (ENNReal.ofReal m)⁻¹ • volume.restrict strip :=
    map_restrict_le_smul_of_le_det (B := strip) (measurableSet_Icc.prod MeasurableSet.univ)
      (fun x _ => (hasFDerivAt_vertical hg.contDiff x).hasFDerivWithinAt)
      (fun x _ y _ e => Prod.ext (congrArg Prod.fst e :)
        (hg.strictMono.injective (congrArg Prod.snd e :)))
      (fun x hx => ⟨hx.1, trivial⟩) hm fun x _ => by
        rw [det_vertical]
        exact (hle _).trans (le_abs_self _)
  have hd : ∀ x, puncturedDensity ({0, h} : Finset ℝ) x ≤
      883 * puncturedDensity ({0, H} : Finset ℝ) (movePoint g x) := fun x => by
    have h' := hg.inverse.density_le hH hh (movePoint g x)
    simpa [movePoint, hg.invFun_apply] using h'
  have htop : (883 : ℝ≥0∞) * (ENNReal.ofReal m)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hm).ne')
  refine ⟨((883 : ℝ≥0∞) * (ENNReal.ofReal m)⁻¹).toNNReal, Measure.le_iff.2 fun s hs => ?_⟩
  rw [ENNReal.coe_toNNReal htop]
  rw [Measure.map_apply hg.continuous_movePoint.measurable hs, Measure.smul_apply, smul_eq_mul,
    puncturedMeasure, puncturedMeasure,
    withDensity_apply _ (hg.continuous_movePoint.measurable hs), withDensity_apply _ hs]
  set F : ℝ × ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (puncturedDensity ({0, H} : Finset ℝ) y)
  have hF : Measurable F := (measurable_puncturedDensity _).ennreal_ofReal
  calc ∫⁻ x in movePoint g ⁻¹' s, ENNReal.ofReal (puncturedDensity ({0, h} : Finset ℝ) x)
        ∂volume.restrict strip
      ≤ ∫⁻ x in movePoint g ⁻¹' s, 883 * F (movePoint g x) ∂volume.restrict strip :=
        setLIntegral_mono' (hg.continuous_movePoint.measurable hs) fun x _ =>
          (ENNReal.ofReal_le_ofReal (hd x)).trans_eq (by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat])
    _ = ∫⁻ y in s, 883 * F y ∂Measure.map (movePoint g) (volume.restrict strip) :=
        (setLIntegral_map hs (hF.const_mul _) hg.continuous_movePoint.measurable).symm
    _ ≤ ∫⁻ y in s, 883 * F y ∂((ENNReal.ofReal m)⁻¹ • volume.restrict strip) :=
        lintegral_mono' (Measure.restrict_mono le_rfl hmap) le_rfl
    _ = 883 * (ENNReal.ofReal m)⁻¹ * ∫⁻ y in s, F y ∂volume.restrict strip := by
        rw [Measure.restrict_smul, lintegral_smul_measure, lintegral_const_mul _ hF, smul_eq_mul]
        ring

include hg hh hH in
/-- The ratio of the scales is bounded in absolute value. -/
theorem abs_moveRatio_le (x : ℝ × ℝ) : |moveRatio h H g x| ≤ 30 := by
  rw [moveRatio, abs_of_nonneg (mul_nonneg (scale_spec _ x).1.le (by rw [unscale]; exact Real.sqrt_nonneg _))]
  exact hg.scale_mul_unscale_le hh hH x

include hg in
/-- The ratio and the speed are measurable. -/
theorem measurable_moveRatio :
    Measurable (moveRatio h H g) ∧ Measurable fun x : ℝ × ℝ => deriv g x.2 :=
  ⟨(measurable_scale _).1.mul ((measurable_scale _).2.comp hg.continuous_movePoint.measurable),
    ((hg.contDiff.continuous_deriv (by simp)).comp continuous_snd).measurable⟩

include hg hh hH in
/-- Jets are moved by a bounded substitution. -/
theorem exists_isSubstitution_jets (d : ℕ) :
    ∃ c C : ℝ≥0, IsSubstitution (puncturedMeasure ({0, h} : Finset ℝ))
      (puncturedMeasure ({0, H} : Finset ℝ)) univ (movePoint g) (moveJetField d h H g) c C := by
  obtain ⟨c, hc⟩ := hg.exists_map_le hh hH
  obtain ⟨M, hM⟩ := hg.exists_deriv_le
  obtain ⟨hr, hs⟩ := hg.measurable_moveRatio
  set Q₀ : Jet d →L[ℝ] Jet d :=
    (ContinuousLinearMap.inl ℝ (Fin d → ℂ) _).comp (ContinuousLinearMap.fst ℝ _ _)
  set Q₁ : Jet d →L[ℝ] Jet d := ((ContinuousLinearMap.inr ℝ (Fin d → ℂ) _).comp
    ((ContinuousLinearMap.inl ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
      (ContinuousLinearMap.fst ℝ _ _))).comp (ContinuousLinearMap.snd ℝ (Fin d → ℂ) _)
  set Q₂ : Jet d →L[ℝ] Jet d := ((ContinuousLinearMap.inr ℝ (Fin d → ℂ) _).comp
    ((ContinuousLinearMap.inr ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
      (ContinuousLinearMap.snd ℝ _ _))).comp (ContinuousLinearMap.snd ℝ (Fin d → ℂ) _)
  refine ⟨c, (‖Q₀‖ + 30 * ‖Q₁‖ + 30 * |M| * ‖Q₂‖).toNNReal, MeasurableSet.univ, ?_, ?_, ?_, ?_⟩
  · exact hg.continuous_movePoint.aemeasurable
  · rw [Measure.restrict_univ]
    exact hc
  · exact (((stronglyMeasurable_const (b := Q₀)).add
      (hr.stronglyMeasurable.smul_const Q₁)).add
        ((hr.mul hs).stronglyMeasurable.smul_const Q₂)).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by positivity)]
    refine (norm_add₃_le).trans (add_le_add (add_le_add le_rfl ?_) ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hg.abs_moveRatio_le hh hH x) (norm_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right (mul_le_mul (hg.abs_moveRatio_le hh hH x) ?_
        (abs_nonneg _) (by norm_num)) (norm_nonneg _)
      rw [abs_of_pos (hg.deriv_pos _)]
      exact (hM _).trans (le_abs_self _)

include hg hh hH in
/-- Right-hand sides are moved by a bounded substitution. -/
theorem exists_isSubstitution_target (d : ℕ) :
    ∃ c C : ℝ≥0, IsSubstitution (puncturedMeasure ({0, h} : Finset ℝ))
      (puncturedMeasure ({0, H} : Finset ℝ)) univ (movePoint g)
      (fun x => (moveRatio h H g x * deriv g x.2) • ContinuousLinearMap.id ℝ (Fin d → ℂ)) c C := by
  obtain ⟨c, hc⟩ := hg.exists_map_le hh hH
  obtain ⟨M, hM⟩ := hg.exists_deriv_le
  obtain ⟨hr, hs⟩ := hg.measurable_moveRatio
  refine ⟨c, (30 * |M| * ‖ContinuousLinearMap.id ℝ (Fin d → ℂ)‖).toNNReal, MeasurableSet.univ,
    hg.continuous_movePoint.aemeasurable, by rw [Measure.restrict_univ]; exact hc,
    ((hr.mul hs).stronglyMeasurable.smul_const _).aestronglyMeasurable,
    Eventually.of_forall fun x => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by positivity), norm_smul,
    Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_right (mul_le_mul (hg.abs_moveRatio_le hh hH x) ?_
    (abs_nonneg _) (by norm_num)) (norm_nonneg _)
  rw [abs_of_pos (hg.deriv_pos _)]
  exact (hM _).trans (le_abs_self _)

end IsHeightMove

variable (hg : IsHeightMove h H g) (hh : 1 / 5 ≤ h) (hH : 1 / 5 ≤ H)

/-- The classes of jets on the strip of height `H` moved to that of height `h`. -/
def moveJets : Lp (Jet d) 4 (puncturedMeasure ({0, H} : Finset ℝ)) →L[ℝ]
    Lp (Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ)) :=
  substitution (hg.exists_isSubstitution_jets hh hH d).choose_spec.choose_spec

/-- The right-hand sides on the strip of height `H` moved to that of height `h`. -/
def moveTarget : RectangleE d H →L[ℝ] RectangleE d h :=
  substitution (hg.exists_isSubstitution_target hh hH d).choose_spec.choose_spec

/-- The values of moved jets. -/
theorem coeFn_moveJets (η : Lp (Jet d) 4 (puncturedMeasure ({0, H} : Finset ℝ))) :
    moveJets hg hh hH η =ᵐ[puncturedMeasure ({0, h} : Finset ℝ)] fun x =>
      ((η (movePoint g x)).1, moveRatio h H g x • (η (movePoint g x)).2.1,
        (moveRatio h H g x * deriv g x.2) • (η (movePoint g x)).2.2) := by
  filter_upwards [coeFn_substitution
    (hg.exists_isSubstitution_jets hh hH d).choose_spec.choose_spec η] with x hx
  rw [← moveJetField_apply]
  exact hx.trans (indicator_of_mem (mem_univ x) _)

/-- The values of moved right-hand sides. -/
theorem coeFn_moveTarget (η : RectangleE d H) :
    moveTarget hg hh hH η =ᵐ[puncturedMeasure ({0, h} : Finset ℝ)] fun x =>
      (moveRatio h H g x * deriv g x.2) • η (movePoint g x) := by
  filter_upwards [coeFn_substitution
    (hg.exists_isSubstitution_target hh hH d).choose_spec.choose_spec η] with x hx
  refine hx.trans ((indicator_of_mem (mem_univ x) _).trans ?_)
  simp

include hg hh hH in
/-- Almost every relation at the height `H` holds at the images. -/
theorem ae_movePoint {P : ℝ × ℝ → Prop} (hP : ∀ᵐ y ∂puncturedMeasure ({0, H} : Finset ℝ), P y) :
    ∀ᵐ x ∂puncturedMeasure ({0, h} : Finset ℝ), P (movePoint g x) := by
  obtain ⟨c, hc⟩ := hg.exists_map_le hh hH
  exact ae_of_ae_map hg.continuous_movePoint.aemeasurable
    ((Measure.absolutelyContinuous_of_le_smul hc).ae_le hP)

variable {hg hh hH}

/-- **Moves compose.** -/
theorem moveJets_comp (hf : IsHeightMove H L f) (hL : 1 / 5 ≤ L)
    (η : Lp (Jet d) 4 (puncturedMeasure ({0, L} : Finset ℝ))) :
    moveJets hg hh hH (moveJets hf hH hL η) = moveJets (hg.comp hf) hh hL η := by
  refine Lp.ext ?_
  filter_upwards [coeFn_moveJets hg hh hH (moveJets hf hH hL η),
    ae_movePoint hg hh hH (coeFn_moveJets hf hH hL η), coeFn_moveJets (hg.comp hf) hh hL η]
    with x h₁ h₂ h₃
  have hd : deriv (fun t => f (g t)) x.2 = deriv f (g x.2) * deriv g x.2 :=
    ((hf.hasDerivAt (g x.2)).comp x.2 (hg.hasDerivAt x.2)).deriv
  have hs : unscale ({0, H} : Finset ℝ) (movePoint g x) * scale ({0, H} : Finset ℝ)
      (movePoint g x) = 1 := by
    rw [mul_comm]
    exact (scale_spec _ _).2.2
  rw [h₁, h₂, h₃]
  simp only [smul_smul, moveRatio, hd, movePoint]
  simp only [movePoint] at hs
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> refine congrArg (· • _) ?_
  · linear_combination scale ({0, h} : Finset ℝ) x *
      unscale ({0, L} : Finset ℝ) (x.1, f (g x.2)) * hs
  · linear_combination scale ({0, h} : Finset ℝ) x *
      unscale ({0, L} : Finset ℝ) (x.1, f (g x.2)) * deriv f (g x.2) * deriv g x.2 * hs

/-- Moved right-hand sides compose. -/
theorem moveTarget_comp (hf : IsHeightMove H L f) (hL : 1 / 5 ≤ L) (η : RectangleE d L) :
    moveTarget hg hh hH (moveTarget hf hH hL η) = moveTarget (hg.comp hf) hh hL η := by
  refine Lp.ext ?_
  filter_upwards [coeFn_moveTarget hg hh hH (moveTarget hf hH hL η),
    ae_movePoint hg hh hH (coeFn_moveTarget hf hH hL η), coeFn_moveTarget (hg.comp hf) hh hL η]
    with x h₁ h₂ h₃
  have hd : deriv (fun t => f (g t)) x.2 = deriv f (g x.2) * deriv g x.2 :=
    ((hf.hasDerivAt (g x.2)).comp x.2 (hg.hasDerivAt x.2)).deriv
  have hs : unscale ({0, H} : Finset ℝ) (movePoint g x) * scale ({0, H} : Finset ℝ)
      (movePoint g x) = 1 := by
    rw [mul_comm]
    exact (scale_spec _ _).2.2
  rw [h₁, h₂, h₃]
  simp only [smul_smul, moveRatio, hd, movePoint]
  simp only [movePoint] at hs
  refine congrArg (· • _) ?_
  linear_combination scale ({0, h} : Finset ℝ) x *
    unscale ({0, L} : Finset ℝ) (x.1, f (g x.2)) * deriv f (g x.2) * deriv g x.2 * hs

/-- A move without displacement changes nothing. -/
theorem moveJets_eq_self {e : ℝ → ℝ} (he : IsHeightMove h h e) (hid : ∀ t, e t = t)
    (η : Lp (Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) : moveJets he hh hh η = η := by
  obtain rfl : e = id := funext hid
  refine Lp.ext ?_
  filter_upwards [coeFn_moveJets he hh hh η] with x h₁
  rw [h₁]
  simp [moveRatio, movePoint, (scale_spec ({0, h} : Finset ℝ) x).2.2]

/-- A move without displacement keeps the right-hand sides. -/
theorem moveTarget_eq_self {e : ℝ → ℝ} (he : IsHeightMove h h e) (hid : ∀ t, e t = t)
    (η : RectangleE d h) : moveTarget he hh hh η = η := by
  obtain rfl : e = id := funext hid
  refine Lp.ext ?_
  filter_upwards [coeFn_moveTarget he hh hh η] with x h₁
  rw [h₁]
  simp [moveRatio, movePoint, (scale_spec ({0, h} : Finset ℝ) x).2.2]

/-- **A moved section is a section.** -/
theorem moveJets_mem (ξ : RectangleW d hH) :
    moveJets hg hh hH ξ ∈ PuncturedSections d (isSpaced_pair hh) 4 := by
  set η : Lp (Jet d) 4 (puncturedMeasure ({0, H} : Finset ℝ)) :=
    (ξ : Lp (Jet d) 4 (puncturedMeasure ({0, H} : Finset ℝ)))
  set ζ := moveJets hg hh hH η
  have hj := coeFn_moveJets hg hh hH η
  refine mem_puncturedSpace_of_local (isSpaced_pair hh) (fun v lam hl hlc hls => ?_)
    (u := fun x => rep ξ (movePoint g x))
    ((continuousOn_rep ξ).comp hg.continuous_movePoint.continuousOn hg.mapsTo_puncturedStrip) ?_
    fun x _ hx => rep_mem_edge ξ (x := movePoint g x) hx
  swap
  · filter_upwards [hj, ae_movePoint hg hh hH (rep_ae_eq ξ)] with x h₁ h₂
    rw [h₁]
    exact h₂
  -- the weak derivatives inside the open strip
  set φ := Function.invFun g
  have hφ := hg.inverse
  have hpre : movePoint g ⁻¹' openStrip = openStrip := by
    ext x
    simp [movePoint, openStrip]
  set lam' : ℝ × ℝ → ℝ := fun y => lam (movePoint φ y)
  have hl' : ContDiff ℝ ∞ lam' :=
    hl.comp (contDiff_fst.prodMk (hφ.contDiff.comp contDiff_snd))
  have hback : ∀ y, movePoint g (movePoint φ y) = y := fun y =>
    Prod.ext rfl (hg.apply_invFun y.2)
  have hforth : ∀ x, movePoint φ (movePoint g x) = x := fun x =>
    Prod.ext rfl (hg.invFun_apply x.2)
  let e : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := movePoint φ, invFun := movePoint g, left_inv := hback, right_inv := hforth
      continuous_toFun := hφ.continuous_movePoint
      continuous_invFun := hg.continuous_movePoint }
  have hlc' : HasCompactSupport lam' := hlc.comp_homeomorph e
  have hls' : tsupport lam' ⊆ openStrip := fun y hy => by
    have h' := hls (tsupport_comp_subset_preimage lam hφ.continuous_movePoint hy)
    simpa [movePoint, openStrip] using h'
  have hd : ∀ x, fderiv ℝ lam x (1, 0) = fderiv ℝ lam' (movePoint g x) (1, 0) ∧
      fderiv ℝ lam x (0, 1) = deriv g x.2 * fderiv ℝ lam' (movePoint g x) (0, 1) := fun x => by
    have hc : HasFDerivAt (fun z => lam' (movePoint g z)) _ x :=
      (hl'.differentiable (by simp) _).hasFDerivAt.comp x (hasFDerivAt_vertical hg.contDiff x)
    rw [show (fun z => lam' (movePoint g z)) = lam from funext fun z => congrArg lam (hforth z)]
      at hc
    rw [hc.fderiv]
    refine ⟨by simp [movePoint], ?_⟩
    rw [ContinuousLinearMap.comp_apply, show ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (deriv g x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 1) =
        deriv g x.2 • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, smul_eq_mul]
  obtain ⟨hs₁, hs₂⟩ := hasWeakPartial_comp_vertical (φ := φ) (ψ := g) hφ.contDiff hg.contDiff
    hφ.deriv_pos hg.apply_invFun hg.invFun_apply isOpen_openStrip
    ((hasWeakPartial_cut_section hl' hlc' hls' (1, 0) ξ).mono openStrip_subset_strip)
    ((hasWeakPartial_cut_section hl' hlc' hls' (0, 1) ξ).mono openStrip_subset_strip)
  have key := hasWeakPartial_combination hs₁ hs₂ v
  change HasWeakPartial (movePoint g ⁻¹' openStrip) v _ _ at key
  rw [hpre] at key
  have hje : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict openStrip, ζ x =
      ((η (movePoint g x)).1, moveRatio h H g x • (η (movePoint g x)).2.1,
        (moveRatio h H g x * deriv g x.2) • (η (movePoint g x)).2.2) := by
    rw [restrict_openStrip]
    exact (restrict_strip_absolutelyContinuous _).ae_le hj
  have key' : HasWeakPartial openStrip v (cutValue lam ζ)
      (cutDeriv ({0, h} : Finset ℝ) lam v ζ) := by
    refine key.congr (hje.mono fun x hx => ?_) (hje.mono fun x hx => ?_)
    · simp only [cutValue, lam', hx]
      rw [show movePoint φ (x.1, g x.2) = x from hforth x]
      rfl
    · obtain ⟨d₁, d₂⟩ := hd x
      have hs : unscale ({0, h} : Finset ℝ) x * scale ({0, h} : Finset ℝ) x = 1 := by
        rw [mul_comm]
        exact (scale_spec _ _).2.2
      have hl0 : lam' (x.1, g x.2) = lam x := congrArg lam (hforth x)
      have hdv : fderiv ℝ lam x v =
          v.1 * fderiv ℝ lam x (1, 0) + v.2 * fderiv ℝ lam x (0, 1) := by
        conv_lhs => rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by
          ext <;> simp, map_add, map_smul, map_smul]
        simp
      simp only [cutDeriv, hx, hdv, d₁, d₂, moveRatio, movePoint, hl0, zero_smul, one_smul,
        add_zero, zero_add]
      simp only [η]
      match_scalars <;>
        first
        | ring1
        | linear_combination (-(v.1 * lam x * unscale ({0, H} : Finset ℝ) (x.1, g x.2))) * hs
        | linear_combination
            (-(v.2 * lam x * deriv g x.2 * unscale ({0, H} : Finset ℝ) (x.1, g x.2))) * hs
  intro w hw hwc hws
  rw [interior_strip_eq_openStrip, ← isOpen_openStrip.interior_eq] at hws
  obtain ⟨i₁, i₂, ei⟩ := key' w hw hwc hws
  rw [IntegrableOn, restrict_openStrip] at i₁ i₂
  rw [restrict_openStrip] at ei
  exact ⟨i₁, i₂, ei⟩

variable (hg hh hH)

/-- The moved section. -/
def moveSectionsMap : RectangleW d hH →L[ℝ] RectangleW d hh :=
  ((moveJets hg hh hH).comp (PuncturedSections d (isSpaced_pair hH) 4).subtypeL).codRestrict _
    (moveJets_mem (hg := hg) (hh := hh) (hH := hH))

/-- **A move as an isomorphism of the sections.** -/
def moveSections : RectangleW d hH ≃L[ℝ] RectangleW d hh :=
  ContinuousLinearEquiv.equivOfInverse (moveSectionsMap hg hh hH)
    (moveSectionsMap hg.inverse hH hh)
    (fun _ => Subtype.ext ((moveJets_comp (hg := hg.inverse) (hh := hH) (hH := hh) hg hH _).trans
      (moveJets_eq_self _ hg.apply_invFun _)))
    fun _ => Subtype.ext ((moveJets_comp (hg := hg) (hh := hh) (hH := hH) hg.inverse hh _).trans
      (moveJets_eq_self _ hg.invFun_apply _))

/-- **A move as an isomorphism of the right-hand sides.** -/
def moveFields : RectangleE d H ≃L[ℝ] RectangleE d h :=
  ContinuousLinearEquiv.equivOfInverse (moveTarget hg hh hH) (moveTarget hg.inverse hH hh)
    (fun η => (moveTarget_comp (hg := hg.inverse) (hh := hH) (hH := hh) hg hH η).trans
      (moveTarget_eq_self _ hg.apply_invFun η))
    fun η => (moveTarget_comp (hg := hg) (hh := hh) (hH := hH) hg.inverse hh η).trans
      (moveTarget_eq_self _ hg.invFun_apply η)

/-- The moved section as a class. -/
theorem coe_moveSections (ξ : RectangleW d hH) :
    (moveSections hg hh hH ξ : Lp (Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) =
      moveJets hg hh hH ξ :=
  rfl

/-- The moved right-hand side. -/
theorem coe_moveFields (η : RectangleE d H) : moveFields hg hh hH η = moveTarget hg hh hH η :=
  rfl

end FloerTheory.RectangleSigns

end
