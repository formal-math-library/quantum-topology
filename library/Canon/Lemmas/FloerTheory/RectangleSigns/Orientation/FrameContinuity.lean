/-
The isomorphisms of gauges along sections that vary continuously.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.FrameBounds
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.Setting
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedClassical

/-!
# Gauges along varying sections

A bounded field read along a section of class `C¹` with values in its ball changes frames of
sections by operators that are locally Lipschitz in the section for its norm: the scaled derivative
of the field along the section is affine in the stored jet of the section, and the first component
of a stored jet is bounded by the norm.

## Main results

* `FloerTheory.RectangleSigns.norm_gaugeSections_sub_le`,
  `FloerTheory.RectangleSigns.norm_gaugeFields_symm_sub_le`: the bounds at two sections.
* `FloerTheory.RectangleSigns.continuousOn_gauge`: the continuity.
-/

open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open scoped ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

/-- A class bounded pointwise by a combination of three classes is bounded by that of their
norms. -/
theorem norm_le_of_ae_le_three {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {E V : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V] {f : Lp E p μ}
    {u v w : Lp V p μ} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ a * ‖u x‖ + b * ‖v x‖ + c * ‖w x‖) :
    ‖f‖ ≤ a * ‖u‖ + b * ‖v‖ + c * ‖w‖ := by
  set N : Lp V p μ → Lp ℝ p μ := fun u => (Lp.memLp u).norm.toLp fun x => ‖u x‖
  have hN : ∀ u, ‖N u‖ = ‖u‖ := fun u => by
    rw [Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]
  have key : ‖f‖ ≤ ‖a • N u + b • N v + c • N w‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [h, Lp.coeFn_add (a • N u + b • N v) (c • N w),
      Lp.coeFn_add (a • N u) (b • N v), Lp.coeFn_smul a (N u), Lp.coeFn_smul b (N v),
      Lp.coeFn_smul c (N w), MemLp.coeFn_toLp (Lp.memLp u).norm,
      MemLp.coeFn_toLp (Lp.memLp v).norm, MemLp.coeFn_toLp (Lp.memLp w).norm]
      with x h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    refine h₀.trans ?_
    simp only [h₁, Pi.add_apply, h₂, h₃, h₄, h₅, Pi.smul_apply, N, h₆, h₇, h₈, smul_eq_mul]
    exact Real.le_norm_self _
  refine key.trans ((norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) ?_)) <;>
    rw [norm_smul, hN, Real.norm_eq_abs, abs_of_nonneg ‹_›]

/-- A family whose differences are bounded by those of a continuous one is continuous. -/
theorem continuousWithinAt_of_norm_le {Z V W : Type*} [TopologicalSpace Z] [NormedAddCommGroup V]
    [NormedAddCommGroup W] {F : Z → V} {ξ : Z → W} {s : Set Z} {z₀ : Z} {C : ℝ}
    (hξ : ContinuousWithinAt ξ s z₀) (hF : ∀ z ∈ s, ‖F z - F z₀‖ ≤ C * ‖ξ z - ξ z₀‖) :
    ContinuousWithinAt F s z₀ := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun z =>
    norm_nonneg _) (eventually_mem_nhdsWithin.mono hF) ?_)
  simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 hξ).const_mul C)

variable {d : ℕ} {h r L L' K : ℝ} {Q : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d}
  {hh : 1 / 5 ≤ h} {ξ ξ₀ : RectangleW d hh} {G G₀ : ℝ × ℝ → RealLinearMaps d}

/-- The first component of a stored jet is bounded by the norm. -/
theorem exists_norm_jet_fst_le (hh : 1 / 5 ≤ h) :
    ∃ K, 0 ≤ K ∧ ∀ η : RectangleW d hh, (∀ x, ‖Punctured.rep η x‖ ≤ K * ‖η‖) ∧
      ∀ᵐ x ∂puncturedMeasure ({0, h} : Finset ℝ),
        ‖((η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) x).1‖ ≤ K * ‖η‖ := by
  obtain ⟨K, hK, hle⟩ := Punctured.exists_norm_rep_le (d := d) (hC := isSpaced_pair hh) (p := 4)
    (by norm_num) (by norm_num)
  exact ⟨K, hK, fun η => ⟨hle η, (Punctured.rep_ae_eq η).mono fun x hx =>
    (congrArg norm hx).trans_le (hle η x)⟩⟩

/-- At almost every point the scaled derivative of a field along a section is the derivative of
the field at the stored jet. -/
theorem ae_scale_fderiv_eq (hQ : ContDiffOn ℝ ∞ Q (rectangleStrip h ×ˢ closedBall 0 r))
    (hf : ContDiffOn ℝ 1 (Punctured.rep ξ) openStrip) (hle : ∀ x, ‖Punctured.rep ξ x‖ ≤ r)
    (hG : ∀ x ∈ openStrip, G x = Q (x, Punctured.rep ξ x)) :
    ∀ᵐ x ∂puncturedMeasure ({0, h} : Finset ℝ),
      Punctured.scale ({0, h} : Finset ℝ) x • fderiv ℝ G x (1, 0) =
          fieldDeriv h r Q x (Punctured.rep ξ x) (1, 0)
            ((ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) x).2.1 ∧
        Punctured.scale ({0, h} : Finset ℝ) x • fderiv ℝ G x (0, 1) =
          fieldDeriv h r Q x (Punctured.rep ξ x) (0, 1)
            ((ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) x).2.2 := by
  filter_upwards [Punctured.jet_ae_eq_fderiv ξ hf,
    Punctured.ae_mem_interior ({0, h} : Finset ℝ)] with x hx hxi
  have hxo : x ∈ openStrip := Punctured.interior_strip_eq_openStrip ▸ hxi
  have hd := (hasFDerivAt_field hQ hxo hle ((hf.contDiffAt
    (isOpen_openStrip.mem_nhds hxo)).differentiableAt one_ne_zero)).congr_of_eventuallyEq
      (f₁ := G) (eventually_of_mem (isOpen_openStrip.mem_nhds hxo) hG)
  rw [hx, hd.fderiv]
  constructor <;> simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_id', id_eq, fieldDeriv] <;> rw [← map_smul, Prod.smul_mk]

/-- The scaled derivatives of a field along two sections. -/
theorem norm_fieldDeriv_sub_le (hQ : IsBoundedField h r Q L) {x : ℝ × ℝ} (hx : x ∈ openStrip)
    {w w₀ u u₀ : Fin d → ℂ} (hw : w ∈ closedBall (0 : Fin d → ℂ) r)
    (hw₀ : w₀ ∈ closedBall (0 : Fin d → ℂ) r) {e : ℝ × ℝ} (he : ‖e‖ ≤ 1) :
    ‖fieldDeriv h r Q x w e u - fieldDeriv h r Q x w₀ e u₀‖ ≤
      L * ‖w - w₀‖ * (1 + ‖u₀‖) + L * ‖u - u₀‖ := by
  have e₁ : fieldDeriv h r Q x w e u =
      fieldDeriv h r Q x w e u₀ + fieldDeriv h r Q x w 0 (u - u₀) := by
    simp only [fieldDeriv, ← map_add, smul_zero, Prod.mk_add_mk, add_zero, add_sub_cancel]
  rw [e₁, add_sub_right_comm]
  refine (norm_add_le _ _).trans (add_le_add ((hQ.deriv_lip x hx w hw w₀ hw₀ e u₀).trans
    (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hQ.nonneg (norm_nonneg _))))
    ((hQ.deriv x hx w hw 0 _).trans_eq (by rw [norm_zero, zero_add])))

/-- The actions on a stored jet `z` of a field at two values and stored jets. -/
theorem norm_gaugeJet_sub_le (hQ : IsBoundedField h r Q L) {x : ℝ × ℝ} (hx : x ∈ openStrip)
    {w w₀ : Fin d → ℂ} (hw : w ∈ closedBall (0 : Fin d → ℂ) r)
    (hw₀ : w₀ ∈ closedBall (0 : Fin d → ℂ) r) (z j j₀ : TR.Jet d) {a b : ℝ}
    (hd : ‖w - w₀‖ ≤ a) (hz : ‖z.1‖ ≤ b) :
    ‖CR.gaugeJet (Q (x, w)) (fieldDeriv h r Q x w (1, 0) j.2.1)
          (fieldDeriv h r Q x w (0, 1) j.2.2) z -
        CR.gaugeJet (Q (x, w₀)) (fieldDeriv h r Q x w₀ (1, 0) j₀.2.1)
          (fieldDeriv h r Q x w₀ (0, 1) j₀.2.2) z‖ ≤
      2 * (L * a) * ‖z‖ + L * a * b * ‖j₀‖ + L * b * ‖j - j₀‖ := by
  have hL := hQ.nonneg
  have ha : 0 ≤ a := (norm_nonneg _).trans hd
  have hb : 0 ≤ b := (norm_nonneg _).trans hz
  have hLa := mul_nonneg hL ha
  have hval : ∀ v, ‖v‖ ≤ ‖z‖ → ‖Q (x, w) v - Q (x, w₀) v‖ ≤ L * a * ‖z‖ := fun v hv => by
    rw [← sub_apply]
    exact ((Q (x, w) - Q (x, w₀)).le_opNorm v).trans (mul_le_mul
      ((hQ.lip x hx w hw w₀ hw₀).trans (mul_le_mul_of_nonneg_left hd hL)) hv (norm_nonneg _) hLa)
  have hder : ∀ (e : ℝ × ℝ) (u u₀ : Fin d → ℂ), ‖e‖ ≤ 1 → ‖u₀‖ ≤ ‖j₀‖ → ‖u - u₀‖ ≤ ‖j - j₀‖ →
      ‖fieldDeriv h r Q x w e u z.1 - fieldDeriv h r Q x w₀ e u₀ z.1‖ ≤
        L * a * ‖z‖ + L * a * b * ‖j₀‖ + L * b * ‖j - j₀‖ := by
    intro e u u₀ he hu₀ hu
    rw [← sub_apply]
    refine ((fieldDeriv h r Q x w e u - fieldDeriv h r Q x w₀ e u₀).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (norm_fieldDeriv_sub_le hQ hx hw hw₀ he)
        (norm_nonneg _)).trans ?_)
    rw [mul_add, mul_one, add_mul, add_mul]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · exact mul_le_mul (mul_le_mul_of_nonneg_left hd hL) (norm_fst_le z) (norm_nonneg _) hLa
    · rw [mul_right_comm _ ‖u₀‖]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hd hL) hz (norm_nonneg _) hLa) hu₀
        (norm_nonneg _) (mul_nonneg hLa hb)
    · rw [mul_right_comm L ‖u - u₀‖]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hz hL) hu (norm_nonneg _) (mul_nonneg hL hb)
  simp only [CR.gaugeJet_apply, Prod.mk_sub_mk, Prod.norm_mk, max_le_iff]
  refine ⟨(hval z.1 (norm_fst_le z)).trans ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hLa (norm_nonneg z), mul_nonneg (mul_nonneg hLa hb) (norm_nonneg j₀),
      mul_nonneg (mul_nonneg hL hb) (norm_nonneg (j - j₀))]
  · rw [add_sub_add_comm]
    refine (norm_add_le _ _).trans ((add_le_add
      (hval z.2.1 ((norm_fst_le z.2).trans (norm_snd_le z))) (hder (1, 0) j.2.1 j₀.2.1
        (by simp [Prod.norm_mk]) ((norm_fst_le _).trans (norm_snd_le _))
        ((norm_fst_le (j - j₀).2).trans (norm_snd_le _)))).trans ?_)
    linarith
  · rw [add_sub_add_comm]
    refine (norm_add_le _ _).trans ((add_le_add
      (hval z.2.2 ((norm_snd_le z.2).trans (norm_snd_le z))) (hder (0, 1) j.2.2 j₀.2.2
        (by simp [Prod.norm_mk]) ((norm_snd_le _).trans (norm_snd_le _))
        ((norm_snd_le (j - j₀).2).trans (norm_snd_le _)))).trans ?_)
    linarith

variable (hQ : IsBoundedField h r Q L) (hQs : ContDiffOn ℝ ∞ Q (rectangleStrip h ×ˢ closedBall 0 r))
  (hf : ContDiffOn ℝ 1 (Punctured.rep ξ) openStrip)
  (hf₀ : ContDiffOn ℝ 1 (Punctured.rep ξ₀) openStrip)
  (hle : ∀ x, ‖Punctured.rep ξ x‖ ≤ r) (hle₀ : ∀ x, ‖Punctured.rep ξ₀ x‖ ≤ r)
  (hI : IsInvertibleGauge h G) (hI₀ : IsInvertibleGauge h G₀)
  (hG : ∀ x ∈ openStrip, G x = Q (x, Punctured.rep ξ x))
  (hG₀ : ∀ x ∈ openStrip, G₀ x = Q (x, Punctured.rep ξ₀ x))
  (hK : 0 ≤ K) (hK' : ∀ η : RectangleW d hh, (∀ x, ‖Punctured.rep η x‖ ≤ K * ‖η‖) ∧
    ∀ᵐ x ∂puncturedMeasure ({0, h} : Finset ℝ),
      ‖((η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) x).1‖ ≤ K * ‖η‖)
include hf hf₀ hle hle₀ hK hK'

include hQ hQs hG hG₀ in
/-- **The isomorphisms of the sections along two sections.** -/
theorem norm_gaugeSections_sub_le :
    ‖(gaugeSections hh hI : RectangleW d hh →L[ℝ] RectangleW d hh) -
        (gaugeSections hh hI₀ : RectangleW d hh →L[ℝ] RectangleW d hh)‖ ≤
      L * K * (3 + K * ‖ξ₀‖) * ‖ξ - ξ₀‖ := by
  have hL := hQ.nonneg
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
  rw [sub_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe]
  show ‖((gaugeSections hh hI η - gaugeSections hh hI₀ η : RectangleW d hh) :
    Lp (TR.Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ)))‖ ≤ _
  rw [Submodule.coe_sub]
  set μ := puncturedMeasure ({0, h} : Finset ℝ)
  set J := fun ζ : RectangleW d hh => (ζ : Lp (TR.Jet d) 4 μ) with hJ
  set a := K * ‖ξ - ξ₀‖ with hadef
  have ha : 0 ≤ a := mul_nonneg hK (norm_nonneg _)
  have hLa : 0 ≤ L * a := mul_nonneg hL ha
  have hKη : 0 ≤ K * ‖η‖ := mul_nonneg hK (norm_nonneg _)
  refine (norm_le_of_ae_le_three (u := J η) (v := J ξ₀) (w := J (ξ - ξ₀))
    (a := 2 * (L * a)) (b := L * a * (K * ‖η‖)) (c := L * (K * ‖η‖))
    (mul_nonneg zero_le_two hLa) (mul_nonneg hLa hKη) (mul_nonneg hL hKη) ?_).trans_eq ?_
  · filter_upwards [Lp.coeFn_sub (J (gaugeSections hh hI η)) (J (gaugeSections hh hI₀ η)),
      coeFn_gaugeSections hh hI η, coeFn_gaugeSections hh hI₀ η,
      ae_scale_fderiv_eq hQs hf hle hG, ae_scale_fderiv_eq hQs hf₀ hle₀ hG₀, (hK' η).2,
      Lp.coeFn_sub (J ξ) (J ξ₀), Punctured.ae_mem_interior ({0, h} : Finset ℝ)]
      with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ hxi
    have hx : x ∈ openStrip := Punctured.interior_strip_eq_openStrip ▸ hxi
    rw [h₁, Pi.sub_apply, h₂, h₃,
      show J (ξ - ξ₀) x = J ξ x - J ξ₀ x from h₇]
    simp only [Punctured.gaugeField, h₄.1, h₄.2, h₅.1, h₅.2, hG x hx, hG₀ x hx]
    refine norm_gaugeJet_sub_le hQ hx (mem_closedBall_zero_iff.2 (hle x))
      (mem_closedBall_zero_iff.2 (hle₀ x)) _ _ _ ?_ h₆
    refine le_trans (le_of_eq ?_) ((hK' (ξ - ξ₀)).1 x)
    rw [map_sub, Pi.sub_apply]
  · simp only [hJ, Submodule.coe_norm, hadef]
    ring

omit hK hf hf₀ in
/-- **The inverse isomorphisms of the fields along two sections.** -/
theorem norm_gaugeFields_symm_sub_le
    (hQ' : IsBoundedField h r (fun q => Ring.inverse (Q q)) L')
    (hG : ∀ x ∈ openStrip, G x = Q (x, Punctured.rep ξ x))
    (hG₀ : ∀ x ∈ openStrip, G₀ x = Q (x, Punctured.rep ξ₀ x)) :
    ‖((gaugeFields hh hI).symm : RectangleE d h →L[ℝ] RectangleE d h) -
        ((gaugeFields hh hI₀).symm : RectangleE d h →L[ℝ] RectangleE d h)‖ ≤
      L' * (K * ‖ξ - ξ₀‖) := by
  have hb : 0 ≤ L' * (K * ‖ξ - ξ₀‖) :=
    mul_nonneg hQ'.nonneg ((norm_nonneg _).trans ((hK' (ξ - ξ₀)).1 (0, 0)))
  refine ContinuousLinearMap.opNorm_le_bound _ hb fun u => ?_
  rw [sub_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub ((gaugeFields hh hI).symm u) ((gaugeFields hh hI₀).symm u),
    coeFn_gaugeFields hh hI ((gaugeFields hh hI).symm u),
    coeFn_gaugeFields hh hI₀ ((gaugeFields hh hI₀).symm u),
    Punctured.ae_mem_interior ({0, h} : Finset ℝ)] with x h₁ h₂ h₃ hxi
  have hx : x ∈ openStrip := Punctured.interior_strip_eq_openStrip ▸ hxi
  rw [ContinuousLinearEquiv.apply_symm_apply] at h₂ h₃
  have inv : ∀ {N : RealLinearMaps d}, IsUnit N → ∀ w, Ring.inverse N (N w) = w := fun hN w =>
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ hN) w
  rw [h₁, Pi.sub_apply, ← inv (hI.isUnit x hx) (((gaugeFields hh hI).symm u) x),
    ← inv (hI₀.isUnit x hx) (((gaugeFields hh hI₀).symm u) x), ← h₂, ← h₃, ← sub_apply,
    hG x hx, hG₀ x hx]
  refine ((Ring.inverse (Q (x, Punctured.rep ξ x)) -
    Ring.inverse (Q (x, Punctured.rep ξ₀ x))).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine ((hQ'.lip x hx _ (mem_closedBall_zero_iff.2 (hle x)) _
    (mem_closedBall_zero_iff.2 (hle₀ x)))).trans (mul_le_mul_of_nonneg_left
      (le_trans (le_of_eq ?_) ((hK' (ξ - ξ₀)).1 x)) hQ'.nonneg)
  rw [map_sub, Pi.sub_apply]

omit hf hf₀ hle hle₀ hK hK' in
/-- **The continuity.** The isomorphisms of the gauges that a bounded field gives along a
continuous family of sections are norm continuous. -/
theorem continuousOn_gauge {Z : Type*} [TopologicalSpace Z] {s : Set Z}
    (hQ : IsBoundedField h r Q L) (hQ' : IsBoundedField h r (fun q => Ring.inverse (Q q)) L')
    (hQs : ContDiffOn ℝ ∞ Q (rectangleStrip h ×ˢ closedBall 0 r))
    {ξ : Z → RectangleW d hh} (hξ : ContinuousOn ξ s) {G : Z → ℝ × ℝ → RealLinearMaps d}
    (hI : ∀ z, IsInvertibleGauge h (G z))
    (hsm : ∀ z ∈ s, ContDiffOn ℝ 1 (Punctured.rep (ξ z)) openStrip ∧
      (∀ x, ‖Punctured.rep (ξ z) x‖ ≤ r) ∧
      ∀ x ∈ openStrip, G z x = Q (x, Punctured.rep (ξ z) x)) :
    ContinuousOn (fun z => (gaugeSections hh (hI z) : RectangleW d hh →L[ℝ] RectangleW d hh)) s ∧
      ContinuousOn
        (fun z => ((gaugeFields hh (hI z)).symm : RectangleE d h →L[ℝ] RectangleE d h)) s := by
  obtain ⟨K, hK, hK'⟩ := exists_norm_jet_fst_le (d := d) hh
  refine ⟨fun z₀ hz₀ => continuousWithinAt_of_norm_le
      (V := RectangleW d hh →L[ℝ] RectangleW d hh) (C := L * K * (3 + K * ‖ξ z₀‖)) (hξ z₀ hz₀) fun z hz => ?_,
    fun z₀ hz₀ => continuousWithinAt_of_norm_le (V := RectangleE d h →L[ℝ] RectangleE d h)
      (C := L' * K) (hξ z₀ hz₀) fun z hz => ?_⟩
  · exact norm_gaugeSections_sub_le hQ hQs (hsm z hz).1 (hsm z₀ hz₀).1 (hsm z hz).2.1
      (hsm z₀ hz₀).2.1 (hI z) (hI z₀) (hsm z hz).2.2 (hsm z₀ hz₀).2.2 hK hK'
  · exact (norm_gaugeFields_symm_sub_le (hsm z hz).2.1
      (hsm z₀ hz₀).2.1 (hI z) (hI z₀) hK' hQ' (hsm z hz).2.2 (hsm z₀ hz₀).2.2).trans_eq
        (mul_assoc _ _ _).symm

end FloerTheory.RectangleSigns

end
