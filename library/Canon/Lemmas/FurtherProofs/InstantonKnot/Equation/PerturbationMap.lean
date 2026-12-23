/-
Perturbations of the equation of anti-self-duality on one-forms of class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Embedded
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.SmoothJets
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Perturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Extension
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms

/-!
# Perturbations on forms of class `L²_1`

If the one-forms of class `L²_1` lie in `L⁴`, the variation `w ↦ P (A + w) - P A` of a perturbation
at a connection extends from smooth forms to a differentiable map with values in `L²`.  The
derivative is bounded in terms of values in `L²` and Lipschitz, with constants which only depend on
the majorant of the perturbation and the embedding in `L⁴`.

## Main definitions

* `FurtherProofs.InstantonKnot.Perturbation.jetMap P hA hC`: the extension.
* `FurtherProofs.InstantonKnot.Perturbation.jetDeriv P hA hC`: its derivative.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.hasFDerivAt_jetMap`: differentiability.
* `FurtherProofs.InstantonKnot.Perturbation.norm_jetDeriv_sub_le`: the Lipschitz constant.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold
open FurtherProofs.PropertyP (FormSpace)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {P : Perturbation F} {A a b : M → FormSpace}

section Pointwise

variable (hA : F.IsConnection A) (ha : F.IsConnection a) (x : M)

include hA ha

/-- The variation of a perturbation is bounded by the averages of the variation of the
connection. -/
theorem enorm_toFun_add_sub_le :
    ‖P.toFun (A + a) x - P.toFun A x‖ₑ ≤ P.majorant.toFun (fun y => ‖a y‖ₑ) x := by
  have h := P.enorm_mul_sub_le x hA (hA.add ha) QuaternionBundle.isSmooth_one
  have h1 : (WithLp.toLp 2 fun i => 1 * P.toFun (A + a) x i - P.toFun A x i * 1) =
      P.toFun (A + a) x - P.toFun A x := PiLp.ext fun i => by simp
  have h2 (y : M) : (WithLp.toLp 2 fun i => F.deriv i (fun _ => 1) y + A y i * 1 -
      1 * (A + a) y i) = -a y := PiLp.ext fun i => by simp [QuaternionBundle.deriv_one]
  simpa only [h1, h2, enorm_neg] using h

/-- **The derivative of the values of a perturbation**, where the averages of the variation of the
connection are finite. -/
theorem hasDerivAt_toFun (hx : P.majorant.toFun (fun y => ‖a y‖ₑ) x ≠ ⊤) :
    HasDerivAt (fun s : ℝ => P.toFun (A + s • a) x) (P.deriv A a x) 0 := by
  lift P.majorant.toFun (fun y => ‖a y‖ₑ) x to ℝ≥0 using hx with m hm
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine (Asymptotics.IsBigO.of_bound (m ^ 2) (.of_forall fun s => ?_)).trans_isLittleO
    (Asymptotics.isLittleO_pow_id one_lt_two)
  have h1 := P.enorm_sub_le x hA (ha.const_smul s)
  rw [show (fun y => ‖(s • a) y‖ₑ) = fun y => ‖s‖₊ * ‖a y‖ₑ from funext fun y => enorm_smul s _,
    congrFun (P.majorant.smul ‖s‖₊ ha.1.stronglyMeasurable.enorm) x, ← hm,
    P.deriv_smul _ hA ha] at h1
  have h2 : ‖P.toFun (A + s • a) x - P.toFun A x - s • P.deriv A a x‖ ≤ (‖s‖ * m) ^ 2 := by
    exact_mod_cast h1
  rw [zero_add, zero_smul, add_zero, norm_pow]
  exact h2.trans_eq (by ring)

/-- **Linear equations for the values of a perturbation** hold for its derivative. -/
theorem apply_deriv_eq_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (l : FormSpace →L[ℝ] W) (hl : ∀ B, F.IsConnection B → l (P.toFun B x) = 0)
    (hx : P.majorant.toFun (fun y => ‖a y‖ₑ) x ≠ ⊤) : l (P.deriv A a x) = 0 :=
  (l.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_toFun hA ha x hx)).unique
    ((hasDerivAt_const (0 : ℝ) (0 : W)).congr_of_eventuallyEq
      (.of_forall fun s => hl _ (hA.add (ha.const_smul s))))

/-- The derivative of a perturbation has imaginary values. -/
theorem re_deriv (hx : P.majorant.toFun (fun y => ‖a y‖ₑ) x ≠ ⊤) (i : Fin 4) :
    (P.deriv A a x i).re = 0 := by
  have h (p : ℍ[ℝ]) : innerSL ℝ (1 : ℍ[ℝ]) p = p.re := by simp [Quaternion.inner_def]
  exact (h _).symm.trans (apply_deriv_eq_zero hA ha x
    (innerSL ℝ 1 ∘L PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i)
    (fun B hB => (h _).trans (P.re_eq_zero x i hB)) hx)

end Pointwise

section Norms

variable (ha : F.forms.IsSmooth a) (hb : F.forms.IsSmooth b)

include ha in
theorem eLpNorm_majorant_le {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (P.majorant.toFun fun y => ‖a y‖ₑ) p T.volume ≤
      P.majorant.bound * eLpNorm a p T.volume :=
  (P.majorant.eLpNorm_le ha.stronglyMeasurable.enorm hp).trans_eq (by rw [eLpNorm_enorm])

include ha in
/-- The averages of a form of finite norm are finite almost everywhere. -/
theorem ae_majorant_ne_top (h : eLpNorm a 2 T.volume ≠ ⊤) :
    ∀ᵐ x ∂T.volume, P.majorant.toFun (fun y => ‖a y‖ₑ) x ≠ ⊤ := by
  have h1 := (eLpNorm_majorant_le (P := P) ha one_le_two).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top h.lt_top)
  have h2 := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top h1
  filter_upwards [ae_lt_top ((P.majorant.measurable ha.stronglyMeasurable.enorm).enorm.pow_const _)
    h2.ne] with x hx hx'
  simp [hx'] at hx

include ha hb in
private theorem eLpNorm_majorant_mul_le :
    eLpNorm (fun x => P.majorant.toFun (fun y => ‖a y‖ₑ) x *
      P.majorant.toFun (fun y => ‖b y‖ₑ) x) 2 T.volume ≤
      P.majorant.bound ^ 2 * (eLpNorm a 4 T.volume * eLpNorm b 4 T.volume) := by
  have h4 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  refine (PropertyP.eLpNorm_mul_le_two
    (P.majorant.measurable ha.stronglyMeasurable.enorm).aemeasurable
    (P.majorant.measurable hb.stronglyMeasurable.enorm).aemeasurable).trans
      ((mul_le_mul' (eLpNorm_majorant_le ha h4) (eLpNorm_majorant_le hb h4)).trans_eq ?_)
  ring

end Norms

section Extension

variable {C : ℝ≥0} {w w' v : M → ImaginaryForm 4} {J J' K : F.imaginaryForms.jets}

/-- A section with imaginary values as a one-form. -/
private def form (w : M → ImaginaryForm 4) (x : M) : FormSpace := toForm (w x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BorelSpace M] in
private theorem eLpNorm_form (p : ℝ≥0∞) (μ : Measure M) : eLpNorm (form w) p μ = eLpNorm w p μ :=
  eLpNorm_congr_norm_ae (ae_of_all _ fun _ => toForm.norm_map _)

private theorem isConnection_form (h : F.imaginaryForms.IsJet J.1 w) : F.IsConnection (form w) :=
  QuaternionBundle.isConnection_toForm h.isSmooth

private theorem eLpNorm_form_two (h : F.imaginaryForms.IsJet J.1 w) :
    eLpNorm (form w) 2 T.volume = ‖F.imaginaryForms.jetValue J‖ₑ := by
  rw [eLpNorm_form, Lp.enorm_def]
  exact eLpNorm_congr_ae h.fst_ae_eq.symm

private theorem eLpNorm_form_four_le (hC : F.imaginaryForms.IsEmbedded C)
    (h : F.imaginaryForms.IsJet J.1 w) : eLpNorm (form w) 4 T.volume ≤ C * ‖J‖ₑ := by
  rw [eLpNorm_form]
  exact (eLpNorm_congr_ae h.fst_ae_eq.symm).trans_le (hC J)

/-- The values of a term. -/
private def part (g : M → FormSpace) (x : M) : ImaginaryForm 4 := imaginaryPart (g x)

private theorem eLpNorm_part_le {g : M → FormSpace} {h : M → ℝ≥0∞} (hg : ∀ x, ‖g x‖ₑ ≤ h x) :
    eLpNorm (part g) 2 T.volume ≤ eLpNorm h 2 T.volume :=
  eLpNorm_mono_enorm fun x => (enorm_le_iff_norm_le.2 (norm_imaginaryPart_le _)).trans (hg x)

variable (hA : F.IsConnection A)

include hA

private theorem memLp_toFun (h : F.imaginaryForms.IsJet J.1 w) :
    MemLp (part (P.toFun (A + form w) - P.toFun A)) 2 T.volume := by
  have h1 := isConnection_form h
  refine ⟨(imaginaryPart.continuous.comp_stronglyMeasurable
    ((P.isSmooth (hA.add h1)).stronglyMeasurable.sub
      (P.isSmooth hA).stronglyMeasurable)).aestronglyMeasurable,
    (eLpNorm_part_le fun x => enorm_toFun_add_sub_le hA h1 x).trans_lt
      ((eLpNorm_majorant_le h1.1 one_le_two).trans_lt ?_)⟩
  rw [eLpNorm_form_two h]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top

private theorem eLpNorm_deriv_le (h : F.imaginaryForms.IsJet J.1 w)
    (hK : F.imaginaryForms.IsJet K.1 v) :
    eLpNorm (part (P.deriv (A + form w) (form v))) 2 T.volume ≤
      P.majorant.bound * ‖F.imaginaryForms.jetValue K‖ₑ := by
  have h1 := isConnection_form hK
  rw [← eLpNorm_form_two hK]
  exact (eLpNorm_part_le fun x => P.enorm_deriv_le x (hA.add (isConnection_form h)) h1).trans
    (eLpNorm_majorant_le h1.1 one_le_two)

private theorem memLp_deriv (h : F.imaginaryForms.IsJet J.1 w)
    (hK : F.imaginaryForms.IsJet K.1 v) :
    MemLp (part (P.deriv (A + form w) (form v))) 2 T.volume :=
  ⟨(imaginaryPart.continuous.comp_stronglyMeasurable (P.isSmooth_deriv
    (hA.add (isConnection_form h)) (isConnection_form hK)).stronglyMeasurable).aestronglyMeasurable,
    (eLpNorm_deriv_le hA h hK).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top)⟩

omit hA in
private theorem mul_eLpNorm_le (hC : F.imaginaryForms.IsEmbedded C)
    (h : F.imaginaryForms.IsJet J.1 w) (hK : F.imaginaryForms.IsJet K.1 v) {g : M → FormSpace}
    (hg : ∀ x, ‖g x‖ₑ ≤ P.majorant.toFun (fun y => ‖form w y‖ₑ) x *
      P.majorant.toFun (fun y => ‖form v y‖ₑ) x) :
    eLpNorm (part g) 2 T.volume ≤ ((P.majorant.bound * C) ^ 2 : ℝ≥0) * (‖J‖ₑ * ‖K‖ₑ) := by
  refine (eLpNorm_part_le hg).trans ((eLpNorm_majorant_mul_le (isConnection_form h).1
    (isConnection_form hK).1).trans ((mul_le_mul_right (mul_le_mul'
      (eLpNorm_form_four_le hC h) (eLpNorm_form_four_le hC hK)) _).trans_eq ?_))
  simp only [ENNReal.coe_mul, ENNReal.coe_pow]
  ring

private theorem norm_toFun_sub_le (hC : F.imaginaryForms.IsEmbedded C)
    (h : F.imaginaryForms.IsJet J.1 w) (hK : F.imaginaryForms.IsJet K.1 v)
    (hJK : F.imaginaryForms.IsJet (J + K).1 (w + v)) :
    ‖(memLp_toFun (P := P) hA hJK).toLp _ - (memLp_toFun (P := P) hA h).toLp _ -
      (memLp_deriv (P := P) hA h hK).toLp _‖ ≤ ((P.majorant.bound * C) ^ 2 : ℝ≥0) * ‖K‖ * ‖K‖ := by
  rw [← MemLp.toLp_sub, ← MemLp.toLp_sub]
  refine PropertyP.norm_toLp_le_mul _ ((congrArg (eLpNorm · 2 T.volume) ?_).trans_le
    (mul_eLpNorm_le (g := P.toFun (A + form w + form v) - P.toFun (A + form w) -
      P.deriv (A + form w) (form v)) hC hK hK fun x => ?_))
  · funext x
    simp only [part, Pi.sub_apply, ← map_sub]
    rw [show A + form (w + v) = A + form w + form v from (add_assoc _ _ _).symm]
    congr 2
    abel
  · exact (P.enorm_sub_le x (hA.add (isConnection_form h)) (isConnection_form hK)).trans_eq (sq _)

private theorem norm_deriv_sub_le (hC : F.imaginaryForms.IsEmbedded C)
    (h : F.imaginaryForms.IsJet J.1 w) (h' : F.imaginaryForms.IsJet J'.1 w')
    (hJ : F.imaginaryForms.IsJet (J + J').1 (w + w')) (hK : F.imaginaryForms.IsJet K.1 v) :
    ‖(memLp_deriv (P := P) hA hJ hK).toLp _ - (memLp_deriv (P := P) hA h hK).toLp _‖ ≤
      ((P.majorant.bound * C) ^ 2 : ℝ≥0) * ‖J'‖ * ‖K‖ := by
  rw [← MemLp.toLp_sub]
  refine PropertyP.norm_toLp_le_mul _ ((congrArg (eLpNorm · 2 T.volume) ?_).trans_le
    (mul_eLpNorm_le (g := P.deriv (A + form w + form w') (form v) - P.deriv (A + form w) (form v))
      hC h' hK fun x => ?_))
  · funext x
    simp only [part, Pi.sub_apply, ← map_sub]
    rw [show A + form (w + w') = A + form w + form w' from (add_assoc _ _ _).symm]
  · exact P.enorm_deriv_sub_le x (hA.add (isConnection_form h)) (isConnection_form hK)
      (isConnection_form h')

variable (P C) in
/-- The constant of a perturbation on `L²_1`, if `C` is that of the embedding in `L⁴`. -/
def jetBound : ℝ≥0 := P.majorant.bound + (P.majorant.bound * C) ^ 2

/-- The variation on smooth sections. -/
private def smoothMap (P : Perturbation F) (w : F.imaginaryForms.smoothSections) :
    Lp (ImaginaryForm 4) 2 T.volume :=
  (memLp_toFun (P := P) hA (MetricBundle.isJet_smoothJet w)).toLp _

private theorem toLp_deriv_add (h : F.imaginaryForms.IsJet J.1 w)
    (hK : F.imaginaryForms.IsJet K.1 v) (h' : F.imaginaryForms.IsJet J'.1 w')
    (hJ : F.imaginaryForms.IsJet (K + J').1 (v + w')) :
    (memLp_deriv (P := P) hA h hJ).toLp _ =
      (memLp_deriv (P := P) hA h hK).toLp _ + (memLp_deriv (P := P) hA h h').toLp _ := by
  rw [← MemLp.toLp_add]
  refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
  have h1 := congrFun (P.deriv_add (hA.add (isConnection_form h)) (isConnection_form hK)
    (isConnection_form h')) x
  exact (congrArg (imaginaryPart) h1).trans (map_add (imaginaryPart) _ _)

private theorem toLp_deriv_smul (h : F.imaginaryForms.IsJet J.1 w)
    (hK : F.imaginaryForms.IsJet K.1 v) (c : ℝ) (hJ : F.imaginaryForms.IsJet (c • K).1 (c • v)) :
    (memLp_deriv (P := P) hA h hJ).toLp _ = c • (memLp_deriv (P := P) hA h hK).toLp _ := by
  rw [← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
  have h1 := congrFun (P.deriv_smul c (hA.add (isConnection_form h)) (isConnection_form hK)) x
  exact (congrArg (imaginaryPart) h1).trans (map_smul (imaginaryPart) c _)

/-- The derivative of the variation on smooth sections. -/
private def smoothDeriv (P : Perturbation F) (w : F.imaginaryForms.smoothSections) :
    F.imaginaryForms.smoothSections →ₗ[ℝ] Lp (ImaginaryForm 4) 2 T.volume where
  toFun v := (memLp_deriv (P := P) hA (MetricBundle.isJet_smoothJet w)
    (MetricBundle.isJet_smoothJet v)).toLp _
  map_add' v v' := toLp_deriv_add hA (MetricBundle.isJet_smoothJet w)
    (MetricBundle.isJet_smoothJet v) (MetricBundle.isJet_smoothJet v')
    ((MetricBundle.isJet_smoothJet v).add (MetricBundle.isJet_smoothJet v'))
  map_smul' c v := toLp_deriv_smul hA (MetricBundle.isJet_smoothJet w)
    (MetricBundle.isJet_smoothJet v) c ((MetricBundle.isJet_smoothJet v).smul c)

private theorem norm_toLp_deriv_le (h : F.imaginaryForms.IsJet J.1 w)
    (hK : F.imaginaryForms.IsJet K.1 v) :
    ‖(memLp_deriv (P := P) hA h hK).toLp _‖ ≤
      P.majorant.bound * ‖F.imaginaryForms.jetValue K‖ := by
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top enorm_ne_top)
    (eLpNorm_deriv_le (P := P) hA h hK)
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_enorm] at h1
  exact (Lp.norm_toLp _ _).trans_le h1

private theorem norm_smoothDeriv_le (w v : F.imaginaryForms.smoothSections) :
    ‖smoothDeriv hA P w v‖ ≤ P.jetBound C * ‖F.imaginaryForms.smoothJet v‖ :=
  (norm_toLp_deriv_le hA (MetricBundle.isJet_smoothJet w) (MetricBundle.isJet_smoothJet v)).trans
    (mul_le_mul (NNReal.coe_le_coe.2 (le_add_of_nonneg_right zero_le))
      (MetricBundle.norm_jetValue_le _) (norm_nonneg _) (NNReal.coe_nonneg _))

omit hA in
private theorem isJet_add (w v : F.imaginaryForms.smoothSections) : F.imaginaryForms.IsJet
    (F.imaginaryForms.smoothJet w + F.imaginaryForms.smoothJet v).1 (w.1 + v.1) :=
  (MetricBundle.isJet_smoothJet w).add (MetricBundle.isJet_smoothJet v)

omit hA in
private theorem le_jetBound : ((P.majorant.bound * C) ^ 2 : ℝ≥0) ≤ (P.jetBound C : ℝ) :=
  NNReal.coe_le_coe.2 (le_add_of_nonneg_left zero_le)

private theorem norm_smoothMap_sub_le (hC : F.imaginaryForms.IsEmbedded C)
    (w v : F.imaginaryForms.smoothSections) :
    ‖smoothMap hA P (w + v) - smoothMap hA P w - smoothDeriv hA P w v‖ ≤
      P.jetBound C * ‖F.imaginaryForms.smoothJet v‖ ^ 2 := by
  have h := norm_toFun_sub_le (P := P) hA hC (MetricBundle.isJet_smoothJet w)
    (MetricBundle.isJet_smoothJet v) (isJet_add w v)
  refine h.trans ((mul_assoc _ _ _).trans_le ?_)
  exact (mul_le_mul_of_nonneg_right le_jetBound (mul_self_nonneg _)).trans_eq
    (congrArg _ (sq _).symm)

private theorem norm_smoothDeriv_sub_le (hC : F.imaginaryForms.IsEmbedded C)
    (w w' v : F.imaginaryForms.smoothSections) :
    ‖smoothDeriv hA P (w + w') v - smoothDeriv hA P w v‖ ≤
      P.jetBound C * ‖F.imaginaryForms.smoothJet w'‖ * ‖F.imaginaryForms.smoothJet v‖ :=
  (norm_deriv_sub_le (P := P) hA hC (MetricBundle.isJet_smoothJet w)
    (MetricBundle.isJet_smoothJet w') (isJet_add w w') (MetricBundle.isJet_smoothJet v)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le_jetBound (norm_nonneg _))
        (norm_nonneg _))

private theorem exists_jetMap (hC : F.imaginaryForms.IsEmbedded C) :
    ∃ (R : F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume)
      (R' : F.imaginaryForms.jets →
        F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume),
      (∀ w, R (F.imaginaryForms.smoothJet w) = smoothMap hA P w) ∧
      (∀ w v, R' (F.imaginaryForms.smoothJet w) (F.imaginaryForms.smoothJet v) =
        smoothDeriv hA P w v) ∧
      (∀ J, HasFDerivAt R (R' J) J) ∧ (∀ J, ‖R' J‖ ≤ P.jetBound C) ∧
      (∀ J K, ‖R (J + K) - R J - R' J K‖ ≤ P.jetBound C * ‖K‖ ^ 2) ∧
      ∀ J J', ‖R' J - R' J'‖ ≤ P.jetBound C * ‖J - J'‖ :=
  PropertyP.exists_differentiable_extension F.imaginaryForms.denseRange_smoothJet
    (NNReal.coe_nonneg _) (norm_smoothDeriv_le hA) (norm_smoothMap_sub_le hA hC)
    (norm_smoothDeriv_sub_le hA hC)

variable (hC : F.imaginaryForms.IsEmbedded C)

variable (P) in
/-- **A perturbation on forms of class `L²_1`**: the extension of `w ↦ P (A + w) - P A`. -/
def jetMap : F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume :=
  (exists_jetMap (P := P) hA hC).choose

variable (P) in
/-- The derivative of a perturbation on forms of class `L²_1`. -/
def jetDeriv : F.imaginaryForms.jets →
    F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume :=
  (exists_jetMap (P := P) hA hC).choose_spec.choose

omit hA in
private theorem eq_smoothJet (h : F.imaginaryForms.IsJet J.1 w) :
    J = F.imaginaryForms.smoothJet ⟨w, J, h⟩ :=
  Subtype.ext (h.eq (MetricBundle.isJet_smoothJet ⟨w, J, h⟩))

/-- The values at smooth forms. -/
theorem toForm_jetMap (h : F.imaginaryForms.IsJet J.1 w) : ∀ᵐ x ∂T.volume,
    toForm (P.jetMap hA hC J x) = P.toFun (A + fun y => toForm (w y)) x - P.toFun A x := by
  have h1 : P.jetMap hA hC J = (memLp_toFun (P := P) hA h).toLp _ :=
    (congrArg _ (eq_smoothJet h)).trans
      ((exists_jetMap (P := P) hA hC).choose_spec.choose_spec.1 ⟨w, J, h⟩)
  rw [h1]
  filter_upwards [(memLp_toFun (P := P) hA h).coeFn_toLp] with x hx
  rw [hx]
  refine toForm_imaginaryPart fun i => ?_
  rw [Pi.sub_apply, PiLp.sub_apply, Quaternion.re_sub,
    P.re_eq_zero x i (hA.add (isConnection_form h)), P.re_eq_zero x i hA, sub_zero]

/-- The derivative at smooth forms. -/
theorem toForm_jetDeriv (h : F.imaginaryForms.IsJet J.1 w) (hK : F.imaginaryForms.IsJet K.1 v) :
    ∀ᵐ x ∂T.volume, toForm (P.jetDeriv hA hC J K x) =
      P.deriv (A + fun y => toForm (w y)) (fun y => toForm (v y)) x := by
  have h1 : P.jetDeriv hA hC J K = (memLp_deriv (P := P) hA h hK).toLp _ :=
    (congrArg₂ (fun J K => P.jetDeriv hA hC J K) (eq_smoothJet h) (eq_smoothJet hK)).trans
      ((exists_jetMap (P := P) hA hC).choose_spec.choose_spec.2.1 ⟨w, J, h⟩ ⟨v, K, hK⟩)
  have h2 : eLpNorm (form v) 2 T.volume ≠ ⊤ := by
    rw [eLpNorm_form_two hK]
    exact enorm_ne_top
  rw [h1]
  filter_upwards [(memLp_deriv (P := P) hA h hK).coeFn_toLp,
    ae_majorant_ne_top (P := P) (isConnection_form hK).1 h2] with x hx hx'
  rw [hx]
  exact toForm_imaginaryPart (re_deriv (hA.add (isConnection_form h)) (isConnection_form hK) x hx')

/-- **Perturbations are differentiable on forms of class `L²_1`.** -/
theorem hasFDerivAt_jetMap (J : F.imaginaryForms.jets) :
    HasFDerivAt (P.jetMap hA hC) (P.jetDeriv hA hC J) J :=
  (exists_jetMap (P := P) hA hC).choose_spec.choose_spec.2.2.1 J

/-- The derivative is Lipschitz. -/
theorem norm_jetDeriv_sub_le (J J' : F.imaginaryForms.jets) :
    ‖P.jetDeriv hA hC J - P.jetDeriv hA hC J'‖ ≤ P.jetBound C * ‖J - J'‖ :=
  (exists_jetMap (P := P) hA hC).choose_spec.choose_spec.2.2.2.2.2 J J'

/-- The derivative has order zero: it is bounded in terms of values in `L²`. -/
theorem norm_jetDeriv_apply_le (J K : F.imaginaryForms.jets) :
    ‖P.jetDeriv hA hC J K‖ ≤ P.majorant.bound * ‖F.imaginaryForms.jetValue K‖ := by
  have hc : Continuous (P.jetDeriv hA hC) := (LipschitzWith.of_dist_le_mul (K := P.jetBound C)
    fun J J' => by simpa only [dist_eq_norm] using norm_jetDeriv_sub_le hA hC J J').continuous
  refine F.imaginaryForms.denseRange_smoothJet.induction_on₂
    (p := fun J K => ‖P.jetDeriv hA hC J K‖ ≤ P.majorant.bound * ‖F.imaginaryForms.jetValue K‖)
    (isClosed_le ?_ ?_) (fun w v => ?_) J K
  · exact ((hc.comp continuous_fst).clm_apply continuous_snd).norm
  · exact (F.imaginaryForms.jetValue.continuous.comp continuous_snd).norm.const_mul _
  · rw [show P.jetDeriv hA hC _ _ = _ from
      (exists_jetMap (P := P) hA hC).choose_spec.choose_spec.2.1 w v]
    exact norm_toLp_deriv_le hA (MetricBundle.isJet_smoothJet w) (MetricBundle.isJet_smoothJet v)

end Extension

end FurtherProofs.InstantonKnot.Perturbation
