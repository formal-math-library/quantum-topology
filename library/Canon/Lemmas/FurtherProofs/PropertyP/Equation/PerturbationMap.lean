/-
Perturbations of the equation of anti-self-duality on forms of class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Extension
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms

/-!
# Perturbations on forms of class `L²_1`

If the values of twisted forms of class `L²_1` lie in `L⁴`, the variation `w ↦ P (A + w) - P A` of
a perturbation at a smooth connection extends from smooth forms to a differentiable map with values
in `L²`.  The derivative is bounded in terms of values in `L²` and Lipschitz, with constants which
only depend on the majorant of the perturbation and the embedding in `L⁴`.

## Main definitions

* `FurtherProofs.PropertyP.perturbationMap P hA hC ht hd`: the extension.
* `FurtherProofs.PropertyP.perturbationDeriv P hA hC ht hd`: its derivative.

## Main results

* `FurtherProofs.PropertyP.hasFDerivAt_perturbationMap`: differentiability.
* `FurtherProofs.PropertyP.norm_perturbationDeriv_sub_le`: the Lipschitz constant.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The derivative of a curve in a closed subspace lies in it. -/
private theorem mem_of_norm_sub_smul_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Y : Submodule ℝ F} (hY : IsClosed (Y : Set F)) {y : F} {b : ℝ}
    (h : ∀ t : ℝ, 0 < t → ∃ z ∈ Y, ‖z - t • y‖ ≤ b * t ^ 2) : y ∈ Y := by
  refine hY.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  set t := ε / (|b| + 1)
  have ht : 0 < t := by positivity
  obtain ⟨z, hz, hzt⟩ := h t ht
  refine ⟨t⁻¹ • z, Y.smul_mem _ hz, ?_⟩
  have h1 : y - t⁻¹ • z = -(t⁻¹ • (z - t • y)) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, neg_sub]
  rw [dist_eq_norm, h1, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg ht.le]
  calc t⁻¹ * ‖z - t • y‖ ≤ t⁻¹ * (|b| * t ^ 2) := by
        have := le_abs_self b
        gcongr
        exact hzt.trans (by gcongr)
    _ = |b| * t := by field_simp
    _ < (|b| + 1) * t := by linarith
    _ = ε := mul_div_cancel₀ ε (by positivity)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {P : Perturbation (I := I) e q} {A : Fin 4 → M → ℍ[ℝ]} {w w' v : M → FormSpace}

section Pointwise

variable (P A) in
/-- The variation of the perturbation at `A`. -/
def variation (w : M → FormSpace) : M → FormSpace :=
  selfDualForm (P.toFun (A + components w) - P.toFun A)

variable (P A) in
/-- The derivative of the variation at `w` in the direction `v`. -/
def variationDeriv (w v : M → FormSpace) : M → FormSpace :=
  selfDualForm (P.deriv (A + components w) (components v))

variable (hA : IsConnection I q A) (hw : IsConnection I q (components w))
  (hw' : IsConnection I q (components w')) (hv : IsConnection I q (components v)) (x : M)

include hA hw

theorem enorm_variation_le (ht : IsTwist e q) :
    ‖variation P A w x‖ₑ ≤ P.majorant.toFun (formSize (components w)) x := by
  refine (enorm_selfDualForm_le _ _).trans ?_
  have h0 : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun _ : M => (1 : ℍ[ℝ]) := contMDiff_const
  have h1 : IsTwisted q fun _ : M => (1 : ℍ[ℝ]) := fun g x => by simp [ht.ne_zero g]
  have h2 := P.formSize_mul_sub_le x hA (hA.add hw) h0 h1
  have h3 : (formSize fun i y => frameDeriv e i (fun _ : M => (1 : ℍ[ℝ])) y + A i y * 1 -
      1 * (A + components w) i y) = formSize (components w) := by
    funext y
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [frameDeriv_fun_const]
  rw [h3] at h2
  simpa [formSize] using h2

include hv

theorem enorm_variationDeriv_le :
    ‖variationDeriv P A w v x‖ₑ ≤ P.majorant.toFun (formSize (components v)) x :=
  (enorm_selfDualForm_le _ _).trans (P.formSize_deriv_le x (hA.add hw) hv)

theorem enorm_variation_add_sub_le :
    ‖(variation P A (w + v) - variation P A w - variationDeriv P A w v) x‖ₑ ≤
      P.majorant.toFun (formSize (components v)) x *
        P.majorant.toFun (formSize (components v)) x := by
  have h : (variation P A (w + v) - variation P A w - variationDeriv P A w v) x =
      selfDualForm (P.toFun (A + components w + components v) - P.toFun (A + components w) -
          P.deriv (A + components w) (components v)) x := by
    simp only [variation, variationDeriv, Pi.sub_apply, selfDualForm_sub, components_add, add_assoc]
    abel
  rw [h, ← sq]
  exact (enorm_selfDualForm_le _ _).trans (P.formSize_sub_le x (hA.add hw) hv)

include hw'

theorem enorm_variationDeriv_add_sub_le :
    ‖(variationDeriv P A (w + w') v - variationDeriv P A w v) x‖ₑ ≤
      P.majorant.toFun (formSize (components w')) x *
        P.majorant.toFun (formSize (components v)) x := by
  have h : (variationDeriv P A (w + w') v - variationDeriv P A w v) x =
      selfDualForm (P.deriv (A + components w + components w') (components v) -
        P.deriv (A + components w) (components v)) x := by
    simp only [variationDeriv, Pi.sub_apply, selfDualForm_sub, components_add, add_assoc]
  rw [h]
  exact (enorm_selfDualForm_le _ _).trans (P.formSize_deriv_sub_le x (hA.add hw) hv hw')

end Pointwise

section Norms

variable {a b : M → FormSpace}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M] in
private theorem measurable_formSize (ha : Continuous a) : Measurable (formSize (components a)) :=
  Finset.measurable_fun_sum _ fun i _ =>
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).continuous.comp ha).enorm.measurable

private theorem eLpNorm_majorant_le (ha : Continuous a) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (P.majorant.toFun (formSize (components a))) p (frameVolume e) ≤
      4 * P.majorant.bound * eLpNorm a p (frameVolume e) := by
  refine (P.majorant.eLpNorm_le (measurable_formSize ha) hp).trans
    ((mul_le_mul_right (eLpNorm_formSize_le a p _) _).trans_eq ?_)
  ring

private theorem eLpNorm_majorant_mul_le (ha : Continuous a) (hb : Continuous b) :
    eLpNorm (fun x => P.majorant.toFun (formSize (components a)) x *
      P.majorant.toFun (formSize (components b)) x) 2 (frameVolume e) ≤
      (4 * P.majorant.bound) ^ 2 *
        (eLpNorm a 4 (frameVolume e) * eLpNorm b 4 (frameVolume e)) := by
  have h4 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  refine (eLpNorm_mul_le_two (P.majorant.measurable (measurable_formSize ha)).aemeasurable
    (P.majorant.measurable (measurable_formSize hb)).aemeasurable).trans
      ((mul_le_mul' (eLpNorm_majorant_le ha h4) (eLpNorm_majorant_le hb h4)).trans_eq ?_)
  ring

end Norms

section Smooth

variable [BoundarylessManifold I M] {he : IsLocalFrameOn I E ∞ e univ} {C : ℝ≥0}
  {J J' K : TwistedJets (twistForm q) imaginaryForms he}
  (hA : IsConnection I q A)

omit [BoundarylessManifold I M] in
include hA in
private theorem continuous_variation (h : IsConnection I q (components w)) :
    Continuous (variation P A w) :=
  continuous_selfDualForm fun i =>
    (P.contMDiff i (hA.add h)).continuous.sub (P.contMDiff i hA).continuous

omit [BoundarylessManifold I M] in
include hA in
private theorem continuous_variationDeriv (h : IsConnection I q (components w))
    (hv : IsConnection I q (components v)) : Continuous (variationDeriv P A w v) :=
  continuous_selfDualForm fun i => (P.contMDiff_deriv i (hA.add h) hv).continuous

private theorem eLpNorm_lt_top (h : IsSmoothJet J w) : eLpNorm w 2 (frameVolume e) < ⊤ := by
  refine (eLpNorm_congr_ae ?_).trans_lt
    ((ContinuousLinearMap.fst ℝ FormSpace (Fin 4 → FormSpace)).comp_memLp' (Lp.memLp J.1.1)).2
  filter_upwards [h.ae_eq] with x hx
  simp [hx]

include hA in
private theorem memLp_variation (ht : IsTwist e q) (h : IsSmoothJet J w) :
    MemLp (variation P A w) 2 (frameVolume e) := by
  have h1 : eLpNorm (variation P A w) 2 (frameVolume e) ≤
      eLpNorm (P.majorant.toFun (formSize (components w))) 2 (frameVolume e) :=
    eLpNorm_mono_enorm fun x => enorm_variation_le hA h.isConnection x ht
  have h2 := eLpNorm_majorant_le (P := P) h.contMDiff.continuous one_le_two
  exact ⟨(continuous_variation hA h.isConnection).aestronglyMeasurable,
    (h1.trans h2).trans_lt (ENNReal.mul_lt_top (by finiteness) (eLpNorm_lt_top h))⟩

include hA in
private theorem eLpNorm_variationDeriv_le (h : IsSmoothJet J w) (hK : IsSmoothJet K v) :
    eLpNorm (variationDeriv P A w v) 2 (frameVolume e) ≤
      4 * P.majorant.bound * eLpNorm v 2 (frameVolume e) := by
  have h1 : eLpNorm (variationDeriv P A w v) 2 (frameVolume e) ≤
      eLpNorm (P.majorant.toFun (formSize (components v))) 2 (frameVolume e) :=
    eLpNorm_mono_enorm fun x => enorm_variationDeriv_le hA h.isConnection hK.isConnection x
  exact h1.trans (eLpNorm_majorant_le (P := P) hK.contMDiff.continuous one_le_two)

include hA in
private theorem memLp_variationDeriv (h : IsSmoothJet J w) (hK : IsSmoothJet K v) :
    MemLp (variationDeriv P A w v) 2 (frameVolume e) :=
  ⟨(continuous_variationDeriv hA h.isConnection hK.isConnection).aestronglyMeasurable,
    (eLpNorm_variationDeriv_le hA h hK).trans_lt
      (ENNReal.mul_lt_top (by finiteness) (eLpNorm_lt_top hK))⟩

variable (hC : IsEmbedded he q C)

include hC in
private theorem mul_eLpNorm_le (h : IsSmoothJet J w) (hK : IsSmoothJet K v) :
    (4 * P.majorant.bound) ^ 2 *
        (eLpNorm w 4 (frameVolume e) * eLpNorm v 4 (frameVolume e)) ≤
      ((4 * P.majorant.bound * C) ^ 2 : ℝ≥0) * (‖J‖ₑ * ‖K‖ₑ) := by
  refine (mul_le_mul_right (mul_le_mul' (h.eLpNorm_le hC) (hK.eLpNorm_le hC)) _).trans_eq ?_
  simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
  ring

include hA hC in
private theorem norm_variation_sub_le (ht : IsTwist e q) (h : IsSmoothJet J w)
    (hK : IsSmoothJet K v) :
    ‖(memLp_variation (P := P) hA ht (h.add hK)).toLp _ -
      (memLp_variation (P := P) hA ht h).toLp _ -
        (memLp_variationDeriv (P := P) hA h hK).toLp _‖ ≤
      ((4 * P.majorant.bound * C) ^ 2 : ℝ≥0) * ‖K‖ * ‖K‖ := by
  have hm := (memLp_variation (P := P) hA ht (h.add hK)).sub (memLp_variation (P := P) hA ht h)
  have hm' := memLp_variationDeriv (P := P) hA h hK
  have h1 : eLpNorm (variation P A (w + v) - variation P A w - variationDeriv P A w v) 2
      (frameVolume e) ≤ eLpNorm (fun x => P.majorant.toFun (formSize (components v)) x *
        P.majorant.toFun (formSize (components v)) x) 2 (frameVolume e) :=
    eLpNorm_mono_enorm fun x => enorm_variation_add_sub_le hA h.isConnection hK.isConnection x
  have h2 := eLpNorm_majorant_mul_le (P := P) hK.contMDiff.continuous hK.contMDiff.continuous
  have h3 := norm_toLp_le_mul (hm.sub hm') (h1.trans (h2.trans (mul_eLpNorm_le hC hK hK)))
  rwa [MemLp.toLp_sub hm hm', MemLp.toLp_sub] at h3

include hA hC in
private theorem norm_variationDeriv_sub_le (h : IsSmoothJet J w) (h' : IsSmoothJet J' w')
    (hK : IsSmoothJet K v) :
    ‖(memLp_variationDeriv (P := P) hA (h.add h') hK).toLp _ -
        (memLp_variationDeriv (P := P) hA h hK).toLp _‖ ≤
      ((4 * P.majorant.bound * C) ^ 2 : ℝ≥0) * ‖J'‖ * ‖K‖ := by
  have hm := memLp_variationDeriv (P := P) hA (h.add h') hK
  have hm' := memLp_variationDeriv (P := P) hA h hK
  have h1 : eLpNorm (variationDeriv P A (w + w') v - variationDeriv P A w v) 2
      (frameVolume e) ≤ eLpNorm (fun x => P.majorant.toFun (formSize (components w')) x *
        P.majorant.toFun (formSize (components v)) x) 2 (frameVolume e) :=
    eLpNorm_mono_enorm fun x =>
      enorm_variationDeriv_add_sub_le hA h.isConnection h'.isConnection hK.isConnection x
  have h2 := eLpNorm_majorant_mul_le (P := P) h'.contMDiff.continuous hK.contMDiff.continuous
  have h3 := norm_toLp_le_mul (hm.sub hm') (h1.trans (h2.trans (mul_eLpNorm_le hC h' hK)))
  rwa [MemLp.toLp_sub hm hm'] at h3

include hA in
private theorem toLp_variation_mem (ht : IsTwist e q) (h : IsSmoothJet J w) :
    (memLp_variation (P := P) hA ht h).toLp _ ∈
      twistedLp (twistForm q) imaginaryForms 2 (frameVolume e) := by
  refine ⟨_, MemLp.coeFn_toLp _, fun x => mem_imaginaryForms.2 fun i => ?_, fun g x => ?_⟩
  · refine Fin.cases rfl (fun i => ?_) i
    have h1 := P.re_eq_zero i x (hA.add h.isConnection)
    have h2 := P.re_eq_zero i x hA
    show (P.toFun _ i x - P.toFun A i x).re = 0
    rw [Quaternion.re_sub, h1, h2, sub_zero]
  · ext i : 1
    refine Fin.cases (by simp [variation, selfDualForm]) (fun i => ?_) i
    exact (P.isTwisted i (hA.add h.isConnection)).sub (P.isTwisted i hA) g x

include hA in
private theorem toLp_variationDeriv_smul (h : IsSmoothJet J w) (hK : IsSmoothJet K v) (c : ℝ) :
    (memLp_variationDeriv (P := P) hA h (hK.smul c)).toLp _ =
      c • (memLp_variationDeriv (P := P) hA h hK).toLp _ := by
  rw [← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
  rw [variationDeriv, components_smul, P.deriv_smul c (hA.add h.isConnection) hK.isConnection,
    selfDualForm_smul]
  rfl

include hA in
private theorem toLp_variationDeriv_add (h : IsSmoothJet J w) (hK : IsSmoothJet K v)
    {K' : TwistedJets (twistForm q) imaginaryForms he} {v' : M → FormSpace}
    (hK' : IsSmoothJet K' v') :
    (memLp_variationDeriv (P := P) hA h (hK.add hK')).toLp _ =
      (memLp_variationDeriv (P := P) hA h hK).toLp _ +
        (memLp_variationDeriv (P := P) hA h hK').toLp _ := by
  rw [← MemLp.toLp_add]
  refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
  rw [variationDeriv, components_add, P.deriv_add (hA.add h.isConnection) hK.isConnection
    hK'.isConnection, selfDualForm_add]
  rfl

include hA hC in
private theorem toLp_variationDeriv_mem (ht : IsTwist e q) (h : IsSmoothJet J w)
    (hK : IsSmoothJet K v) : (memLp_variationDeriv (P := P) hA h hK).toLp _ ∈
      twistedLp (twistForm q) imaginaryForms 2 (frameVolume e) := by
  have hcl : IsClosed (twistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :
      Set (Lp FormSpace 2 (frameVolume e))) :=
    isClosed_twistedLp (Submodule.closed_of_finiteDimensional imaginaryForms)
  refine mem_of_norm_sub_smul_le
    (b := ((4 * P.majorant.bound * C) ^ 2 : ℝ≥0) * ‖K‖ ^ 2) hcl fun t ht0 => ?_
  refine ⟨_, Submodule.sub_mem _ (toLp_variation_mem (P := P) hA ht (h.add (hK.smul t)))
    (toLp_variation_mem (P := P) hA ht h), ?_⟩
  have h1 := norm_variation_sub_le (P := P) hA hC ht h (hK.smul t)
  rw [toLp_variationDeriv_smul hA h hK, norm_smul, Real.norm_of_nonneg ht0.le] at h1
  exact h1.trans_eq (by ring)

variable (P) in
/-- The constant of a perturbation on `L²_1`, if `C` is that of the embedding in `L⁴`. -/
def perturbationBound (C : ℝ≥0) : ℝ≥0 :=
  4 * P.majorant.bound + (4 * P.majorant.bound * C) ^ 2

include hA hC in
private theorem exists_perturbationMap (ht : IsTwist e q)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) :
    ∃ (R : TwistedJets (twistForm q) imaginaryForms he →
          TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e))
        (R' : TwistedJets (twistForm q) imaginaryForms he →
          TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
            TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)),
      (∀ J w, IsSmoothJet J w → (R J).1 =ᵐ[frameVolume e] variation P A w) ∧
      (∀ J w K v, IsSmoothJet J w → IsSmoothJet K v →
        (R' J K).1 =ᵐ[frameVolume e] variationDeriv P A w v) ∧
      (∀ J, HasFDerivAt R (R' J) J) ∧
      (∀ J J', ‖R' J - R' J'‖ ≤ perturbationBound P C * ‖J - J'‖) ∧
      ∀ J K, ‖R' J K‖ ≤ 4 * P.majorant.bound * ‖SeibergWitten.jetValue he FormSpace K.1‖ := by
  have hw := isSmoothJet_smoothJet (r := twistForm q) (V₀ := imaginaryForms) (he := he)
  set f : ↥(smoothTwisted (twistForm q) imaginaryForms he) →
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) := fun w =>
    ⟨(memLp_variation (P := P) hA ht (hw w)).toLp _, toLp_variation_mem hA ht (hw w)⟩
  set f' : ↥(smoothTwisted (twistForm q) imaginaryForms he) →
      ↥(smoothTwisted (twistForm q) imaginaryForms he) →ₗ[ℝ]
        TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) := fun w =>
    { toFun := fun v => ⟨(memLp_variationDeriv (P := P) hA (hw w) (hw v)).toLp _,
        toLp_variationDeriv_mem hA hC ht (hw w) (hw v)⟩
      map_add' := fun v v' => Subtype.ext (toLp_variationDeriv_add hA (hw w) (hw v) (hw v'))
      map_smul' := fun c v => Subtype.ext (toLp_variationDeriv_smul hA (hw w) (hw v) c) }
  have hval : ∀ w v, ‖f' w v‖ ≤ 4 * P.majorant.bound *
      ‖SeibergWitten.jetValue he FormSpace (smoothJet (twistForm q) imaginaryForms he v).1‖ :=
    fun w v => by
      have h1 := ENNReal.toReal_mono (by finiteness [eLpNorm_lt_top (hw v)])
        (eLpNorm_variationDeriv_le (P := P) hA (hw w) (hw v))
      have h2 : eLpNorm v.1 2 (frameVolume e) = eLpNorm (SeibergWitten.jetValue he FormSpace
          (smoothJet (twistForm q) imaginaryForms he v).1) 2 (frameVolume e) := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [(hw v).ae_eq, SeibergWitten.coeFn_jetValue he
          (smoothJet (twistForm q) imaginaryForms he v).1] with x h3 h4
        rw [h4, h3]
      rw [h2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ← Lp.norm_def,
        ← Lp.norm_toLp _ (memLp_variationDeriv (P := P) hA (hw w) (hw v))] at h1
      exact h1
  have hle : ∀ J : TwistedJets (twistForm q) imaginaryForms he,
      ‖SeibergWitten.jetValue he FormSpace J.1‖ ≤ ‖J‖ := fun J => by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [SeibergWitten.coeFn_jetValue he J.1] with x hx
    rw [hx]
    exact norm_fst_le _
  have hb : 4 * P.majorant.bound ≤ perturbationBound P C ∧
      (4 * P.majorant.bound * C) ^ 2 ≤ perturbationBound P C :=
    ⟨le_add_of_nonneg_right zero_le, le_add_of_nonneg_left zero_le⟩
  have h1 : ∀ w v, ‖f' w v‖ ≤ perturbationBound P C *
      ‖smoothJet (twistForm q) imaginaryForms he v‖ := fun w v =>
    (hval w v).trans (mul_le_mul (by exact_mod_cast hb.1) (hle _) (norm_nonneg _)
      (NNReal.coe_nonneg _))
  have h2 : ∀ w v, ‖f (w + v) - f w - f' w v‖ ≤ perturbationBound P C *
      ‖smoothJet (twistForm q) imaginaryForms he v‖ ^ 2 := fun w v => by
    have h := norm_variation_sub_le (P := P) hA hC ht (hw w) (hw v)
    rw [mul_assoc, ← sq] at h
    exact h.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hb.2) (by positivity))
  have h3 : ∀ w w' v, ‖f' (w + w') v - f' w v‖ ≤ perturbationBound P C *
      ‖smoothJet (twistForm q) imaginaryForms he w'‖ *
        ‖smoothJet (twistForm q) imaginaryForms he v‖ := fun w w' v => by
    have h := norm_variationDeriv_sub_le (P := P) hA hC (hw w) (hw w') (hw v)
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.2 hb.2) (norm_nonneg _)) (norm_nonneg _))
  obtain ⟨R, R', hR, hR', hder, -, -, hlip⟩ :=
    exists_differentiable_extension hd (NNReal.coe_nonneg _) h1 h2 h3
  have hJ : ∀ J w (h : IsSmoothJet J w),
      J = smoothJet (twistForm q) imaginaryForms he ⟨w, J, h⟩ := fun J w h => h.jet_eq (hw _)
  have hc : Continuous R' := (LipschitzWith.of_dist_le_mul (K := perturbationBound P C)
    fun J J' => by simpa only [dist_eq_norm] using hlip J J').continuous
  have hc' : Continuous fun K : TwistedJets (twistForm q) imaginaryForms he =>
      SeibergWitten.jetValue he FormSpace K.1 :=
    (SeibergWitten.jetValue he FormSpace).continuous.comp continuous_subtype_val
  refine ⟨R, R', fun J w h => ?_, fun J w K v h hK => ?_, hder, hlip, fun J K => ?_⟩
  · rw [hJ J w h, hR]
    exact (memLp_variation (P := P) hA ht h).coeFn_toLp
  · rw [hJ J w h, hJ K v hK, hR']
    exact (memLp_variationDeriv (P := P) hA h hK).coeFn_toLp
  · refine hd.induction_on₂ (p := fun J K : TwistedJets (twistForm q) imaginaryForms he =>
      ‖R' J K‖ ≤ 4 * P.majorant.bound * ‖SeibergWitten.jetValue he FormSpace K.1‖)
      (isClosed_le ?_ ?_) (fun w v => ?_) J K
    · exact ((hc.comp continuous_fst).clm_apply continuous_snd).norm
    · exact (hc'.comp continuous_snd).norm.const_mul _
    · rw [hR']
      exact hval w v

variable (P) in
/-- **A perturbation on forms of class `L²_1`**: the extension of `w ↦ P (A + w) - P A`. -/
def perturbationMap (ht : IsTwist e q)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) :
    TwistedJets (twistForm q) imaginaryForms he →
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  (exists_perturbationMap (P := P) hA hC ht hd).choose

variable (P) in
/-- The derivative of a perturbation on forms of class `L²_1`. -/
def perturbationDeriv (ht : IsTwist e q)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) :
    TwistedJets (twistForm q) imaginaryForms he → TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  (exists_perturbationMap (P := P) hA hC ht hd).choose_spec.choose

variable (ht : IsTwist e q) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

/-- The values at smooth forms. -/
theorem coeFn_perturbationMap (h : IsSmoothJet J w) :
    (perturbationMap P hA hC ht hd J).1 =ᵐ[frameVolume e] variation P A w :=
  (exists_perturbationMap (P := P) hA hC ht hd).choose_spec.choose_spec.1 J w h

/-- The derivative at smooth forms. -/
theorem coeFn_perturbationDeriv (h : IsSmoothJet J w) (hK : IsSmoothJet K v) :
    (perturbationDeriv P hA hC ht hd J K).1 =ᵐ[frameVolume e] variationDeriv P A w v :=
  (exists_perturbationMap (P := P) hA hC ht hd).choose_spec.choose_spec.2.1 J w K v h hK

/-- **Perturbations are differentiable on forms of class `L²_1`.** -/
theorem hasFDerivAt_perturbationMap (J : TwistedJets (twistForm q) imaginaryForms he) :
    HasFDerivAt (perturbationMap P hA hC ht hd) (perturbationDeriv P hA hC ht hd J) J :=
  (exists_perturbationMap (P := P) hA hC ht hd).choose_spec.choose_spec.2.2.1 J

/-- The derivative is Lipschitz. -/
theorem norm_perturbationDeriv_sub_le (J J' : TwistedJets (twistForm q) imaginaryForms he) :
    ‖perturbationDeriv P hA hC ht hd J - perturbationDeriv P hA hC ht hd J'‖ ≤
      perturbationBound P C * ‖J - J'‖ :=
  (exists_perturbationMap (P := P) hA hC ht hd).choose_spec.choose_spec.2.2.2.1 J J'

/-- The derivative has order zero: it is bounded in terms of values in `L²`. -/
theorem norm_perturbationDeriv_apply_le (J K : TwistedJets (twistForm q) imaginaryForms he) :
    ‖perturbationDeriv P hA hC ht hd J K‖ ≤
      4 * P.majorant.bound * ‖SeibergWitten.jetValue he FormSpace K.1‖ :=
  (exists_perturbationMap (P := P) hA hC ht hd).choose_spec.choose_spec.2.2.2.2 J K

end Smooth

end FurtherProofs.PropertyP
