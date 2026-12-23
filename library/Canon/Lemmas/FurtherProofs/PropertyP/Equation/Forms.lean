/-
Estimates of forms on twisted framed four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.SmoothJets
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Perturbation
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TwistedForms
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms.Core

/-!
# Estimates of forms

Forms on a framed four-manifold are functions with values in four quaternions, or four functions
with values in the quaternions.  This file goes from one to the other and bounds the bracket of
forms.

## Main definitions

* `FurtherProofs.PropertyP.components w`: the components of a function with values in forms.
* `FurtherProofs.PropertyP.selfDualForm f`: three functions as a self-dual form.
* `FurtherProofs.PropertyP.IsEmbedded he q C`: the values of twisted forms of class `L²_1` lie in
  `L⁴`.

## Main results

* `FurtherProofs.PropertyP.norm_formBracket_le`: the bracket is bounded.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- From extended norms to norms. -/
theorem norm_toLp_le_mul {X F N : Type*} [NormedAddCommGroup X] [NormedAddCommGroup F]
    [MeasurableSpace N] {μ : Measure N} {f : N → F} (hf : MemLp f 2 μ) {x y : X} {b : ℝ≥0}
    (h : eLpNorm f 2 μ ≤ b * (‖x‖ₑ * ‖y‖ₑ)) : ‖hf.toLp f‖ ≤ b * ‖x‖ * ‖y‖ := by
  have h1 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top)) h
  rwa [← Lp.norm_toLp f hf, ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_enorm, toReal_enorm,
    ENNReal.coe_toReal, ← mul_assoc] at h1

section Forms

variable {M : Type*}

/-- The components of a function with values in forms. -/
def components (w : M → FormSpace) (i : Fin 4) (x : M) : ℍ[ℝ] := w x i

theorem components_add (w v : M → FormSpace) : components (w + v) = components w + components v :=
  rfl

theorem components_sub (w v : M → FormSpace) : components (w - v) = components w - components v :=
  rfl

theorem components_smul (c : ℝ) (w : M → FormSpace) : components (c • w) = c • components w := rfl

/-- Three functions as the components of a self-dual form. -/
def selfDualForm (f : Fin 3 → M → ℍ[ℝ]) (x : M) : FormSpace :=
  WithLp.toLp 2 (Fin.cons 0 fun i => f i x)

theorem selfDualForm_add (f g : Fin 3 → M → ℍ[ℝ]) (x : M) :
    selfDualForm (f + g) x = selfDualForm f x + selfDualForm g x := by
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · exact (add_zero 0).symm
  · rfl

theorem selfDualForm_smul (c : ℝ) (f : Fin 3 → M → ℍ[ℝ]) (x : M) :
    selfDualForm (c • f) x = c • selfDualForm f x := by
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · exact (smul_zero c).symm
  · rfl

theorem selfDualForm_sub (f g : Fin 3 → M → ℍ[ℝ]) (x : M) :
    selfDualForm (f - g) x = selfDualForm f x - selfDualForm g x := by
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · exact (sub_zero 0).symm
  · rfl

theorem selfDualForm_zero (x : M) : selfDualForm 0 x = 0 := by
  have h := selfDualForm_smul 0 (0 : Fin 3 → M → ℍ[ℝ]) x
  rwa [zero_smul, zero_smul] at h

theorem continuous_selfDualForm [TopologicalSpace M] {f : Fin 3 → M → ℍ[ℝ]}
    (hf : ∀ i, Continuous (f i)) : Continuous (selfDualForm f) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi (Fin.cases continuous_const hf))

theorem enorm_selfDualForm_le (f : Fin 3 → M → ℍ[ℝ]) (x : M) :
    ‖selfDualForm f x‖ₑ ≤ formSize f x := by
  have h := ENNReal.ofReal_le_ofReal (norm_le_sum_norm (selfDualForm f x))
  rw [ofReal_norm, ENNReal.ofReal_sum_of_nonneg fun i _ => norm_nonneg _, Fin.sum_univ_succ] at h
  simpa [selfDualForm, formSize] using h

/-- The size of a form is at most four times its norm. -/
theorem formSize_components_le (w : M → FormSpace) (x : M) :
    formSize (components w) x ≤ 4 * ‖w x‖ₑ := by
  refine (Finset.sum_le_card_nsmul _ _ ‖w x‖ₑ fun i _ => ?_).trans (by simp)
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (w x) i)

theorem eLpNorm_formSize_le [MeasurableSpace M] (w : M → FormSpace) (p : ℝ≥0∞) (μ : Measure M) :
    eLpNorm (formSize (components w)) p μ ≤ 4 * eLpNorm w p μ := by
  have h : eLpNorm ((4 : ℝ) • w) p μ = 4 * eLpNorm w p μ := by
    rw [eLpNorm_const_smul]
    simp [enorm_eq_nnnorm]
  rw [← h]
  refine eLpNorm_mono_enorm fun x => ?_
  rw [enorm_eq_self, Pi.smul_apply, enorm_smul]
  simpa [enorm_eq_nnnorm] using formSize_components_le w x

/-- The group of a twist carries the bracket along. -/
theorem formBracket_twistForm {G : Type*} {q : G → ℍ[ℝ]} {g : G} (h : q g ≠ 0) (a b : FormSpace) :
    formBracket (twistForm q g a) (twistForm q g b) = twistForm q g (formBracket a b) := by
  have hl : ∀ v w : ℍ[ℝ], ⁅q g * v * (q g)⁻¹, q g * w * (q g)⁻¹⁆ = q g * ⁅v, w⁆ * (q g)⁻¹ :=
    fun v w => by
      have h1 : ∀ X : ℍ[ℝ], (q g)⁻¹ * (q g * X) = X := fun X => by
        rw [← mul_assoc, inv_mul_cancel₀ h, one_mul]
      simp only [Ring.lie_def, mul_assoc, h1, mul_sub, sub_mul]
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [twistForm_apply, formBracket_apply_zero, hl, Finset.mul_sum, Finset.sum_mul]
  · simp only [twistForm_apply, formBracket_apply_succ, selfDual, hl, mul_add, add_mul, mul_sub,
      sub_mul]

/-- The bracket of forms is bounded. -/
theorem norm_formBracket_le (a b : FormSpace) : ‖formBracket a b‖ ≤ 32 * (‖a‖ * ‖b‖) := by
  have hl : ∀ i j, ‖⁅a i, b j⁆‖ ≤ 2 * (‖a‖ * ‖b‖) := fun i j => by
    have h1 : ‖a i‖ * ‖b j‖ ≤ ‖a‖ * ‖b‖ :=
      mul_le_mul (PiLp.norm_apply_le a i) (PiLp.norm_apply_le b j) (norm_nonneg _) (norm_nonneg _)
    have h2 := norm_sub_le (a i * b j) (b j * a i)
    rw [norm_mul, norm_mul, mul_comm ‖b j‖] at h2
    rw [Ring.lie_def]
    linarith
  have hi : ∀ i, ‖formBracket a b i‖ ≤ 8 * (‖a‖ * ‖b‖) := fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [formBracket_apply_zero]
      refine (norm_sum_le_of_le _ fun k _ => hl k k).trans (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    · rw [formBracket_apply_succ, selfDual]
      have h1 := norm_add_le (⁅a 0, b i.succ⁆ - ⁅a i.succ, b 0⁆)
        (⁅a (i + 1).succ, b (i + 2).succ⁆ - ⁅a (i + 2).succ, b (i + 1).succ⁆)
      have h2 := norm_sub_le ⁅a 0, b i.succ⁆ ⁅a i.succ, b 0⁆
      have h3 := norm_sub_le ⁅a (i + 1).succ, b (i + 2).succ⁆ ⁅a (i + 2).succ, b (i + 1).succ⁆
      linarith [hl 0 i.succ, hl i.succ 0, hl (i + 1).succ (i + 2).succ,
        hl (i + 2).succ (i + 1).succ]
  refine (norm_le_sum_norm _).trans ((Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem enorm_formBracket_le (a b : FormSpace) : ‖formBracket a b‖ₑ ≤ 32 * (‖a‖ₑ * ‖b‖ₑ) := by
  have h := ENNReal.ofReal_le_ofReal (norm_formBracket_le a b)
  rwa [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
    ofReal_norm, ofReal_norm, ENNReal.ofReal_ofNat] at h

/-- The norm of the bracket of functions in `L⁴`. -/
theorem eLpNorm_formBracket_le [MeasurableSpace M] {μ : Measure M} {a b : M → FormSpace}
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) :
    eLpNorm (fun x => formBracket (a x) (b x)) 2 μ ≤ 32 * (eLpNorm a 4 μ * eLpNorm b 4 μ) := by
  have h1 : ∀ x, ‖formBracket (a x) (b x)‖ₑ ≤ ‖‖((32 : ℝ) • a) x‖ₑ * ‖b x‖ₑ‖ₑ := fun x => by
    rw [enorm_eq_self, Pi.smul_apply, enorm_smul, mul_assoc]
    simpa [enorm_eq_nnnorm] using enorm_formBracket_le (a x) (b x)
  refine (eLpNorm_mono_enorm h1).trans
    ((eLpNorm_mul_le_two (ha.const_smul _).enorm hb.enorm).trans_eq ?_)
  rw [eLpNorm_enorm, eLpNorm_enorm, eLpNorm_const_smul, mul_assoc]
  simp [enorm_eq_nnnorm]

/-- The bracket of functions in `L⁴` is in `L²`. -/
theorem memLp_formBracket [MeasurableSpace M] {μ : Measure M} {a b : M → FormSpace}
    (ha : MemLp a 4 μ) (hb : MemLp b 4 μ) : MemLp (fun x => formBracket (a x) (b x)) 2 μ := by
  have hc : Continuous fun p : FormSpace × FormSpace => formBracket p.1 p.2 :=
    (formBracket.continuous.comp continuous_fst).clm_apply continuous_snd
  have h1 := hc.comp_aestronglyMeasurable (ha.1.prodMk hb.1)
  have h2 := (eLpNorm_formBracket_le ha.1 hb.1).trans_lt
    (ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top ha.2 hb.2))
  exact ⟨h1, h2⟩

end Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
theorem IsConnection.add {ι : Type*} {A B : ι → M → ℍ[ℝ]} (hA : IsConnection I q A)
    (hB : IsConnection I q B) : IsConnection I q (A + B) := fun i =>
  ⟨(hA i).1.add (hB i).1, fun x => by simp [(hA i).2.1 x, (hB i).2.1 x],
    (hA i).2.2.add (hB i).2.2⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
theorem IsConnection.sub {ι : Type*} {A B : ι → M → ℍ[ℝ]} (hA : IsConnection I q A)
    (hB : IsConnection I q B) : IsConnection I q (A - B) := fun i =>
  ⟨(hA i).1.sub (hB i).1, fun x => by simp [(hA i).2.1 x, (hB i).2.1 x],
    (hA i).2.2.sub (hB i).2.2⟩

variable [BoundarylessManifold I M] {he : IsLocalFrameOn I E ∞ e univ}
  {J : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace}

theorem IsSmoothJet.isConnection (h : IsSmoothJet J w) : IsConnection I q (components w) := fun i =>
  ⟨(PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).contDiff.comp_contMDiff h.contMDiff,
    fun x => h.isCarried.mem x i, fun g x => congrArg (fun a : FormSpace => a i)
      (h.isCarried.smul g x)⟩

/-- The values of twisted forms of class `L²_1` lie in `L⁴`, with the constant `C`. -/
def IsEmbedded (he : IsLocalFrameOn I E ∞ e univ) (q : G → ℍ[ℝ]) (C : ℝ≥0) : Prop :=
  ∀ J : TwistedJets (twistForm q) imaginaryForms he,
    eLpNorm (fun x => (J.1.1 x).1) 4 (frameVolume e) ≤ C * ‖J‖ₑ

theorem IsSmoothJet.eLpNorm_le {C : ℝ≥0} (hC : IsEmbedded he q C) (h : IsSmoothJet J w) :
    eLpNorm w 4 (frameVolume e) ≤ C * ‖J‖ₑ := by
  refine (eLpNorm_congr_ae ?_).trans_le (hC J)
  filter_upwards [h.ae_eq] with x hx
  rw [hx]

end FurtherProofs.PropertyP
