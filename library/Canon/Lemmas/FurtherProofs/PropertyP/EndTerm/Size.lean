/-
The size of slice terms and of the perturbations which they give on a product end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Support
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductVolume
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.SliceFunction
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Pairing

/-!
# The size of slice terms

A slice term with a bounded function has a size, which bounds its values, its derivatives as
operators on `L²` and its function.  It bounds the perturbation which the term gives on a product
end, too, whatever the function of the time is.

## Main definitions

* `FurtherProofs.PropertyP.SliceTerm.HasSize S c`

## Main results

* `FurtherProofs.PropertyP.SliceTerm.exists_hasSize`,
  `FurtherProofs.PropertyP.SliceTerm.HasSize.smul`: slice terms and their multiples.
* `FurtherProofs.PropertyP.Perturbation.IsEndTerm.enorm_selfDualForm_le`,
  `FurtherProofs.PropertyP.Perturbation.IsEndTerm.eLpNorm_deriv_le`: perturbations.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- Norms in `L²` as integrals. -/
private theorem eLpNorm_two_sq {X V : Type*} [MeasurableSpace X] [ENorm V] (u : X → V)
    (μ : Measure X) : eLpNorm u 2 μ ^ 2 = ∫⁻ x, ‖u x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := u) (μ := μ) (p := 2) two_ne_zero

section Term

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E ∞ f univ}

/-- The slice term, its derivatives as operators on `L²` and its function are bounded by `c`. -/
structure SliceTerm.HasSize (S : SliceTerm hf q) (c : ℝ≥0) : Prop where
  formSize_le {A : Fin 3 → N → ℍ[ℝ]} (y : N) : IsConnection J q A → formSize (S.toFun A) y ≤ c
  eLpNorm_deriv_le {A a : Fin 3 → N → ℍ[ℝ]} : IsConnection J q A → IsConnection J q a →
    eLpNorm (formSize (S.deriv A a)) 2 (frameVolume f) ≤ c * eLpNorm (formSize a) 2 (frameVolume f)
  abs_function_le {A : Fin 3 → N → ℍ[ℝ]} : IsConnection J q A → |S.function A| ≤ c

variable {S : SliceTerm hf q} {c : ℝ≥0}

/-- Slice terms with bounded functions have a size. -/
theorem SliceTerm.exists_hasSize {β : ℝ} (hβ : ∀ A, IsConnection J q A → |S.function A| ≤ β) :
    ∃ c, S.HasSize c := by
  refine ⟨S.bound + S.majorant.bound + β.toNNReal, fun {A} y hA => (S.formSize_le y hA).trans ?_,
    fun {A a} hA ha => ?_, fun {A} hA => (hβ A hA).trans ?_⟩
  · exact ENNReal.coe_le_coe.2 (le_self_add.trans le_self_add)
  · have h1 : Measurable (formSize a) :=
      (continuous_finsetSum _ fun i _ => (ha i).1.continuous.enorm).measurable
    refine (eLpNorm_mono_enorm fun x => ?_).trans ((S.majorant.eLpNorm_le h1 one_le_two).trans
      (mul_le_mul_left (ENNReal.coe_le_coe.2 (le_add_self.trans le_self_add)) _))
    exact S.formSize_deriv_le x hA ha
  · push_cast
    have h1 := β.le_coe_toNNReal
    have h2 : (0 : ℝ) ≤ S.bound + S.majorant.bound := by positivity
    linarith

/-- Multiples of slice terms. -/
theorem SliceTerm.HasSize.smul (h : S.HasSize c) (b : ℝ) : (b • S).HasSize (‖b‖₊ * c) := by
  have h1 : ∀ (g : Fin 3 → N → ℍ[ℝ]), formSize (b • g) = fun y => ‖b‖ₑ * formSize g y :=
    fun g => funext fun y => by simp [formSize, enorm_smul, Finset.mul_sum]
  refine ⟨fun {A} y hA => ?_, fun {A a} hA ha => ?_, fun {A} hA => ?_⟩
  · rw [smul_toFun, h1]
    push_cast
    exact mul_le_mul_right (h.formSize_le y hA) _
  · rw [smul_deriv, h1]
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (g := formSize (S.deriv A a)) (c := ‖b‖₊)
      (ae_of_all _ fun y => le_rfl) 2).trans ?_
    rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_right (h.eLpNorm_deriv_le hA ha) _
  · rw [smul_function, abs_mul]
    push_cast
    exact mul_le_mul_of_nonneg_left (h.abs_function_le hA) (abs_nonneg b)

end Term

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {hf : IsLocalFrameOn J E' ∞ f univ} {S : SliceTerm hf q}
  {P : Perturbation (I := I) e q} {A : Fin 4 → M → ℍ[ℝ]} {ρ : ℝ → ℝ} {c : ℝ≥0}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] in
/-- Forms in the turned frame of the slices. -/
private theorem enorm_selfDualForm_eq (h : IsProductEnd G f e τ R j) {F : Fin 3 → M → ℍ[ℝ]}
    {F' : Fin 3 → N → ℍ[ℝ]} {t r : ℝ} {y : N}
    (hF : ∀ i, ∑ k, selfDualTurn (R y) i k • F k (j (t, y)) = r • F' i y) :
    ‖selfDualForm F (j (t, y))‖ₑ = ‖r‖ₑ * ‖selfDualForm F' y‖ₑ := by
  have h1 := sum_norm_selfDualTurn_sq (h.turn_mem y) fun k => F k (j (t, y))
  simp only [hF] at h1
  have h2 : ‖selfDualForm F (j (t, y))‖ = ‖r • selfDualForm F' y‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← selfDualForm_smul]
    simpa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, selfDualForm] using h1.symm
  rw [← ofReal_norm, h2, ofReal_norm, enorm_smul]

variable (hP : P.IsEndTerm S τ R j ρ) (h : IsProductEnd G f e τ R j)
  (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f q)
  (hP0 : P.support ⊆ {x | 0 < τ x}) (hρ : ∀ t, ρ t ∈ Icc 0 1) (hS : S.HasSize c)
include hP h he ht ht' hP0 hρ hS

/-- **The values of the perturbation.** -/
theorem Perturbation.IsEndTerm.enorm_selfDualForm_le (hA : IsConnection I q A) (x : M) :
    ‖selfDualForm (P.toFun A) x‖ₑ ≤ c := by
  by_cases hx : 0 < τ x
  · obtain ⟨⟨t, y⟩, hp, rfl⟩ := j.image_source_eq_target.superset (h.target_eq.superset hx)
    rw [h.source_eq] at hp
    have ht0 : 0 < t := hp.1
    rw [enorm_selfDualForm_eq h fun i => hP.toFun_eq i y hA ht0]
    refine (mul_le_of_le_one_left' ?_).trans ((PropertyP.enorm_selfDualForm_le _ y).trans
      (hS.formSize_le y ((h.isConnectionPath he ht ht' hA (φ := fun _ => t) contDiff_const
        fun _ => ht0).isConnection 0)))
    rw [Real.enorm_eq_ofReal (hρ t).1, ENNReal.ofReal_le_one]
    exact (hρ t).2
  · refine (PropertyP.enorm_selfDualForm_le _ x).trans ?_
    simp [formSize, P.eq_zero _ fun h2 => hx (hP0 h2)]

/-- **The derivatives of the perturbation.** -/
theorem Perturbation.IsEndTerm.eLpNorm_deriv_le [BoundarylessManifold I M] [T2Space M]
    [BoundarylessManifold J N] [CompactSpace N] (hτ : Continuous τ) {t₁ : ℝ} (ht₁ : 0 < t₁)
    (hρ0 : ∀ t < t₁, ρ t = 0) (hA : IsConnection I q A) {w : M → FormSpace}
    (hw : IsConnection I q (components w)) :
    eLpNorm (selfDualForm (P.deriv A (components w))) 2 (frameVolume e) ≤
      4 * c * eLpNorm w 2 (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume hf
  set D : M → FormSpace := selfDualForm (P.deriv A (components w))
  have hD : Continuous D := continuous_selfDualForm fun i =>
    (P.contMDiff_deriv i hA hw).continuous
  have hwc : Continuous w := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (hw i).1.continuous)
  have h1 : Function.support D ⊆ τ ⁻¹' Ioi 0 := fun x hx => by
    by_contra h2
    have h3 := fun i => hP.deriv_eq_zero h he hτ hP0 hρ0 hA hw ((not_lt.1 h2).trans_lt ht₁) i
    refine hx (enorm_eq_zero.1 (nonpos_iff_eq_zero.1
      ((PropertyP.enorm_selfDualForm_le _ x).trans ?_)))
    simp [formSize, h3]
  rw [← eLpNorm_restrict_eq_of_support_subset h1]
  have h2 : ∀ t : ℝ, 0 < t → ∫⁻ y, ‖D (j (t, y))‖ₑ ^ 2 ∂frameVolume f ≤
      (4 * c) ^ 2 * ∫⁻ y, ‖w (j (t, y))‖ₑ ^ 2 ∂frameVolume f := fun t ht0 => by
    have h3 (a) (ha : IsConnection I q a) : IsConnection J q (sliceForm R j a t) :=
      (h.isConnectionPath he ht ht' ha (φ := fun _ => t) contDiff_const fun _ => ht0).isConnection 0
    have h4 := pow_le_pow_left₀ zero_le (hS.eLpNorm_deriv_le (h3 A hA) (h3 _ hw)) 2
    rw [mul_pow, eLpNorm_two_sq, eLpNorm_two_sq] at h4
    refine (lintegral_mono fun y => ?_).trans (h4.trans ?_)
    · rw [enorm_selfDualForm_eq h fun i => hP.deriv_eq i y hA hw ht0, enorm_eq_self]
      refine pow_le_pow_left₀ zero_le ((mul_le_of_le_one_left' ?_).trans
        (PropertyP.enorm_selfDualForm_le _ y)) 2
      rw [Real.enorm_eq_ofReal (hρ t).1, ENNReal.ofReal_le_one]
      exact (hρ t).2
    · rw [mul_pow, mul_comm (4 ^ 2 : ℝ≥0∞), mul_assoc]
      refine mul_le_mul_right ?_ _
      rw [← lintegral_const_mul' _ _ (by finiteness)]
      refine lintegral_mono fun y => ?_
      rw [← mul_pow, enorm_eq_self]
      refine pow_le_pow_left₀ zero_le ?_ 2
      have h5 := formSize_components_le (fun y => formTurn (R y) (w (j (t, y)))) y
      rw [← ofReal_norm, norm_formTurn (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem y)).1,
        ofReal_norm, formSize, Fin.sum_univ_succ] at h5
      refine le_trans (le_of_eq ?_) (le_add_self.trans h5)
      simp [formSize, sliceForm, productForm, components, formTurn_apply]
  have h3 : ∫⁻ x in τ ⁻¹' Ioi 0, ‖D x‖ₑ ^ 2 ∂frameVolume e ≤
      (4 * c) ^ 2 * ∫⁻ x in τ ⁻¹' Ioi 0, ‖w x‖ₑ ^ 2 ∂frameVolume e := by
    rw [h.setLIntegral_eq hf he measurableSet_Ioi Subset.rfl hτ.measurable
      (hD.enorm.measurable.pow_const 2), h.setLIntegral_eq hf he measurableSet_Ioi Subset.rfl
      hτ.measurable (hwc.enorm.measurable.pow_const 2), ← lintegral_const_mul' _ _ (by finiteness)]
    exact setLIntegral_mono' measurableSet_Ioi h2
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [mul_pow, eLpNorm_two_sq, eLpNorm_two_sq]
  exact h3.trans (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)

end FurtherProofs.PropertyP
