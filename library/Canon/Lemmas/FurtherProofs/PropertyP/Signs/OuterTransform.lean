/-
Gauge transformations outside a compact set as operators on forms.
-/
import Canon.Lemmas.FurtherProofs.Manifold.FrameDerivLocal
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.DegreeIntegral
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.FieldInterchange

/-!
# Gauge transformations outside a compact set

Let a function `v` with values in the quaternions, which has norm one outside a compact set, carry
the connection `A` to `B` there, up to a decaying form.  Cut off near its zeros it acts on twisted
forms by conjugation, and it carries the deformation operator of `B` to that of `A` up to a limit of
operators of finite rank.

## Main definitions

* `FurtherProofs.PropertyP.IsOuterTransform e q A B v L`: the function `v` carries `A` to `B`.
* `FurtherProofs.PropertyP.conjField σ v`: the conjugation by `v`, cut off by `σ`.

## Main results

* `FurtherProofs.PropertyP.IsOuterTransform.inv`: the inverse carries `B` to `A`.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open MeasureTheory Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {A B : Fin 4 → M → ℍ[ℝ]} {v : M → ℍ[ℝ]} {σ : M → ℝ} {L : Set M}

/-- Conjugation of the coefficients of forms by the function `v`, times the function `σ`. -/
def conjField (σ : M → ℝ) (v : M → ℍ[ℝ]) (x : M) : FormSpace →L[ℝ] FormSpace :=
  mapForm (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (σ x • v x) (v x)⁻¹)

omit [TopologicalSpace M] in
theorem conjField_apply (σ : M → ℝ) (v : M → ℍ[ℝ]) (x : M) (a : FormSpace) :
    conjField σ v x a = σ x • twistForm v x a := by
  ext i : 1
  show σ x • v x * a i * (v x)⁻¹ = σ x • (v x * a i * (v x)⁻¹)
  rw [smul_mul_assoc, smul_mul_assoc]

theorem contMDiff_conjField (hσ : ContMDiff I 𝓘(ℝ) ∞ σ)
    (hv : ∀ x ∈ tsupport σ, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ v x ∧ v x ≠ 0) :
    ContMDiff I 𝓘(ℝ, FormSpace →L[ℝ] FormSpace) ∞ (conjField σ v) := fun x => by
  by_cases hx : x ∈ tsupport σ
  · obtain ⟨h1, h0⟩ := hv x hx
    have h2 : ContDiffAt ℝ ∞ Inv.inv (v x) := by
      simpa [Ring.inverse_eq_inv'] using contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 (v x) h0)
    have h3 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => (v y)⁻¹) x := h2.comp_contMDiffAt h1
    have h4 : ContDiff ℝ ∞ mapForm := isBoundedLinearMap_mapForm.contDiff
    exact h4.comp_contMDiffAt (((ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ]).contDiff.comp_contMDiffAt
      ((hσ x).smul h1)).clm_apply h3)
  · refine (contMDiffAt_const (c := (0 : FormSpace →L[ℝ] FormSpace))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport σ).isOpen_compl.mem_nhds hx] with y hy
    refine ContinuousLinearMap.ext fun a => ?_
    rw [conjField_apply, image_eq_zero_of_notMem_tsupport hy, zero_smul]
    rfl

omit [TopologicalSpace M] in
theorem isTwistedField_conjField (hσ : ∀ (g : G) (x : M), σ (g • x) = σ x) (hv : IsTwisted q v)
    (hq : ∀ g, q g ≠ 0) (hv0 : ∀ x, σ x ≠ 0 → v x ≠ 0) : IsTwistedField (conjField σ v)
      (twistForm q) imaginaryForms (twistForm q) imaginaryForms where
  mem x a ha := by
    rw [conjField_apply]
    by_cases h0 : σ x = 0
    · rw [h0, zero_smul]
      exact imaginaryForms.zero_mem
    · refine imaginaryForms.smul_mem _ fun i => ?_
      rw [twistForm_apply, re_mul_comm, ← mul_assoc, inv_mul_cancel₀ (hv0 x h0), one_mul]
      exact ha i
  smul g x a := by
    rw [conjField_apply, conjField_apply, hσ, map_smul]
    congr 1
    ext i : 1
    simp only [twistForm_apply, hv g x, mul_inv_rev, inv_inv]
    simp only [mul_assoc, inv_mul_cancel_left₀ (hq g)]

section Outside

variable (hL : IsClosed L) (hσ1 : ∀ x ∉ L, σ x = 1) {x : M} (hx : x ∉ L)

include hL hσ1 hx

theorem conjField_eventuallyEq : conjField σ v =ᶠ[𝓝 x] twistForm v := by
  filter_upwards [hL.isOpen_compl.mem_nhds hx] with y hy
  refine ContinuousLinearMap.ext fun a => ?_
  rw [conjField_apply, hσ1 y hy, one_smul]

theorem frameDeriv_conjField (k : Fin 4) :
    frameDeriv e k (conjField σ v) x = frameDeriv e k (twistForm v) x :=
  frameDeriv_eq_of_eventuallyEq (conjField_eventuallyEq hL hσ1 hx) k

/-- The commutator outside the compact set. -/
theorem deformationCommutator_conjField [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ)
    (hv : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ v x) (h0 : v x ≠ 0) (a : FormSpace) :
    deformationCommutator he A B (conjField σ v) x a =
      twistForm v x (formBracket (toForm (gaugeTransform e v A - B) x) a) := by
  have h1 : toForm (gaugeTransform e (fun y => (v y)⁻¹) (gaugeTransform e v A)) x = toForm A x := by
    ext i : 1
    simp only [toForm_apply, gaugeTransform, frameDeriv_inv (hv.mdifferentiableAt (by simp)) h0,
      inv_inv]
    simp only [mul_add, add_mul, mul_neg, mul_assoc, mul_inv_cancel_left₀ h0, mul_inv_cancel₀ h0,
      mul_one, add_neg_cancel_right]
  have h2 := deformation_twistForm_of_ne_zero he (gaugeTransform e v A) hv h0 a 0
  have h3 : ∀ {A B : Fin 4 → M → ℍ[ℝ]}, toForm A x = toForm B x →
      deformationPotential he A x = deformationPotential he B x := fun {A B} h => by
    rw [deformationPotential_eq he A, deformationPotential_eq he B]
    exact congrArg (fun b => deformationPotential he 0 x + formBracket b) h
  rw [h3 h1] at h2
  simp only [Pi.zero_apply, map_zero, zero_add, Finset.sum_const_zero] at h2
  rw [deformationCommutator_apply, (conjField_eventuallyEq hL hσ1 hx).eq_of_nhds]
  simp only [frameDeriv_conjField hL hσ1 hx]
  rw [← add_sub_assoc, h2, ← map_sub, ← sub_apply, deformationPotential_eq he B,
    deformationPotential_eq he (gaugeTransform e v A), add_sub_add_left_eq_sub, ← map_sub]
  rfl

end Outside

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M]

variable (e q A B v L) in
/-- Outside the compact set `L` the twisted function `v` has values in the unit quaternions and
carries `A` to `B`, up to a decaying form. -/
structure IsOuterTransform : Prop where
  isCompact : IsCompact L
  contMDiffAt {x : M} : v x ≠ 0 → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ v x
  isTwisted : IsTwisted q v
  norm_eq_one {x : M} : x ∉ L → ‖v x‖ = 1
  memLp : MemLp (toForm (gaugeTransform e v A - B)) 4 ((frameVolume e).restrict Lᶜ)
  exists_bound : ∃ C, ∀ i, ∀ x ∉ L, ‖frameDeriv e i v x‖ ≤ C

namespace IsOuterTransform

variable (h : IsOuterTransform e q A B v L)

include h

theorem ne_zero {x : M} (hx : x ∉ L) : v x ≠ 0 := fun h0 => by
  have h1 := h.norm_eq_one hx
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

/-- **The cut-off conjugation is a bounded field.** -/
theorem isBoundedField [T2Space M] (he : IsLocalFrameOn I E ∞ e univ) (hσ : ContMDiff I 𝓘(ℝ) ∞ σ)
    (hσ1 : ∀ x ∉ L, σ x = 1) (hσv : ∀ x ∈ tsupport σ, v x ≠ 0) :
    IsBoundedField e (conjField σ v) := by
  have hS := contMDiff_conjField hσ fun x hx => ⟨h.contMDiffAt (hσv x hx), hσv x hx⟩
  have hLc := h.isCompact.isClosed
  obtain ⟨C, hC⟩ := h.exists_bound
  have hd : ∀ i, Continuous (frameDeriv e i (conjField σ v)) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hS (by simp)
  have hF : Continuous fun x => ‖conjField σ v x‖ + ∑ i, ‖frameDeriv e i (conjField σ v) x‖ :=
    (Continuous.norm (E := FormSpace →L[ℝ] FormSpace) hS.continuous).add
      (continuous_finsetSum _ fun i _ => Continuous.norm (E := FormSpace →L[ℝ] FormSpace) (hd i))
  obtain ⟨D, hD⟩ := h.isCompact.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨hS, max D (max 1 (2 * C)), fun x => ?_⟩
  have h0 : ∀ i, 0 ≤ ‖frameDeriv e i (conjField σ v) x‖ := fun i =>
    norm_nonneg (frameDeriv e i (conjField σ v) x)
  have h1 := fun i => Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ i)
  by_cases hx : x ∈ L
  · have h2 := (Real.le_norm_self _).trans ((hD x hx).trans (le_max_left D (max 1 (2 * C))))
    exact ⟨(le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => h0 i)).trans h2,
      fun i => (h1 i).trans ((le_add_of_nonneg_left (norm_nonneg (conjField σ v x))).trans h2)⟩
  · have h3 : ∀ a, ‖twistForm v x a‖ = ‖a‖ := norm_twistForm_apply (h.norm_eq_one hx)
    refine ⟨ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_, fun i => ?_⟩
    · rw [(conjField_eventuallyEq hLc hσ1 hx).eq_of_nhds, h3]
      exact le_mul_of_one_le_left (norm_nonneg a) ((le_max_left _ _).trans (le_max_right _ _))
    · rw [frameDeriv_conjField hLc hσ1 hx]
      refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
      exact (norm_frameDeriv_twistForm_le (h.contMDiffAt (h.ne_zero hx)) (h.norm_eq_one hx) i).trans
        (mul_le_mul_of_nonneg_left (hC i x hx) zero_le_two)

/-- **The commutator with the deformation operators decays.** -/
theorem memLp_deformationCommutator [T2Space M] (he : IsLocalFrameOn I E ∞ e univ)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ i, Continuous (B i)) (hσ : ContMDiff I 𝓘(ℝ) ∞ σ)
    (hσ1 : ∀ x ∉ L, σ x = 1) (hσv : ∀ x ∈ tsupport σ, v x ≠ 0) :
    MemLp (deformationCommutator he A B (conjField σ v)) 4 (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hc := continuous_deformationCommutator (he := he) hA hB
    (contMDiff_conjField hσ fun x hx => ⟨h.contMDiffAt (hσv x hx), hσv x hx⟩)
  refine memLp_of_compl (V := FormSpace →L[ℝ] FormSpace) hc h.isCompact (fun _ _ => rfl) ?_
  refine (h.memLp.norm.const_mul 32).of_le hc.aestronglyMeasurable
    (ae_restrict_of_forall_mem h.isCompact.measurableSet.compl fun x hx => ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a => ?_
  rw [deformationCommutator_conjField h.isCompact.isClosed hσ1 hx he
    (h.contMDiffAt (h.ne_zero hx)) (h.ne_zero hx), norm_twistForm_apply (h.norm_eq_one hx)]
  refine (norm_formBracket_le _ _).trans_eq ?_
  rw [norm_mul, norm_norm, ← mul_assoc, Real.norm_of_nonneg (by norm_num)]

theorem memLp_inv [T2Space M] :
    MemLp (toForm (gaugeTransform e (fun x => (v x)⁻¹) B - A)) 4 ((frameVolume e).restrict Lᶜ) := by
  have hc := h.isCompact.measurableSet.compl
  have hv : ContinuousOn v Lᶜ := fun x hx =>
    (h.contMDiffAt (h.ne_zero hx)).continuousAt.continuousWithinAt
  have h1 : AEStronglyMeasurable v ((frameVolume e).restrict Lᶜ) := hv.aestronglyMeasurable hc
  have h2 : AEStronglyMeasurable (fun x => (v x)⁻¹) ((frameVolume e).restrict Lᶜ) :=
    (hv.inv₀ fun x hx => h.ne_zero hx).aestronglyMeasurable hc
  refine memLp_piLp_iff.2 fun i => ?_
  have h3 := memLp_piLp_iff.1 h.memLp i
  refine (memLp_congr_ae (ae_restrict_of_forall_mem hc fun x hx => ?_)).1
    (h3.of_le ((h1.mul h3.1).mul h2).neg (ae_restrict_of_forall_mem hc fun x hx => ?_))
  · have h0 := h.ne_zero hx
    simp only [Pi.neg_apply, Pi.mul_apply, toForm_apply, Pi.sub_apply, gaugeTransform,
      frameDeriv_inv ((h.contMDiffAt h0).mdifferentiableAt (by simp)) h0, inv_inv]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_neg, mul_assoc, mul_inv_cancel_left₀ h0,
      mul_inv_cancel₀ h0, mul_one]
    abel
  · simp [h.norm_eq_one hx]

/-- **The inverse carries `B` to `A`.** -/
theorem inv [T2Space M] : IsOuterTransform e q B A (fun x => (v x)⁻¹) L where
  isCompact := h.isCompact
  contMDiffAt {x} hx := by
    have h0 : v x ≠ 0 := fun h0 => hx (by rw [h0, inv_zero])
    have h1 : ContDiffAt ℝ ∞ Inv.inv (v x) := by
      simpa [Ring.inverse_eq_inv'] using contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 (v x) h0)
    exact h1.comp_contMDiffAt (h.contMDiffAt h0)
  isTwisted g x := by
    simp only [h.isTwisted g x, mul_inv_rev, inv_inv, mul_assoc]
  norm_eq_one {x} hx := by rw [norm_inv, h.norm_eq_one hx, inv_one]
  memLp := h.memLp_inv
  exists_bound := by
    obtain ⟨C, hC⟩ := h.exists_bound
    refine ⟨C, fun i x hx => ?_⟩
    rw [frameDeriv_inv ((h.contMDiffAt (h.ne_zero hx)).mdifferentiableAt (by simp)) (h.ne_zero hx),
      norm_neg, norm_mul, norm_mul, norm_inv, h.norm_eq_one hx, inv_one, one_mul, mul_one]
    exact hC i x hx

end IsOuterTransform

end FurtherProofs.PropertyP
