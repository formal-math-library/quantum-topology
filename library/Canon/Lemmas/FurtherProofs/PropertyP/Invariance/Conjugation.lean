/-
Conjugation of twisted forms by gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Class
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.TwistedFields

/-!
# Conjugation by gauge transformations

A gauge transformation `u` with bounded derivatives acts on twisted forms of class `L²` and `L²_1`
by conjugation of the coefficients.  It carries the deformation operator of a connection to that of
the transformed connection, and commutes with the complex structures.

## Main results

* `FurtherProofs.PropertyP.frameDeriv_twistForm`: the derivative of the conjugation.
* `FurtherProofs.PropertyP.isBoundedField_twistForm`,
  `FurtherProofs.PropertyP.isTwistedField_twistForm`: conjugation acts on twisted forms.
* `FurtherProofs.PropertyP.deformation_twistForm`: the deformation operator is carried along.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- The bracket with a quaternion. -/
def bracketWith (b : ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  ContinuousLinearMap.mul ℝ ℍ[ℝ] b - (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip b

@[simp]
theorem bracketWith_apply (b v : ℍ[ℝ]) : bracketWith b v = b * v - v * b := rfl

/-- The bracket of forms in terms of the symbol of the deformation operator. -/
theorem formBracket_eq_sum (A a : FormSpace) :
    formBracket A a = ∑ k, deformationSymbol k (mapForm (bracketWith (A k)) a) := by
  ext i : 1
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · simp only [formBracket_apply_succ, deformationSymbol_apply_succ, selfDual,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl

theorem norm_mapForm_apply_le (T : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a : FormSpace) :
    ‖mapForm T a‖ ≤ ‖T‖ * ‖a‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2

/-- Applying linear maps to the coefficients is linear in the map. -/
theorem isBoundedLinearMap_mapForm : IsBoundedLinearMap ℝ mapForm :=
  IsLinearMap.with_bound ⟨fun _ _ => by
    ext a i : 2
    rfl, fun _ _ => by
    ext a i : 2
    rfl⟩ 1 fun T => by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) (norm_mapForm_apply_le T)

/-- Conjugation by unit quaternions preserves the norm. -/
theorem norm_twistForm_apply {M : Type*} {u : M → ℍ[ℝ]} {x : M} (h : ‖u x‖ = 1) (a : FormSpace) :
    ‖twistForm u x a‖ = ‖a‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  simp [h]

theorem twistForm_inv_twistForm {M : Type*} {u : M → ℍ[ℝ]} (h : ∀ x, u x ≠ 0) (x : M)
    (a : FormSpace) : twistForm (fun y => (u y)⁻¹) x (twistForm u x a) = a := by
  ext i : 1
  simp only [twistForm_apply, inv_inv]
  rw [mul_assoc, mul_assoc, inv_mul_cancel₀ (h x), mul_one, ← mul_assoc, inv_mul_cancel₀ (h x),
    one_mul]

theorem twistForm_twistForm_inv {M : Type*} {u : M → ℍ[ℝ]} (h : ∀ x, u x ≠ 0) (x : M)
    (a : FormSpace) : twistForm u x (twistForm (fun y => (u y)⁻¹) x a) = a := by
  have h1 := twistForm_inv_twistForm (fun x => inv_ne_zero (h x)) x a
  simpa only [inv_inv] using h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {u : M → ℍ[ℝ]}

theorem contMDiffAt_twistForm {x : M} (hu : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x) (h0 : u x ≠ 0) :
    ContMDiffAt I 𝓘(ℝ, FormSpace →L[ℝ] FormSpace) ∞ (twistForm u) x := by
  have h1 : ContDiffAt ℝ ∞ Inv.inv (u x) := by
    simpa [Ring.inverse_eq_inv'] using contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 (u x) h0)
  have h2 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => (u y)⁻¹) x := h1.comp_contMDiffAt hu
  have h3 : ContDiff ℝ ∞ mapForm := isBoundedLinearMap_mapForm.contDiff
  exact h3.comp_contMDiffAt
    (((ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ]).contDiff.comp_contMDiffAt hu).clm_apply h2)

/-- **The derivative of the conjugation.** -/
theorem frameDeriv_twistForm {x : M} (hu : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x) (h0 : u x ≠ 0)
    (k : Fin 4) : frameDeriv e k (twistForm u) x =
      (mapForm (bracketWith (frameDeriv e k u x * (u x)⁻¹))).comp (twistForm u x) := by
  have hd := hu.mdifferentiableAt (by simp)
  have hi : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => (u y)⁻¹) x :=
    (hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_inv' (𝕜 := ℝ) h0)).comp x hd.hasMFDerivAt
      |>.mdifferentiableAt
  ext a i : 2
  have h1 := frameDeriv_clm_apply e k ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).comp
    (ContinuousLinearMap.apply ℝ FormSpace a))
    ((contMDiffAt_twistForm hu h0).mdifferentiableAt (by simp))
  have h3 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => u y * a i) x :=
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (a i)).differentiableAt.mdifferentiableAt.comp x hd
  have h2 : frameDeriv e k (fun y => u y * a i * (u y)⁻¹) x =
      u x * a i * frameDeriv e k (fun y => (u y)⁻¹) x +
        frameDeriv e k (fun y => u y * a i) x * (u x)⁻¹ := frameDeriv_fun_mul e k h3 hi
  have h3 : frameDeriv e k (fun y => u y * a i) x = frameDeriv e k u x * a i :=
    frameDeriv_clm_apply e k ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (a i)) hd
  refine h1.symm.trans (h2.trans ?_)
  rw [h3, frameDeriv_inv hd h0]
  simp only [ContinuousLinearMap.comp_apply, mapForm_apply, twistForm_apply, bracketWith_apply]
  have h4 : ∀ v : ℍ[ℝ], (u x)⁻¹ * (u x * v) = v := fun v => by
    rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  simp only [mul_assoc, h4]
  noncomm_ring

theorem norm_frameDeriv_twistForm_le {x : M} (hu : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x)
    (h1 : ‖u x‖ = 1) (k : Fin 4) :
    ‖frameDeriv e k (twistForm u) x‖ ≤ 2 * ‖frameDeriv e k u x‖ := by
  have h0 : u x ≠ 0 := norm_ne_zero_iff.1 (h1 ▸ one_ne_zero)
  have h2 : ‖frameDeriv e k u x * (u x)⁻¹‖ = ‖frameDeriv e k u x‖ := by
    rw [norm_mul, norm_inv, h1, inv_one, mul_one]
  rw [frameDeriv_twistForm hu h0, ← h2]
  generalize frameDeriv e k u x * (u x)⁻¹ = b
  have h3 : ‖bracketWith b‖ ≤ 2 * ‖b‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [bracketWith_apply]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_mul, norm_mul, mul_comm ‖v‖, ← two_mul, mul_assoc]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
  rw [ContinuousLinearMap.comp_apply]
  refine (norm_mapForm_apply_le _ _).trans ?_
  rw [norm_twistForm_apply h1]
  gcongr

/-- Conjugation carries the deformation operator of a connection to that of its transform, where the
function is smooth and not zero. -/
theorem deformation_twistForm_of_ne_zero [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ)
    (A : Fin 4 → M → ℍ[ℝ]) {x : M} (hu : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x) (h0 : u x ≠ 0)
    (v : FormSpace) (w : Fin 4 → FormSpace) :
    ∑ k, deformationSymbol k (twistForm u x (w k) + frameDeriv e k (twistForm u) x v) +
        deformationPotential he (gaugeTransform e (fun y => (u y)⁻¹) A) x (twistForm u x v) =
      twistForm u x (∑ k, deformationSymbol k (w k) + deformationPotential he A x v) := by
  set B : FormSpace := WithLp.toLp 2 fun i => frameDeriv e i u x * (u x)⁻¹
  have hA : WithLp.toLp 2 (fun i => gaugeTransform e (fun y => (u y)⁻¹) A i x) =
      twistForm u x (WithLp.toLp 2 fun i => A i x) - B := by
    ext i : 1
    simp only [gaugeTransform, frameDeriv_inv (hu.mdifferentiableAt (by simp)) h0,
      inv_inv, B, PiLp.sub_apply, twistForm_apply]
    rw [mul_neg, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h0, one_mul, sub_eq_add_neg]
  have hpot : ∀ a, deformationPotential he 0 x (twistForm u x a) =
      twistForm u x (deformationPotential he 0 x a) := fun a => by
    ext i : 1
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [deformationPotential_apply_zero, Ring.lie_def, Finset.mul_sum, Finset.sum_mul]
    · simp only [deformationPotential_apply_succ, twistForm_apply, selfDual, Pi.zero_apply,
        Ring.lie_def, zero_mul, mul_zero, sub_self, zero_sub, Finset.mul_sum, Finset.sum_mul,
        mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]
  simp only [deformationPotential_eq he A, deformationPotential_eq he (gaugeTransform _ _ _), hA,
    add_apply, map_add, map_sub, sub_apply, hpot, formBracket_twistForm h0, map_sum,
    frameDeriv_twistForm hu h0, Finset.sum_add_distrib]
  have h1 : ∀ k, deformationSymbol k (twistForm u x (w k)) =
      twistForm u x (deformationSymbol k (w k)) := fun k => deformationSymbol_mapForm _ k _
  have h2 : ∑ k, deformationSymbol k ((mapForm (bracketWith (frameDeriv e k u x * (u x)⁻¹))).comp
      (twistForm u x) v) = formBracket B (twistForm u x v) := (formBracket_eq_sum B _).symm
  simp only [h1, h2]
  abel

variable (hu : u ∈ gaugeGroup I q)

include hu

theorem contMDiff_twistForm : ContMDiff I 𝓘(ℝ, FormSpace →L[ℝ] FormSpace) ∞ (twistForm u) :=
  fun x => contMDiffAt_twistForm (hu.1 x) (ne_zero_of_mem_gaugeGroup hu x)

/-- The inverse of a gauge transformation with bounded derivatives. -/
theorem exists_norm_frameDeriv_inv_le (hd : ∃ C, ∀ i x, ‖frameDeriv e i u x‖ ≤ C) :
    ∃ C, ∀ i x, ‖frameDeriv e i (fun y => (u y)⁻¹) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hd
  refine ⟨C, fun i x => ?_⟩
  rw [frameDeriv_inv (hu.1.mdifferentiableAt (by simp)) (ne_zero_of_mem_gaugeGroup hu x), norm_neg,
    norm_mul, norm_mul, norm_inv, hu.2.1, inv_one, one_mul, mul_one]
  exact hC i x

/-- Conjugation by a gauge transformation with bounded derivatives acts on jets. -/
theorem isBoundedField_twistForm (hd : ∃ C, ∀ i x, ‖frameDeriv e i u x‖ ≤ C) :
    IsBoundedField e (twistForm u) := by
  obtain ⟨C, hC⟩ := hd
  have h1 : ∀ x, ‖twistForm u x‖ ≤ 1 := fun x =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
      rw [norm_twistForm_apply (hu.2.1 x), one_mul]
  refine ⟨contMDiff_twistForm hu, max 1 (2 * C), fun x => ⟨(h1 x).trans (le_max_left _ _),
    fun i => le_trans ?_ (le_max_right _ _)⟩⟩
  exact (norm_frameDeriv_twistForm_le (hu.1 x) (hu.2.1 x) i).trans
    (mul_le_mul_of_nonneg_left (hC i x) zero_le_two)

/-- Conjugation by a gauge transformation is compatible with the action of the group. -/
theorem isTwistedField_twistForm :
    IsTwistedField (twistForm u) (twistForm q) imaginaryForms (twistForm q) imaginaryForms where
  mem x a ha i := by
    rw [twistForm_apply, re_mul_comm, ← mul_assoc, inv_mul_cancel₀ (ne_zero_of_mem_gaugeGroup hu x),
      one_mul]
    exact ha i
  smul g x a := by
    ext i : 1
    simp only [twistForm_apply]
    rw [← mul_assoc, ← mul_assoc, hu.2.2 g x, mul_assoc _ (q g)⁻¹, ← mul_inv_rev, hu.2.2 g x,
      mul_inv_rev]
    simp only [mul_assoc]

variable [IsManifold I ∞ M]

/-- **Conjugation carries the deformation operator of a connection to that of its transform.** -/
theorem deformation_twistForm (he : IsLocalFrameOn I E ∞ e univ) (A : Fin 4 → M → ℍ[ℝ]) (x : M)
    (v : FormSpace) (w : Fin 4 → FormSpace) :
    ∑ k, deformationSymbol k (twistForm u x (w k) + frameDeriv e k (twistForm u) x v) +
        deformationPotential he (gaugeTransform e (fun y => (u y)⁻¹) A) x (twistForm u x v) =
      twistForm u x (∑ k, deformationSymbol k (w k) + deformationPotential he A x v) :=
  deformation_twistForm_of_ne_zero he A (hu.1 x) (ne_zero_of_mem_gaugeGroup hu x) v w

omit hu in
/-- **Gauge transformations between bounded forms have bounded derivatives.** -/
theorem exists_norm_frameDeriv_le [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] (hu : u ∈ gaugeGroup I q) {A₀ : Fin 4 → M → ℍ[ℝ]}
    (hA₀ : ∃ C, ∀ i x, ‖A₀ i x‖ ≤ C) (h : IsNear e (gaugeTransform e u A₀) A₀) :
    ∃ C, ∀ i x, ‖frameDeriv e i u x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hA₀
  obtain ⟨D, hD⟩ := h.exists_norm_le
  refine ⟨D + C + C, fun i x => ?_⟩
  have h0 := ne_zero_of_mem_gaugeGroup hu x
  have h1 : frameDeriv e i u x = u x * gaugeTransform e u A₀ i x - A₀ i x * u x := by
    rw [gaugeTransform, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h0,
      one_mul, one_mul, add_sub_cancel_left]
  have h2 : ‖gaugeTransform e u A₀ i x - A₀ i x‖ ≤ D :=
    (PiLp.norm_apply_le (toForm (gaugeTransform e u A₀ - A₀) x) i).trans (hD x)
  rw [h1]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, hu.2.1, one_mul, mul_one]
  refine add_le_add ?_ (hC i x)
  have h3 := norm_add_le (gaugeTransform e u A₀ i x - A₀ i x) (A₀ i x)
  rw [sub_add_cancel] at h3
  exact h3.trans (add_le_add h2 (hC i x))

end FurtherProofs.PropertyP
