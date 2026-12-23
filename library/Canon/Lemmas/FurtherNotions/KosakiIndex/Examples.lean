/-
Examples of operator-valued weights.
-/
import Canon.Lemmas.FurtherNotions.KosakiIndex.Cyclic
import Canon.Lemmas.FurtherNotions.KosakiIndex.Dilation
import Canon.Lemmas.VonNeumann.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Examples of operator-valued weights

## Main results

* `FurtherNotions.kosakiIndex.IsNormalWeight.comp`: the composite of a weight with an expectation.
* `FurtherNotions.kosakiIndex.isOperatorValuedWeight_expectation`: normal faithful conditional
  expectations.
* `FurtherNotions.kosakiIndex.isOperatorValuedWeight_trace`: the trace of all operators.
-/

open scoped InnerProductSpace ENNReal NNReal
open VonNeumannAlgebra

noncomputable section

namespace FurtherNotions.kosakiIndex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A P M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {φ ψ : (H →L[ℂ] H) → ℝ≥0∞}

/-- The positive elements of `M` are in its extended positive part. -/
theorem isExtendedPositive_vectorWeight {x : H →L[ℂ] H} (hx : x ∈ M) (h0 : 0 ≤ x) :
    IsExtendedPositive M fun ξ => vectorWeight ξ x := by
  refine ⟨fun c ξ => vectorWeight_smul_left c ξ x,
    vectorWeight_add_add_vectorWeight_sub h0, (continuous_vectorWeight x).lowerSemicontinuous,
    fun u hu hu' ξ => ?_⟩
  beta_reduce
  rw [← vectorWeight_conj, mul_assoc, mem_commutant_iff.1 hu x hx, ← mul_assoc,
    Unitary.star_mul_self_of_mem hu', one_mul]

/-- For the algebra of all operators the invariance under unitaries is automatic. -/
theorem isExtendedPositive_allOperators {q : H → ℝ≥0∞}
    (h1 : ∀ (c : ℂ) (ξ : H), q (c • ξ) = ‖c‖ₑ ^ 2 * q ξ)
    (h2 : ∀ ξ η : H, q (ξ + η) + q (ξ - η) = 2 * q ξ + 2 * q η) (h3 : LowerSemicontinuous q) :
    IsExtendedPositive (allOperators H) q := by
  refine ⟨h1, h2, h3, fun u hu huu ξ => ?_⟩
  rw [← commutant_scalarOperators, commutant_commutant] at hu
  obtain ⟨c, rfl⟩ := mem_scalarOperators.1 hu
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [map_zero]
  have h4 : ‖c • ξ‖ = ‖ξ‖ := by
    simpa using ContinuousLinearMap.norm_map_of_mem_unitary huu ξ
  rw [norm_smul, mul_eq_right₀ (norm_ne_zero_iff.2 hξ)] at h4
  rw [smul_apply, one_apply_eq_self, h1, ← ofReal_norm, h4, ENNReal.ofReal_one, one_pow, one_mul]

/-- The extended positive part is closed under multiplication by `r` in `[0, ∞]`. -/
theorem IsExtendedPositive.const_mul {q : H → ℝ≥0∞} (hq : IsExtendedPositive M q) (r : ℝ≥0∞) :
    IsExtendedPositive M fun ξ => r * q ξ := by
  refine ⟨fun c ξ => ?_, fun ξ η => ?_, hq.2.2.1.ennreal_const_mul r, fun u hu hu' ξ => ?_⟩ <;>
    beta_reduce
  · rw [hq.1, mul_left_comm]
  · rw [← mul_add, hq.2.1, mul_add, mul_left_comm, mul_left_comm r]
  · rw [hq.2.2.2 u hu hu']

/-- The values at the positive elements of `M` determine whether a function is a weight. -/
theorem IsNormalWeight.congr (hφ : IsNormalWeight M φ) (h : ∀ x ∈ M, 0 ≤ x → φ x = ψ x) :
    IsNormalWeight M ψ := by
  refine ⟨fun x hx y hy hx0 hy0 => ?_, fun r x hx hx0 => ?_, fun s hs h0 hne hdir x hx => ?_⟩
  · rw [← h _ (add_mem hx hy) (add_nonneg hx0 hy0), hφ.map_add hx hy hx0 hy0, h x hx hx0,
      h y hy hy0]
  · have hrx : 0 ≤ (r : ℂ) • x := by
      rw [show (r : ℂ) • x = (r : ℝ) • x from Complex.coe_smul _ _]
      exact smul_nonneg r.coe_nonneg hx0
    rw [← h _ (Subfactor.smul_mem_vonNeumann M _ hx) hrx, hφ.map_smul r hx hx0, h x hx hx0]
  · obtain ⟨y, hy⟩ := hne
    rw [← h x (mem_of_isLUB M hs ⟨y, hy⟩ hdir hx) ((h0 y hy).trans (hx.1 hy)),
      hφ.map_isLUB hs h0 ⟨y, hy⟩ hdir hx]
    exact iSup_congr fun z => iSup_congr fun hz => h z (hs hz) (h0 z hz)

/-- **The composite of a normal weight with a normal expectation** is a normal weight. -/
theorem IsNormalWeight.comp (hφ : IsNormalWeight A φ) (hE : Subfactor.IsExpectation A P E)
    (hn : Subfactor.IsNormalOn P E) : IsNormalWeight P (φ ∘ E) := by
  refine ⟨fun x hx y hy hx0 hy0 => ?_, fun r x hx hx0 => ?_, fun s hs h0 hne hdir x hx => ?_⟩
  · rw [Function.comp_apply, hE.map_add hx hy, hφ.map_add (hE.map_mem hx) (hE.map_mem hy)
      (hE.map_nonneg hx hx0) (hE.map_nonneg hy hy0)]
    rfl
  · rw [Function.comp_apply, hE.map_smul _ hx, hφ.map_smul _ (hE.map_mem hx)
      (hE.map_nonneg hx hx0)]
    rfl
  · rw [Function.comp_apply, hφ.map_isLUB (s := E '' s) ?_ ?_ (hne.image E) ?_
      (hn s hs hne hdir x hx), iSup_image]
    · rfl
    · rintro _ ⟨y, hy, rfl⟩
      exact hE.map_mem (hs hy)
    · rintro _ ⟨y, hy, rfl⟩
      exact hE.map_nonneg (hs hy) (h0 y hy)
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hyw, hzw⟩ := hdir y hy z hz
      exact ⟨E w, ⟨w, hw, rfl⟩, expectation_le_expectation hE (hs hy) (hs hw) hyw,
        expectation_le_expectation hE (hs hz) (hs hw) hzw⟩

/-- A faithful expectation is faithful on positive elements. -/
theorem _root_.Subfactor.IsFaithfulOn.eq_zero (hf : Subfactor.IsFaithfulOn P E) {x : H →L[ℂ] H}
    (hx : x ∈ P) (h0 : 0 ≤ x) (h : E x = 0) : x = 0 := by
  have h1 : CFC.sqrt x * CFC.sqrt x = x := CFC.sqrt_mul_sqrt_self x h0
  rw [← h1, hf _ (sqrt_mem P hx) (by rwa [(CFC.sqrt_nonneg x).isSelfAdjoint.star_eq, h1]), mul_zero]

/-- **A normal faithful conditional expectation is an operator-valued weight.** -/
theorem isOperatorValuedWeight_expectation (hE : Subfactor.IsExpectation A P E)
    (hn : Subfactor.IsNormalOn P E) (hf : Subfactor.IsFaithfulOn P E) :
    IsOperatorValuedWeight A P fun x ξ => vectorWeight ξ (E x) := by
  refine ⟨hE.le, fun x hx h0 => isExtendedPositive_vectorWeight (hE.map_mem hx)
    (hE.map_nonneg hx h0), fun ξ => (isNormalWeight_vectorWeight A ξ).comp hE hn,
    fun a ha x hx h0 ξ => ?_, fun x hx h0 h => hf.eq_zero hx h0 (eq_zero_of_vectorWeight
      (hE.map_nonneg hx h0) (congrFun h)), fun ξ h => ?_⟩
  · beta_reduce
    rw [hE.map_mul_mul (star_mem ha) hx ha, vectorWeight_conj]
  · refine h 1 (one_mem P) ⟨1, fun η => ?_⟩
    beta_reduce
    rw [star_one, one_mul, hE.map_one, vectorWeight_one, ENNReal.coe_one, one_mul]

/-- A sum of normal weights is a normal weight. -/
theorem IsNormalWeight.tsum {ι : Type*} {φ : ι → (H →L[ℂ] H) → ℝ≥0∞}
    (hφ : ∀ i, IsNormalWeight M (φ i)) : IsNormalWeight M fun x => ∑' i, φ i x := by
  refine ⟨fun x hx y hy hx0 hy0 => ?_, fun r x hx hx0 => ?_, fun s hs h0 hne hdir x hx => ?_⟩ <;>
    beta_reduce
  · rw [← ENNReal.tsum_add]
    exact tsum_congr fun i => (hφ i).map_add hx hy hx0 hy0
  · rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun i => (hφ i).map_smul r hx hx0
  · have hsup : ∀ i, φ i x = ⨆ y : s, φ i y := fun i => by
      rw [(hφ i).map_isLUB hs h0 hne hdir hx, iSup_subtype']
    have hmono : ∀ i, ∀ y ∈ s, ∀ z ∈ s, y ≤ z → φ i y ≤ φ i z := fun i y hy z hz hyz =>
      (hφ i).mono (hs hy) (hs hz) (h0 y hy) hyz
    simp only [hsup, iSup_subtype', ENNReal.tsum_eq_iSup_sum]
    rw [iSup_comm]
    refine iSup_congr fun F => ENNReal.finsetSum_iSup fun y z => ?_
    obtain ⟨w, hw, hyw, hzw⟩ := hdir y y.2 z z.2
    exact ⟨⟨w, hw⟩, fun i => ⟨hmono i y y.2 w hw hyw, hmono i z z.2 w hw hzw⟩⟩

/-- A finite multiple of a normal weight is a normal weight. -/
theorem IsNormalWeight.mul_const (hφ : IsNormalWeight M φ) (r : ℝ≥0∞) :
    IsNormalWeight M fun x => φ x * r := by
  refine ⟨fun x hx y hy hx0 hy0 => ?_, fun t x hx hx0 => ?_, fun s hs h0 hne hdir x hx => ?_⟩ <;>
    beta_reduce
  · rw [hφ.map_add hx hy hx0 hy0, add_mul]
  · rw [hφ.map_smul t hx hx0, mul_assoc]
  · simp only [hφ.map_isLUB hs h0 hne hdir hx, ENNReal.iSup_mul]

/-- The identity is the supremum of the projections of finite rank. -/
theorem isLUB_starProjection_finiteDimensional :
    IsLUB {x : H →L[ℂ] H | ∃ K : Submodule ℂ H, ∃ _ : FiniteDimensional ℂ K,
      x = K.starProjection} 1 := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨K, hK, rfl⟩
    exact isStarProjection_starProjection.le_one
  · have hb0 : 0 ≤ b := isStarProjection_starProjection.nonneg.trans (hb ⟨⊥, inferInstance, rfl⟩)
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
    refine ⟨(IsSelfAdjoint.of_nonneg hb0).sub (.one _), fun ξ => ?_⟩
    have h1 := ((ContinuousLinearMap.le_def _ _).1
      (hb ⟨ℂ ∙ ξ, inferInstance, rfl⟩)).re_inner_nonneg_left ξ
    rw [sub_apply, Submodule.starProjection_eq_self_iff.2 (Submodule.mem_span_singleton_self ξ)]
      at h1
    exact h1

/-- The values at the positive elements of `P` determine an operator-valued weight. -/
theorem IsOperatorValuedWeight.congr {S T : (H →L[ℂ] H) → H → ℝ≥0∞}
    (hT : IsOperatorValuedWeight A P T) (h : ∀ x ∈ P, 0 ≤ x → T x = S x) :
    IsOperatorValuedWeight A P S := by
  refine ⟨hT.1, fun x hx h0 => h x hx h0 ▸ hT.2.1 x hx h0, fun ξ => (hT.2.2.1 ξ).congr
    fun x hx h0 => congrFun (h x hx h0) ξ, fun a ha x hx h0 ξ => ?_,
    fun x hx h0 h1 => hT.2.2.2.2.1 x hx h0 ((h x hx h0).trans h1), fun ξ h1 =>
      hT.2.2.2.2.2 ξ fun x hx ⟨r, hr⟩ => h1 x hx ⟨r, fun η => ?_⟩⟩
  · rw [← h x hx h0, ← h _ (mul_mem (mul_mem (star_mem (hT.1 ha)) hx) (hT.1 ha))
      (star_left_conjugate_nonneg h0 a), hT.2.2.2.1 a ha x hx h0]
  · rw [← h _ (mul_mem (star_mem hx) hx) (star_mul_self_nonneg x)]
    exact hr η

/-- **The trace of all operators** is an operator-valued weight to the scalars. -/
theorem isOperatorValuedWeight_trace {ι : Type*} (e : HilbertBasis ι ℂ H) :
    IsOperatorValuedWeight (scalarOperators H) (allOperators H)
      fun x ξ => (∑' i, vectorWeight (e i) x) * ‖ξ‖ₑ ^ 2 := by
  refine ⟨le_allOperators _, fun x _ h0 => ?_, fun ξ => (IsNormalWeight.tsum fun i =>
    isNormalWeight_vectorWeight _ (e i)).mul_const _, fun a ha x _ h0 ξ => ?_, fun x _ h0 h => ?_,
    fun ξ h => ?_⟩
  · simpa only [vectorWeight_one] using
      (isExtendedPositive_vectorWeight (one_mem (scalarOperators H)) zero_le_one).const_mul _
  · obtain ⟨c, rfl⟩ := mem_scalarOperators.1 ha
    simp only [vectorWeight_conj, smul_apply, one_apply_eq_self, vectorWeight_smul_left,
      ENNReal.tsum_mul_left, enorm_smul]
    ring
  · have h1 : ∀ i, x (e i) = 0 := fun i => by
      have h2 := congrFun h (e i)
      have h3 : ‖e i‖ₑ = 1 := by rw [← ofReal_norm, e.orthonormal.1 i, ENNReal.ofReal_one]
      simp only [h3, one_pow, mul_one, Pi.zero_apply, ENNReal.tsum_eq_zero] at h2
      have h4 : CFC.sqrt x * CFC.sqrt x = x := CFC.sqrt_mul_sqrt_self x h0
      have h5 := h2 i
      rw [← h4] at h5 ⊢
      nth_rw 1 [← (CFC.sqrt_nonneg x).isSelfAdjoint.star_eq] at h5
      rw [vectorWeight_star_mul_self, pow_eq_zero_iff two_ne_zero, enorm_eq_zero] at h5
      rw [mul_apply_eq_comp, h5, map_zero]
    refine ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.2 e.dense_span) ?_
    rintro _ ⟨i, rfl⟩
    exact h1 i
  · refine e.repr.map_eq_zero_iff.1 (lp.ext (funext fun i => ?_))
    have h1 := h (InnerProductSpace.rankOne ℂ (e i) (e i)) (mem_allOperators _) ⟨1, fun η => ?_⟩
    · rw [InnerProductSpace.rankOne_apply, smul_eq_zero_iff_left (e.orthonormal.ne_zero i)] at h1
      rw [e.repr_apply_apply, h1]
      rfl
    · refine mul_le_mul_left ((tsum_eq_single i fun j hj => ?_).trans_le ?_) _
      · rw [vectorWeight_star_mul_self, InnerProductSpace.rankOne_apply,
          e.orthonormal.2 hj.symm, zero_smul, enorm_zero, zero_pow two_ne_zero]
      · rw [vectorWeight_star_mul_self, InnerProductSpace.rankOne_apply,
          inner_self_eq_norm_sq_to_K, e.orthonormal.1 i, ← ofReal_norm]
        simp [e.orthonormal.1 i]

end FurtherNotions.kosakiIndex

end
