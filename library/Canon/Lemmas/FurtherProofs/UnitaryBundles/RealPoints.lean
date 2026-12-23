/-
The real points of the complexification of a compact group.
-/
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Conjugation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Real points of a complexification

A point of the complexification of a compact group that respects the conjugation of functions on the
group is an element of the group.  The translation by it keeps the integrals of the even powers of
the absolute value of a regular function, so its value at a function is at most the supremum over
the group; a sum of squares that vanishes at the point and nowhere on the group contradicts this.

## Main results

* `HopfAlgebra.IsComplexification.exists_eq_of_star`
-/

open Filter MeasureTheory Set TensorProduct Topology WithConv

namespace HopfAlgebra

variable {A : Type*} [CommRing A] [HopfAlgebra ℂ A]

/-- The translates of a regular function are regular. -/
theorem exists_apply_eq_mul (x : WithConv (A →ₐ[ℂ] ℂ)) (a : A) :
    (∃ b : A, ∀ h : WithConv (A →ₐ[ℂ] ℂ), h.ofConv b = (x * h).ofConv a) ∧
      ∃ b : A, ∀ h : WithConv (A →ₐ[ℂ] ℂ), h.ofConv b = (h * x).ofConv a := by
  have h1 : ∀ t : A ⊗[ℂ] A, (∃ b : A, ∀ h : WithConv (A →ₐ[ℂ] ℂ), h.ofConv b =
      Algebra.TensorProduct.lift x.ofConv h.ofConv (fun _ _ => Commute.all _ _) t) ∧
      ∃ b : A, ∀ h : WithConv (A →ₐ[ℂ] ℂ), h.ofConv b =
        Algebra.TensorProduct.lift h.ofConv x.ofConv (fun _ _ => Commute.all _ _) t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨⟨0, fun h => by simp only [map_zero]⟩, 0, fun h => by simp only [map_zero]⟩
    | tmul a b =>
      exact ⟨⟨x.ofConv a • b, fun h => by
        rw [map_smul, smul_eq_mul, Algebra.TensorProduct.lift_tmul]⟩, x.ofConv b • a, fun h => by
        rw [map_smul, smul_eq_mul, Algebra.TensorProduct.lift_tmul, mul_comm]⟩
    | add s t hs ht =>
      obtain ⟨⟨a, ha⟩, a', ha'⟩ := hs
      obtain ⟨⟨b, hb⟩, b', hb'⟩ := ht
      exact ⟨⟨a + b, fun h => by rw [map_add, map_add, ha, hb]⟩, a' + b', fun h => by
        rw [map_add, map_add, ha', hb']⟩
  simp only [AlgHom.convMul_apply]
  exact h1 (Coalgebra.comul a)

namespace IsComplexification

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  {ι : K →* WithConv (A →ₐ[ℂ] ℂ)} (hι : IsComplexification ι) {x : A →ₐ[ℂ] ℂ}
  (hx : ∀ a b, (∀ k, (ι k).ofConv b = star ((ι k).ofConv a)) → x b = star (x a))
include hι hx

/-- A real point of the complexification is bounded by the supremum over the group. -/
theorem norm_apply_le_of_star {a : A} {M : ℝ} (hM : ∀ k, ‖(ι k).ofConv a‖ ≤ M) : ‖x a‖ ≤ M := by
  borelize K
  let μ : Measure K := Measure.haarMeasure ⊤
  have hμ : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  obtain ⟨b, hb⟩ := hι.range_eq.ge (hι.range_eq.le ⟨a, rfl⟩).star
  have hb' : ∀ k, (ι k).ofConv b = star ((ι k).ofConv a) := congrFun hb
  -- the translate by `x` respects conjugation
  have hs : ∀ k, (ι k * toConv x).ofConv b = star ((ι k * toConv x).ofConv a) := fun k => by
    obtain ⟨⟨c, hc⟩, -⟩ := exists_apply_eq_mul (ι k) b
    obtain ⟨⟨d, hd⟩, -⟩ := exists_apply_eq_mul (ι k) a
    rw [← hc, ← hd]
    exact hx d c fun k' => by rw [hc, hd, ← map_mul, hb']
  -- so it keeps the integrals of the even powers of the absolute value
  have hint : ∀ n : ℕ, ∫ k, ‖(ι k⁻¹ * toConv x).ofConv a‖ ^ (2 * n) ∂μ =
      ∫ k, ‖(ι k⁻¹).ofConv a‖ ^ (2 * n) ∂μ := fun n => by
    have h1 := hι.integral_inv_mul_apply μ (toConv x) ((b * a) ^ n)
    have h2 : ∀ z : ℂ, (star z * z) ^ n = ((‖z‖ ^ (2 * n) : ℝ) : ℂ) := fun z => by
      rw [pow_mul, Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.conj_mul']
      rfl
    simp only [map_pow, map_mul, hs, hb', h2] at h1
    exact_mod_cast h1
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1)
  have hcont : Continuous fun k => ‖(ι k⁻¹ * toConv x).ofConv a‖ := by
    obtain ⟨-, c, hc⟩ := exists_apply_eq_mul (toConv x) a
    simp only [← hc]
    exact ((hι.continuous_apply c).comp continuous_inv).norm
  by_contra! hlt
  obtain ⟨r, hMr, hr⟩ := exists_between hlt
  have hU : IsOpen {k | r < ‖(ι k⁻¹ * toConv x).ofConv a‖} := isOpen_lt continuous_const hcont
  have hpos : 0 < μ.real {k | r < ‖(ι k⁻¹ * toConv x).ofConv a‖} :=
    measureReal_def μ _ ▸ ENNReal.toReal_pos (hU.measure_pos μ ⟨1, by simpa using hr⟩).ne'
      (measure_ne_top _ _)
  have hr0 := hM0.trans_lt hMr
  have hle : ∀ n : ℕ, μ.real {k | r < ‖(ι k⁻¹ * toConv x).ofConv a‖} ≤ ((M / r) ^ 2) ^ n :=
    fun n => by
    rw [← pow_mul, div_pow, le_div_iff₀' (pow_pos hr0 _)]
    calc r ^ (2 * n) * μ.real {k | r < ‖(ι k⁻¹ * toConv x).ofConv a‖}
        ≤ r ^ (2 * n) * μ.real {k | r ^ (2 * n) ≤ ‖(ι k⁻¹ * toConv x).ofConv a‖ ^ (2 * n)} := by
          gcongr
          · exact measure_ne_top _ _
          · exact fun h => pow_le_pow_left₀ hr0.le h.le _
      _ ≤ ∫ k, ‖(ι k⁻¹ * toConv x).ofConv a‖ ^ (2 * n) ∂μ :=
          mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => pow_nonneg (norm_nonneg _) _)
            ((hcont.pow _).integrable_of_hasCompactSupport (.of_compactSpace _)) _
      _ ≤ M ^ (2 * n) := by
          rw [hint]
          refine (integral_mono_of_nonneg (.of_forall fun _ => pow_nonneg (norm_nonneg _) _)
            (integrable_const (M ^ (2 * n))) (.of_forall fun k => ?_)).trans_eq (by simp)
          exact pow_le_pow_left₀ (norm_nonneg _) (hM _) _
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg (M / r))
    (pow_lt_one₀ (div_nonneg hM0 hr0.le) ((div_lt_one hr0).2 hMr) two_ne_zero)
  exact hpos.not_ge (ge_of_tendsto' hlim hle)

/-- **The real points of the complexification of a compact group are its elements.** -/
theorem exists_eq_of_star : ∃ k, (ι k).ofConv = x := by
  by_contra! hne
  -- functions that vanish at `x`, but not at a given element
  have h1 : ∀ k, ∃ a : A, x a = 0 ∧ (ι k).ofConv a ≠ 0 := fun k => by
    obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 (hne k)
    exact ⟨a - algebraMap ℂ A (x a), by simp, by simpa [sub_eq_zero] using ha⟩
  choose a ha ha' using h1
  choose b hb using fun k => hι.range_eq.ge (hι.range_eq.le ⟨a k, rfl⟩).star
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover (fun k => {k' | (ι k').ofConv (a k) ≠ 0})
    fun k _ => ((hι.continuous_apply (a k)).isOpen_preimage _ isOpen_ne).mem_nhds (ha' k)
  let f : A := ∑ k ∈ t, b k * a k
  have hf : ∀ k', (ι k').ofConv f = ((∑ k ∈ t, ‖(ι k').ofConv (a k)‖ ^ 2 : ℝ) : ℂ) := fun k' => by
    simp only [f, map_sum, map_mul, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_pow, ← Complex.conj_mul']
    exact congrArg (· * _) (congrFun (hb k) k')
  have hpos : ∀ k', 0 < ∑ k ∈ t, ‖(ι k').ofConv (a k)‖ ^ 2 := fun k' => by
    obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 (ht.2 (mem_univ k'))
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨k, hk, pow_pos (norm_pos_iff.2 h) 2⟩
  have hcont : Continuous fun k' => ∑ k ∈ t, ‖(ι k').ofConv (a k)‖ ^ 2 :=
    continuous_finsetSum _ fun k _ => (hι.continuous_apply (a k)).norm.pow 2
  obtain ⟨k₀, -, h₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcont.continuousOn
  obtain ⟨k₁, -, h₁⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcont.continuousOn
  have hxf : x f = 0 := by simp [f, ha]
  have := hι.norm_apply_le_of_star hx (a := algebraMap ℂ A
    ((∑ k ∈ t, ‖(ι k₁).ofConv (a k)‖ ^ 2 : ℝ) : ℂ) - f)
    (M := (∑ k ∈ t, ‖(ι k₁).ofConv (a k)‖ ^ 2) - ∑ k ∈ t, ‖(ι k₀).ofConv (a k)‖ ^ 2) fun k' => by
      rw [map_sub, AlgHom.commutes, hf, Algebra.algebraMap_self, RingHom.id_apply,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.2 (h₁ (mem_univ k')))]
      exact sub_le_sub_left (h₀ (mem_univ k')) _
  rw [map_sub, AlgHom.commutes, hxf, sub_zero, Algebra.algebraMap_self, RingHom.id_apply,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos k₁)] at this
  linarith [hpos k₀]

end IsComplexification

end HopfAlgebra
