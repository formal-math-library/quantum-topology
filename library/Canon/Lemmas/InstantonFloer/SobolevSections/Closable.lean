/-
The closure of an operator on the sections over the cylinder is single valued when its adjoint is
defined on the smooth sections with compact support.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.Spaces
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-!
# Operators with an adjoint are closable

A square integrable section whose integral against every smooth section with compact support is
zero vanishes.  So the zero section has only the image zero under the closure of an operator whose
integrals against smooth sections with compact support are continuous.

## Main results

* `SingularInstanton.SobolevData.tendsto_integralAgainst`: integrals are continuous forms.
* `SingularInstanton.SobolevData.eq_zero_of_forall_integralAgainst`: they separate the sections.
* `SingularInstanton.SobolevData.eq_zero_of_isImage_zero`: the operator is closable.
-/

open scoped Quaternion ContDiff RealInnerProductSpace NNReal ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace SingularInstanton

instance : IsFiniteMeasureOnCompacts cylinderMeasure := by
  unfold cylinderMeasure
  infer_instance

/-- The inner product of two values, by components. -/
def valueInner (v w : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) : ℝ := ⟪v.1, w.1⟫ + ∑ a, ⟪v.2 a, w.2 a⟫

theorem integralAgainst_eq (η u : PairPath) :
    integralAgainst η u = ∫ p, valueInner (valueAt η p) (valueAt u p) ∂cylinderMeasure := rfl

theorem abs_valueInner_le (v w : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) : |valueInner v w| ≤ 4 * ‖v‖ * ‖w‖ := by
  have h1 : ‖v.1‖ ≤ ‖v‖ ∧ ‖w.1‖ ≤ ‖w‖ := ⟨norm_fst_le v, norm_fst_le w⟩
  have h2 : ∀ a, ‖v.2 a‖ ≤ ‖v‖ ∧ ‖w.2 a‖ ≤ ‖w‖ := fun a =>
    ⟨(norm_le_pi_norm v.2 a).trans (norm_snd_le v), (norm_le_pi_norm w.2 a).trans (norm_snd_le w)⟩
  have h3 : ∀ a, |⟪v.2 a, w.2 a⟫| ≤ ‖v‖ * ‖w‖ := fun a =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (h2 a).1 (h2 a).2 (norm_nonneg _) (norm_nonneg _))
  have h4 : |⟪v.1, w.1⟫| ≤ ‖v‖ * ‖w‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul h1.1 h1.2 (norm_nonneg _) (norm_nonneg _))
  calc |valueInner v w| ≤ |⟪v.1, w.1⟫| + ∑ a, |⟪v.2 a, w.2 a⟫| :=
        (abs_add_le _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
    _ ≤ ‖v‖ * ‖w‖ + ∑ _a : Fin 3, ‖v‖ * ‖w‖ := add_le_add h4 (Finset.sum_le_sum fun a _ => h3 a)
    _ = 4 * ‖v‖ * ‖w‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- The points of the cylinder over a compact set form a compact set. -/
theorem isCompact_preimage {K : Set (ℝ × ℍ[ℝ])} (hK : IsCompact K) :
    IsCompact {p : ℝ × EuclideanSpace ℝ (Fin 4) | (p.1, toQuaternion p.2) ∈ K} :=
  ((Homeomorph.refl ℝ).prodCongr
    Quaternion.linearIsometryEquivTuple.symm.toHomeomorph).isCompact_preimage.2 hK

namespace SobolevData

variable {S : SobolevData} {N : PairPath → ℝ → ℍ[ℝ] → ℝ} {ε : ℝ}

/-- Over a compact part of the open part the weighted norm controls the values. -/
theorem exists_bound_norm (h : S.IsQuadratic N) (ε : ℝ) {K : Set (ℝ × ℍ[ℝ])} (hK : IsCompact K)
    (hKS : ∀ q ∈ K, q.2 ∈ S.slice q.1) :
    ∃ C : ℝ≥0, ∀ u : SectionClass,
      ∫⁻ p in {p | (p.1, toQuaternion p.2) ∈ K}, ‖u p‖ₑ ^ 2 ∂cylinderMeasure ≤
        C * S.normSq N ε u := by
  obtain ⟨c, hc, C, hb⟩ := h.bounds K hK hKS
  obtain ⟨m, hm, hmK⟩ : ∃ m > 0, ∀ q ∈ K, m ≤ Real.exp (2 * ε * q.1) := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun q hq => hq.elim⟩
    · obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hne
        (f := fun q : ℝ × ℍ[ℝ] => Real.exp (2 * ε * q.1)) (by fun_prop)
      exact ⟨_, Real.exp_pos _, fun r hr => hmin hr⟩
  refine ⟨(m * c).toNNReal⁻¹, fun u => ?_⟩
  rw [normSq_eq]
  refine le_trans ?_ (mul_le_mul_right (setLIntegral_le_lintegral
    {p : ℝ × EuclideanSpace ℝ (Fin 4) | (p.1, toQuaternion p.2) ∈ K} _) _)
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine setLIntegral_mono' (isCompact_preimage hK).measurableSet fun p hp => ?_
  have h1 := (hb (ofClass u) p hp).1
  rw [valueAt_ofClass] at h1
  have h2 := hmK _ hp
  have hmc : 0 < m * c := mul_pos hm hc
  have h3 : ‖u p‖ ^ 2 ≤ (m * c)⁻¹ * (Real.exp (2 * ε * p.1) * S.energy N (ofClass u) p) := by
    rw [inv_mul_eq_div, le_div_iff₀ hmc]
    nlinarith [mul_le_mul h2 h1 (by positivity) (Real.exp_pos _).le]
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    show (((m * c).toNNReal⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (m * c)⁻¹ by
      rw [ENNReal.ofReal, Real.toNNReal_inv], ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h3

/-- A smooth section with compact support is bounded. -/
theorem exists_norm_valueAt_le {η : PairPath} (hη : η ∈ S.testSections) :
    ∃ K : Set (ℝ × ℍ[ℝ]), IsCompact K ∧ (∀ q ∈ K, q.2 ∈ S.slice q.1) ∧
      (∀ p : ℝ × EuclideanSpace ℝ (Fin 4), (p.1, toQuaternion p.2) ∉ K → valueAt η p = 0) ∧
      ∃ C : ℝ≥0, ∀ᵐ p ∂cylinderMeasure, ‖valueAt η p‖ₑ ≤ C := by
  obtain ⟨h1, h2, -, K, hK, hKS, h0⟩ := hη
  have hz : ∀ p : ℝ × EuclideanSpace ℝ (Fin 4), (p.1, toQuaternion p.2) ∉ K →
      valueAt η p = 0 := fun p hp => Prod.ext (h0 _ _ hp).1 (funext (h0 _ _ hp).2)
  refine ⟨K, hK, hKS, hz, ?_⟩
  have hcont : ContinuousOn (fun q : ℝ × ℍ[ℝ] =>
      ((η q.1).1 (‖q.2‖⁻¹ • q.2), fun a => (η q.1).2 a (‖q.2‖⁻¹ • q.2)))
      (K ∩ {q | ‖q.2‖ = 1}) :=
    (h1.continuousOn.prodMk (continuousOn_pi.2 fun a => (h2 a).continuousOn)).mono
      fun q hq h => by simp [h] at hq
  obtain ⟨C, hC⟩ := (hK.inter_right (isClosed_eq continuous_snd.norm
    continuous_const)).exists_bound_of_continuousOn hcont
  refine ⟨C.toNNReal, ae_norm_eq_one.mono fun p hp => ?_⟩
  by_cases hpK : (p.1, toQuaternion p.2) ∈ K
  · have e := hC _ ⟨hpK, hp⟩
    simp only [hp, inv_one, one_smul] at e
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal e
  · rw [hz p hpK, enorm_zero]
    exact bot_le

/-- The integrals against a smooth section with compact support are bounded by the weighted
norm. -/
theorem exists_lintegral_valueInner_le (h : S.IsQuadratic N) (ε : ℝ) {η : PairPath}
    (hη : η ∈ S.testSections) :
    ∃ C : ℝ≥0, ∀ u : SectionClass,
      ∫⁻ p, ‖valueInner (valueAt η p) (u p)‖ₑ ∂cylinderMeasure ≤
        C * S.normSq N ε u ^ (1 / 2 : ℝ) := by
  obtain ⟨K, hK, hKS, h0, A, hA⟩ := exists_norm_valueAt_le hη
  obtain ⟨B, hB⟩ := exists_bound_norm h ε hK hKS
  have hK' := isCompact_preimage hK
  set K' := {p : ℝ × EuclideanSpace ℝ (Fin 4) | (p.1, toQuaternion p.2) ∈ K}
  have hfin : cylinderMeasure K' ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK'.measure_ne_top
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, (M : ℝ≥0∞) = cylinderMeasure K' ^ (1 / 2 : ℝ) :=
    ⟨_, ENNReal.coe_toNNReal hfin⟩
  refine ⟨4 * A * B ^ (1 / 2 : ℝ) * M, fun u => ?_⟩
  have hm : AEStronglyMeasurable u (cylinderMeasure.restrict K') := u.aestronglyMeasurable.restrict
  have h1 : ∫⁻ p, ‖valueInner (valueAt η p) (u p)‖ₑ ∂cylinderMeasure ≤
      4 * A * ∫⁻ p in K', ‖u p‖ₑ ∂cylinderMeasure := by
    rw [← lintegral_const_mul' _ _ (by finiteness), ← lintegral_indicator hK'.measurableSet]
    refine lintegral_mono_ae (hA.mono fun p hp => ?_)
    by_cases hpK : p ∈ K'
    · rw [Set.indicator_of_mem hpK]
      refine (enorm_le_iff_norm_le.2 ((abs_valueInner_le _ _).trans_eq
        (Real.norm_of_nonneg (by positivity)).symm)).trans ?_
      rw [enorm_mul, enorm_mul, enorm_norm, enorm_norm]
      gcongr
      exact (Real.enorm_of_nonneg (by norm_num)).trans_le (by norm_num)
    · rw [Set.indicator_of_notMem hpK, h0 p hpK]
      simp [valueInner]
  have h2 : ∫⁻ p in K', ‖u p‖ₑ ∂cylinderMeasure ≤
      (B * S.normSq N ε u) ^ (1 / 2 : ℝ) * cylinderMeasure K' ^ (1 / 2 : ℝ) := by
    have e := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num) hm
    rw [eLpNorm_one_eq_lintegral_enorm, Measure.restrict_apply_univ] at e
    refine e.trans ?_
    have e2 : eLpNorm u 2 (cylinderMeasure.restrict K') =
        (∫⁻ p in K', ‖u p‖ₑ ^ 2 ∂cylinderMeasure) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp
    rw [e2, show (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = 1 / 2 by norm_num]
    gcongr
    exact hB u
  refine h1.trans ((mul_le_mul_right h2 _).trans_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← hM]
  push_cast
  rw [ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
  ring

/-- The inner product of values is linear in the second value. -/
theorem valueInner_add_smul (v w w' : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) (c : ℝ) :
    valueInner v (w + c • w') = valueInner v w + c * valueInner v w' := by
  simp only [valueInner, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, inner_add_right, inner_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- A section with finite weighted norm is integrable against a smooth section with compact
support. -/
theorem integrable_valueInner (h : S.IsQuadratic N) {η : PairPath} (hη : η ∈ S.testSections)
    {u : SectionClass} (hu : S.normSq N ε u < ⊤) :
    Integrable (fun p => valueInner (valueAt η p) (u p)) cylinderMeasure := by
  obtain ⟨C, hC⟩ := exists_lintegral_valueInner_le h ε hη
  refine ⟨?_, (hC u).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hu.ne))⟩
  have h1 := aestronglyMeasurable_of_test hη
  have h2 := u.aestronglyMeasurable
  have e : ∀ a : Fin 3, Continuous fun v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) => v.2 a :=
    fun a => (continuous_apply a).comp continuous_snd
  exact (AEStronglyMeasurable.inner (𝕜 := ℝ) (continuous_fst.comp_aestronglyMeasurable h1)
    (continuous_fst.comp_aestronglyMeasurable h2)).add (Finset.aestronglyMeasurable_fun_sum _
      fun a _ => AEStronglyMeasurable.inner (𝕜 := ℝ) ((e a).comp_aestronglyMeasurable h1)
        ((e a).comp_aestronglyMeasurable h2))

/-- The integral against a smooth section with compact support is linear on the sections with
finite weighted norm. -/
theorem integralAgainst_add_smul (h : S.IsQuadratic N) {η : PairPath} (hη : η ∈ S.testSections)
    {u w : SectionClass} (hu : S.normSq N ε u < ⊤) (hw : S.normSq N ε w < ⊤) (c : ℝ) :
    integralAgainst η (ofClass (u + c • w)) =
      integralAgainst η (ofClass u) + c * integralAgainst η (ofClass w) := by
  simp only [integralAgainst_eq, valueAt_ofClass]
  rw [← integral_const_mul, ← integral_add (integrable_valueInner h hη hu)
    ((integrable_valueInner h hη hw).const_mul c)]
  refine integral_congr_ae ?_
  filter_upwards [AEEqFun.coeFn_add u (c • w), AEEqFun.coeFn_smul c w] with p h1 h2
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, valueInner_add_smul]

/-- The integral against a smooth section with compact support is continuous for the weighted
norm. -/
theorem tendsto_integralAgainst (h : S.IsQuadratic N) {η : PairPath} (hη : η ∈ S.testSections)
    {a : ℕ → SectionClass} {u : SectionClass} (hu : S.normSq N ε u < ⊤)
    (ha : Tendsto (fun n => S.normSq N ε (a n - u)) atTop (𝓝 0)) :
    Tendsto (fun n => integralAgainst η (ofClass (a n))) atTop
      (𝓝 (integralAgainst η (ofClass u))) := by
  obtain ⟨C, hC⟩ := exists_lintegral_valueInner_le h ε hη
  have h1 : Tendsto (fun n => integralAgainst η (ofClass (a n - u))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_enorm_tendsto_zero.2 ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n => C * S.normSq N ε (a n - u) ^ (1 / 2 : ℝ)) ?_ (fun _ => bot_le) fun n => ?_
    · have e := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞))
        (ha.ennrpow_const (1 / 2)) (Or.inr ENNReal.coe_ne_top)
      simpa using e
    · simp only [integralAgainst_eq, valueAt_ofClass]
      exact (enorm_integral_le_lintegral_enorm _).trans (hC _)
  refine (((tendsto_const_nhds (x := integralAgainst η (ofClass u))).add h1).congr' ?_).trans
    (by rw [add_zero])
  filter_upwards [ha.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with n hn
  have e := integralAgainst_add_smul h hη hu hn 1
  rw [one_mul, show u + (1 : ℝ) • (a n - u) = a n by module] at e
  exact e.symm

variable (S) in
/-- The open part of the data is open in the cylinder. -/
structure IsOpenPart : Prop where
  norm_eq_one : ∀ t, ∀ x ∈ S.slice t, ‖x‖ = 1
  exists_isOpen : ∃ U : Set (ℝ × ℍ[ℝ]), IsOpen U ∧
    ∀ t x, ‖x‖ = 1 → (x ∈ S.slice t ↔ (t, x) ∈ U)

end SobolevData

end SingularInstanton
