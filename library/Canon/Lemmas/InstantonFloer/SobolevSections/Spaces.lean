/-
The weighted spaces of sections over the cylinder on the 3-sphere as vector spaces, and the
linearity of the closure of an operator.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.Classes

/-!
# Linear structure of the weighted spaces

For data whose pointwise norms are given by positive quadratic forms, the weighted spaces of square
integrable sections are vector spaces.  An operator that is linear on the smooth sections with
compact support has a linear closure as soon as the zero section has only the image zero.

## Main results

* `SingularInstanton.SobolevData.IsQuadratic`: data with a pointwise norm of this kind.
* `SingularInstanton.SobolevData.IsQuadratic.squareSubmodule`: the square integrable sections.
* `SingularInstanton.SobolevData.IsTestOperator`: the operators given on smooth sections with
  compact support.
* `SingularInstanton.SobolevData.isLinearMap_extend`: the closure of an operator is linear.
-/

open scoped Quaternion ContDiff Topology
open MeasureTheory Filter

noncomputable section

namespace SingularInstanton

namespace SobolevData

variable (S : SobolevData) {N : PairPath → ℝ → ℍ[ℝ] → ℝ} {ε : ℝ}

/-- The integrand of the square of the norm of `u`, without the weight. -/
def energy (N : PairPath → ℝ → ℍ[ℝ] → ℝ) (u : PairPath) (p : ℝ × EuclideanSpace ℝ (Fin 4)) : ℝ :=
  S.density p.1 (toQuaternion p.2) * N u p.1 (toQuaternion p.2) ^ 2

/-- The class `u` vanishes off the open part. -/
def IsSupported (u : SectionClass) : Prop :=
  ∀ᵐ p ∂cylinderMeasure, toQuaternion p.2 ∉ S.slice p.1 → u p = 0

/-- The integrand for the pointwise norm `N` is a positive quadratic form in the value at each
point of the open part, measurable and locally equivalent to the square of the norm there. -/
structure IsQuadratic (N : PairPath → ℝ → ℍ[ℝ] → ℝ) : Prop where
  congr : ∀ {u w : PairPath} {p}, valueAt u p = valueAt w p → S.energy N u p = S.energy N w p
  zero : ∀ p, S.energy N 0 p = 0
  nonneg : ∀ (u : PairPath) p, toQuaternion p.2 ∈ S.slice p.1 → 0 ≤ S.energy N u p
  add_le : ∀ (u w : PairPath) p, toQuaternion p.2 ∈ S.slice p.1 →
    S.energy N (u + w) p ≤ 2 * S.energy N u p + 2 * S.energy N w p
  smul : ∀ (c : ℝ) (u : PairPath) p, toQuaternion p.2 ∈ S.slice p.1 →
    S.energy N (c • u) p = c ^ 2 * S.energy N u p
  aemeasurable : ∀ u : SectionClass, S.IsSupported u →
    AEMeasurable (S.energy N (ofClass u)) cylinderMeasure
  bounds : ∀ K : Set (ℝ × ℍ[ℝ]), IsCompact K → (∀ q ∈ K, q.2 ∈ S.slice q.1) →
    ∃ c > 0, ∃ C : ℝ, ∀ (u : PairPath) (p : ℝ × EuclideanSpace ℝ (Fin 4)),
      (p.1, toQuaternion p.2) ∈ K →
        c * ‖valueAt u p‖ ^ 2 ≤ S.energy N u p ∧ S.energy N u p ≤ C * ‖valueAt u p‖ ^ 2

variable {S}

/-- The norm as an integral of the energy. -/
theorem normSq_eq (N : PairPath → ℝ → ℍ[ℝ] → ℝ) (ε : ℝ) (u : SectionClass) :
    S.normSq N ε u = ∫⁻ p, ENNReal.ofReal (Real.exp (2 * ε * p.1) * S.energy N (ofClass u) p)
      ∂cylinderMeasure := by
  simp only [normSq, energy, mul_assoc]

theorem IsSupported.add_smul {u w : SectionClass} (hu : S.IsSupported u) (hw : S.IsSupported w)
    (c : ℝ) : S.IsSupported (u + c • w) := by
  filter_upwards [hu, hw, AEEqFun.coeFn_add u (c • w), AEEqFun.coeFn_smul c w] with p h1 h2 h3 h4 hp
  rw [h3, Pi.add_apply, h4, Pi.smul_apply, h1 hp, h2 hp, smul_zero, add_zero]

theorem isSupported_zero : S.IsSupported 0 :=
  AEEqFun.coeFn_zero.mono fun p hp _ => by rw [hp]; rfl

namespace IsQuadratic

variable (h : S.IsQuadratic N)
include h

/-- The values of a sum of classes have the energy of the sum of the representatives. -/
theorem energy_add_smul (u w : SectionClass) (c : ℝ) :
    S.energy N (ofClass (u + c • w)) =ᵐ[cylinderMeasure]
      S.energy N (ofClass u + c • ofClass w) := by
  filter_upwards [AEEqFun.coeFn_add u (c • w), AEEqFun.coeFn_smul c w] with p h3 h4
  refine h.congr ?_
  rw [valueAt_ofClass, h3, Pi.add_apply, h4, Pi.smul_apply, valueAt_add, valueAt_smul,
    Pi.add_apply, Pi.smul_apply, valueAt_ofClass, valueAt_ofClass]

/-- A class that vanishes off the open part has no energy there. -/
theorem energy_eq_zero {u : SectionClass} (hu : S.IsSupported u) :
    ∀ᵐ p ∂cylinderMeasure, toQuaternion p.2 ∉ S.slice p.1 → S.energy N (ofClass u) p = 0 := by
  filter_upwards [hu] with p hp hn
  rw [← h.zero p]
  exact h.congr (by rw [valueAt_ofClass, hp hn, valueAt_zero, Pi.zero_apply])

/-- The square of the norm of a combination. -/
theorem normSq_add_smul_le {u w : SectionClass} (hu : S.IsSupported u) (hw : S.IsSupported w)
    (c ε : ℝ) : S.normSq N ε (u + c • w) ≤
      ENNReal.ofReal 2 * S.normSq N ε u + ENNReal.ofReal (2 * c ^ 2) * S.normSq N ε w := by
  have hm : AEMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
      ENNReal.ofReal (Real.exp (2 * ε * p.1) * S.energy N (ofClass u) p)) cylinderMeasure :=
    ((by fun_prop : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
      Real.exp (2 * ε * p.1)).aemeasurable.mul (h.aemeasurable u hu)).ennreal_ofReal
  rw [normSq_eq, normSq_eq, normSq_eq, ← lintegral_const_mul'' _ hm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left' (hm.const_mul (ENNReal.ofReal 2))]
  refine lintegral_mono_ae ?_
  filter_upwards [h.energy_add_smul u w c, h.energy_eq_zero (hu.add_smul hw c)] with p h1 h2
  by_cases hp : toQuaternion p.2 ∈ S.slice p.1
  · have e0 := Real.exp_pos (2 * ε * p.1)
    have hu0 := h.nonneg (ofClass u) p hp
    have hw0 := h.nonneg (ofClass w) p hp
    have key := h.add_le (ofClass u) (c • ofClass w) p hp
    rw [h.smul c _ p hp] at key
    rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), h1]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_le_mul_of_nonneg_left key e0.le]
  · rw [h2 hp, mul_zero, ENNReal.ofReal_zero]
    exact bot_le

/-- The square of the norm of the zero class. -/
theorem normSq_zero (ε : ℝ) : S.normSq N ε 0 = 0 := by
  rw [normSq_eq]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [AEEqFun.coeFn_zero (α := ℝ × EuclideanSpace ℝ (Fin 4))
    (β := ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) (μ := cylinderMeasure)] with p hp
  have e : S.energy N (ofClass 0) p = 0 :=
    (h.congr (w := 0) (by rw [valueAt_ofClass, hp]; rfl)).trans (h.zero p)
  rw [e, mul_zero, ENNReal.ofReal_zero]

/-- The square integrable sections form a vector space. -/
theorem add_smul_mem {u w : SectionClass} (hu : u ∈ S.squareIntegrable N ε)
    (hw : w ∈ S.squareIntegrable N ε) (c : ℝ) : u + c • w ∈ S.squareIntegrable N ε := by
  refine ⟨?_, (h.normSq_add_smul_le (hu.1.mono fun _ hp => hp.2.2)
    (hw.1.mono fun _ hp => hp.2.2) c ε).trans_lt (ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw.2⟩)⟩
  filter_upwards [hu.1, hw.1, AEEqFun.coeFn_add u (c • w), AEEqFun.coeFn_smul c w]
    with p h1 h2 h3 h4
  rw [h3, Pi.add_apply, h4, Pi.smul_apply]
  refine ⟨by simp [h1.1, h2.1], fun a => by simp [h1.2.1 a, h2.2.1 a], fun hn => ?_⟩
  rw [h1.2.2 hn, h2.2.2 hn, smul_zero, add_zero]

/-- The zero class is square integrable. -/
theorem zero_mem (ε : ℝ) : (0 : SectionClass) ∈ S.squareIntegrable N ε := by
  refine ⟨?_, by rw [h.normSq_zero]; exact ENNReal.zero_lt_top⟩
  filter_upwards [AEEqFun.coeFn_zero (α := ℝ × EuclideanSpace ℝ (Fin 4))
    (β := ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) (μ := cylinderMeasure)] with p hp
  rw [hp]
  exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- The vector space of square integrable sections. -/
def squareSubmodule (ε : ℝ) : Submodule ℝ SectionClass where
  carrier := S.squareIntegrable N ε
  zero_mem' := h.zero_mem ε
  add_mem' {u w} hu hw := by
    have e := h.add_smul_mem hu hw 1
    rwa [one_smul ℝ w] at e
  smul_mem' c u hu := by
    have e := h.add_smul_mem (h.zero_mem ε) hu c
    rwa [zero_add] at e

end IsQuadratic

variable (S)

/-- The operator `D` is given on the smooth sections with compact support: it is linear there, and
its values are measurable and vanish off the open part. -/
structure IsTestOperator (D : PairPath → PairPath) : Prop where
  map_add_smul : ∀ φ ∈ S.testSections, ∀ ψ ∈ S.testSections, ∀ c : ℝ,
    D (φ + c • ψ) = D φ + c • D ψ
  measurable : ∀ φ ∈ S.testSections, AEStronglyMeasurable (valueAt (D φ)) cylinderMeasure
  supported : ∀ φ ∈ S.testSections, ∀ p, toQuaternion p.2 ∉ S.slice p.1 → valueAt (D φ) p = 0

variable {S}

/-- Smooth sections with compact support form a vector space. -/
theorem add_smul_mem_testSections {φ ψ : PairPath} (hφ : φ ∈ S.testSections)
    (hψ : ψ ∈ S.testSections) (c : ℝ) : φ + c • ψ ∈ S.testSections := by
  obtain ⟨h1, h2, h3, K, hK, hKS, h4⟩ := hφ
  obtain ⟨h1', h2', h3', K', hK', hKS', h4'⟩ := hψ
  refine ⟨h1.add (h1'.const_smul c), fun a => (h2 a).add ((h2' a).const_smul c), fun t x => ?_,
    K ∪ K', hK.union hK', fun p hp => hp.elim (hKS p) (hKS' p), fun t x hx => ?_⟩
  · simp [(h3 t x).1, (h3' t x).1, (h3 t x).2, (h3' t x).2]
  · rw [Set.mem_union, not_or] at hx
    obtain ⟨e1, e2⟩ := h4 t x hx.1
    obtain ⟨e1', e2'⟩ := h4' t x hx.2
    simp [e1, e2, e1', e2']

/-- Almost every point of the cylinder has norm one. -/
theorem ae_norm_eq_one : ∀ᵐ p ∂cylinderMeasure, ‖toQuaternion p.2‖ = 1 := by
  have hS : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin 4) | ‖toQuaternion p.2‖ = 1} :=
    (isClosed_eq (continuous_toQuaternion.comp continuous_snd).norm continuous_const).measurableSet
  rw [cylinderMeasure]
  refine (Measure.measure_prod_null hS.compl).2 (Eventually.of_forall fun t => ?_)
  show Measure.map _ _ _ = 0
  have he : (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) ⁻¹'
      (Prod.mk t ⁻¹' {p | ‖toQuaternion p.2‖ = 1}ᶜ) = ∅ := by
    ext x
    simpa using norm_toQuaternion (x : EuclideanSpace ℝ (Fin 4))
  rw [Measure.map_apply measurable_subtype_coe (measurable_prodMk_left (x := t) hS.compl), he,
    measure_empty]

/-- A smooth section with compact support is measurable. -/
theorem aestronglyMeasurable_of_test {φ : PairPath} (hφ : φ ∈ S.testSections) :
    AEStronglyMeasurable (valueAt φ) cylinderMeasure := by
  set U : Set (ℝ × EuclideanSpace ℝ (Fin 4)) := {p | toQuaternion p.2 ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun (continuous_toQuaternion.comp continuous_snd) continuous_const
  have hc : ∀ {f : ℝ × ℍ[ℝ] → ℍ[ℝ]}, ContDiffOn ℝ ∞ f {p | p.2 ≠ 0} →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => f (p.1, toQuaternion p.2)) U :=
    fun hf => hf.continuousOn.comp
      (continuous_fst.prodMk (continuous_toQuaternion.comp continuous_snd)).continuousOn
      fun p hp => hp
  have h0 : ∀ᵐ p ∂cylinderMeasure, p ∈ U := ae_norm_eq_one.mono fun p hp h0 => by
    simp [h0] at hp
  have hm : AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
      ((φ p.1).1 (‖toQuaternion p.2‖⁻¹ • toQuaternion p.2),
        fun a => (φ p.1).2 a (‖toQuaternion p.2‖⁻¹ • toQuaternion p.2))) cylinderMeasure := by
    have e := ((hc hφ.1).prodMk (continuousOn_pi.2 fun a => hc (hφ.2.1 a))).aestronglyMeasurable
      (μ := cylinderMeasure) hU.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem h0] at e
  refine hm.congr (ae_norm_eq_one.mono fun p hp => ?_)
  simp [valueAt, hp]

/-- A smooth section with compact support vanishes off the open part. -/
theorem valueAt_eq_zero_of_test {φ : PairPath} (hφ : φ ∈ S.testSections)
    {p : ℝ × EuclideanSpace ℝ (Fin 4)} (hp : toQuaternion p.2 ∉ S.slice p.1) :
    valueAt φ p = 0 := by
  obtain ⟨-, -, -, K, -, hK, h0⟩ := hφ
  obtain ⟨h1, h2⟩ := h0 p.1 (toQuaternion p.2) fun h => hp (hK _ h)
  exact Prod.ext h1 (funext h2)

/-- A measurable path that vanishes off the open part has a class that does. -/
theorem isSupported_toClass {u : PairPath} (hu : AEStronglyMeasurable (valueAt u) cylinderMeasure)
    (h0 : ∀ p, toQuaternion p.2 ∉ S.slice p.1 → valueAt u p = 0) : S.IsSupported (toClass u) :=
  (coeFn_toClass hu).mono fun p hp hn => by rw [hp, h0 p hn]

theorem isSupported_of_mem {u : SectionClass} (hu : u ∈ S.squareIntegrable N ε) :
    S.IsSupported u := hu.1.mono fun _ hp => hp.2.2

/-- Differences from smooth sections with compact support vanish off the open part. -/
theorem IsSupported.sub {u w : SectionClass} (hu : S.IsSupported u) (hw : S.IsSupported w) :
    S.IsSupported (u - w) := by
  have e := hu.add_smul hw (-1)
  rwa [show u + (-1 : ℝ) • w = u - w by module] at e

/-- Limits in the weighted norm add up. -/
theorem IsQuadratic.tendsto_add_smul (h : S.IsQuadratic N) {a b : ℕ → SectionClass}
    {u w : SectionClass} (ha : ∀ n, S.IsSupported (a n)) (hb : ∀ n, S.IsSupported (b n))
    (hu : S.IsSupported u) (hw : S.IsSupported w)
    (h1 : Tendsto (fun n => S.normSq N ε (a n - u)) atTop (𝓝 0))
    (h2 : Tendsto (fun n => S.normSq N ε (b n - w)) atTop (𝓝 0)) (c : ℝ) :
    Tendsto (fun n => S.normSq N ε (a n + c • b n - (u + c • w))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n => ENNReal.ofReal 2 * S.normSq N ε (a n - u) +
      ENNReal.ofReal (2 * c ^ 2) * S.normSq N ε (b n - w)) ?_ (fun _ => bot_le) fun n => ?_
  · have e := (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal 2) h1
      (Or.inr ENNReal.ofReal_ne_top)).add (ENNReal.Tendsto.const_mul
        (a := ENNReal.ofReal (2 * c ^ 2)) h2 (Or.inr ENNReal.ofReal_ne_top))
    rwa [mul_zero, mul_zero, add_zero] at e
  · refine le_of_eq_of_le ?_ (h.normSq_add_smul_le ((ha n).sub hu) ((hb n).sub hw) c ε)
    congr 1
    module

section Closure

variable {D : PairPath → PairPath} (hN : S.IsQuadratic S.norm) (hV : S.IsQuadratic S.valueNorm)
  (hD : S.IsTestOperator D)
include hN hV hD

/-- Images under the closure of an operator add up. -/
theorem IsImage.add_smul {u w u' w' : SectionClass} (h : S.IsImage D ε u w)
    (h' : S.IsImage D ε u' w') (c : ℝ) : S.IsImage D ε (u + c • u') (w + c • w') := by
  obtain ⟨hu, hw, φ, hφ, h1, h2⟩ := h
  obtain ⟨hu', hw', φ', hφ', h1', h2'⟩ := h'
  refine ⟨hN.add_smul_mem hu hu' c, hV.add_smul_mem hw hw' c, fun n => φ n + c • φ' n,
    fun n => add_smul_mem_testSections (hφ n) (hφ' n) c, ?_, ?_⟩
  · refine (hN.tendsto_add_smul (fun n => isSupported_toClass (aestronglyMeasurable_of_test (hφ n))
      fun p => valueAt_eq_zero_of_test (hφ n)) (fun n => isSupported_toClass
      (aestronglyMeasurable_of_test (hφ' n)) fun p => valueAt_eq_zero_of_test (hφ' n))
      (isSupported_of_mem hu) (isSupported_of_mem hu') h1 h1' c).congr fun n => ?_
    rw [toClass_add_smul (aestronglyMeasurable_of_test (hφ n))
      (aestronglyMeasurable_of_test (hφ' n))]
  · refine (hV.tendsto_add_smul (fun n => isSupported_toClass (hD.measurable _ (hφ n))
      (hD.supported _ (hφ n))) (fun n => isSupported_toClass (hD.measurable _ (hφ' n))
      (hD.supported _ (hφ' n))) (isSupported_of_mem hw) (isSupported_of_mem hw') h2 h2' c).congr
      fun n => ?_
    rw [hD.map_add_smul _ (hφ n) _ (hφ' n), toClass_add_smul (hD.measurable _ (hφ n))
      (hD.measurable _ (hφ' n))]

/-- The image of the zero section. -/
theorem isImage_zero (ε : ℝ) : S.IsImage D ε 0 0 := by
  have h0 : (0 : PairPath) ∈ S.testSections :=
    ⟨contDiffOn_const, fun _ => contDiffOn_const, fun _ _ => ⟨rfl, fun _ => rfl⟩, ∅,
      isCompact_empty, fun _ h => h.elim, fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩
  have hD0 : D 0 = 0 := by
    have e := hD.map_add_smul 0 h0 0 h0 1
    rw [one_smul, one_smul, add_zero] at e
    exact left_eq_add.1 e
  refine ⟨hN.zero_mem ε, hV.zero_mem ε, fun _ => 0, fun _ => h0, ?_, ?_⟩
  · simp [hN.normSq_zero]
  · simp [hD0, hV.normSq_zero]

/-- The domain of an operator as a vector space. -/
def domainSubmodule (ε : ℝ) : Submodule ℝ SectionClass where
  carrier := S.domain D ε
  zero_mem' := ⟨0, isImage_zero hN hV hD ε⟩
  add_mem' {u u'} := fun ⟨w, h⟩ ⟨w', h'⟩ => ⟨_, by
    have e := IsImage.add_smul hN hV hD h h' 1
    rwa [one_smul ℝ u'] at e⟩
  smul_mem' c u := fun ⟨w, h⟩ => ⟨_, by
    have e := IsImage.add_smul hN hV hD (isImage_zero hN hV hD ε) h c
    rwa [zero_add] at e⟩

variable (hc : ∀ w, S.IsImage D ε 0 w → w = 0)
include hc

/-- The image of a section is its value when the zero section has only the image zero. -/
theorem extend_eq {u w : SectionClass} (h : S.IsImage D ε u w) : S.extend D ε u = w := by
  have hu : ∃! w, S.IsImage D ε u w := ⟨w, h, fun w' h' => by
    have e := IsImage.add_smul hN hV hD h' h (-1)
    rw [show u + (-1 : ℝ) • u = 0 by module] at e
    have e' := hc _ e
    rw [show w' + (-1 : ℝ) • w = w' - w by module] at e'
    exact sub_eq_zero.1 e'⟩
  rw [extend, dif_pos hu]
  exact hu.unique hu.choose_spec.1 h

/-- The closure of an operator is linear when the zero section has only the image zero. -/
theorem isLinearMap_extend :
    IsLinearMap ℝ fun u : domainSubmodule hN hV hD ε => S.extend D ε u where
  map_add := fun ⟨u, w, h⟩ ⟨u', w', h'⟩ => by
    have e := IsImage.add_smul hN hV hD h h' 1
    rw [one_smul ℝ u', one_smul ℝ w'] at e
    exact (extend_eq hN hV hD hc e).trans (congrArg₂ (· + ·) (extend_eq hN hV hD hc h)
      (extend_eq hN hV hD hc h')).symm
  map_smul := fun c ⟨u, w, h⟩ => by
    have e := IsImage.add_smul hN hV hD (isImage_zero hN hV hD ε) h c
    rw [zero_add, zero_add] at e
    exact (extend_eq hN hV hD hc e).trans (congrArg (fun z : SectionClass => c • z)
      (extend_eq hN hV hD hc h)).symm

end Closure

end SobolevData

end SingularInstanton
