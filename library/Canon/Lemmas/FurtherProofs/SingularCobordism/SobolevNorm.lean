/-
The Sobolev norms of one-forms over a cobordism.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OrderSize
import Canon.Lemmas.FurtherProofs.SingularCobordism.SquareSpaces
import Canon.Lemmas.FurtherProofs.SingularCobordism.TensorReading

/-!
# Sobolev norms over a cobordism

The product `ℝ × S³` with a metric which has cone angle `π` along a surface is a four-orbifold.  The
covariant derivatives of a smooth one-form over the orbifold are those over the complement of the
surface and a sheet.  So the norms of the Sobolev spaces are the same up to constants.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.orderSize_eq`: the covariant derivatives.
* `FurtherProofs.Orbifold.IsCobordism.sobolevNormSq_le`,
  `FurtherProofs.Orbifold.IsCobordism.lintegral_orderSize_le`: **the norms.**
* `FurtherProofs.Orbifold.IsCobordism.sobolevNormSq_sep_le`,
  `FurtherProofs.Orbifold.IsCobordism.setLIntegral_orderSize_le`: those over a set of times.
-/

open scoped Quaternion ENNReal
open SingularInstanton MeasureTheory
open Quaternion (linearIsometryEquivTuple)
open FurtherProofs.InstantonKnot (IsSmoothOver component readPath)

noncomputable section

namespace FurtherProofs.Orbifold.IsCobordism

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 4}
  {V : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ u : PairPath} {F : QuaternionBundle T} {r : X → ℝ × ℍ[ℝ]}
  {b : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}

/-- **The covariant derivatives** of a smooth one-form over the complement of surface and sheet. -/
theorem orderSize_eq (h : IsCobordism V G A₀ R F r) (hb : F.forms.IsSmooth b)
    (hu : ∀ μ, IsSmoothOver V (component u μ))
    (hbu : ∀ x, (r x).2 ∈ V (r x).1 → b x = readPath R r u x) (m : ℕ) {x : X}
    (hx : (r x).2 ∈ V (r x).1) : F.forms.orderSize m b x =
      ∑ k ∈ Finset.range (m + 1), ENNReal.ofReal √(derivNormSq G A₀ u k (r x).1 (r x).2) := by
  obtain ⟨y, rfl⟩ := (isOpenQuotientMap_proj I X).surjective x
  obtain ⟨k, hk, h1⟩ := h.isReading.exists_gauge hx
  rw [hb.orderSize_proj, InstantonKnot.MetricBundle.orderSize_congr_of_eventuallyEq
    (g := readPath R (r ∘ proj) u) m]
  · exact h.isReading.orderSize_readPath (fun _ _ => h.isSmoothPart.norm_eq_one) h.isSmoothOver hu m
      hx
  · filter_upwards [(T.cover.isOpen_source k).mem_nhds hk] with z hz using hbu _ (h1 z hz).1

/-- The squares of sums of lengths and the sums of their squares. -/
private theorem sum_ofReal_le_and_le (m : ℕ) (d : ℕ → ℝ) :
    ∑ k ∈ Finset.range (m + 1), ENNReal.ofReal (d k) ≤
        (∑ k ∈ Finset.range (m + 1), ENNReal.ofReal √(d k)) ^ 2 ∧
      (∑ k ∈ Finset.range (m + 1), ENNReal.ofReal √(d k)) ^ 2 ≤
        (m + 1) * ∑ k ∈ Finset.range (m + 1), ENNReal.ofReal (d k) := by
  have h1 (k : ℕ) : ENNReal.ofReal (d k) = ENNReal.ofReal (√(d k) ^ 2) := by
    rw [Real.sq_sqrt', ENNReal.ofReal_max, ENNReal.ofReal_zero, max_zero]
  have h2 : (m + 1 : ℝ≥0∞) = ENNReal.ofReal (m + 1) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    simp
  simp only [h1]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => Real.sqrt_nonneg _,
    ← ENNReal.ofReal_pow (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _), h2,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ⟨ENNReal.ofReal_le_ofReal (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ =>
    Real.sqrt_nonneg _), ENNReal.ofReal_le_ofReal (sq_sum_le_card_mul_sum_sq.trans_eq (by simp))⟩

variable [MeasurableSpace X] [BorelSpace X]

/-- The norm over a set of times as a sum of integrals over the orbifold. -/
private theorem sobolevNormSq_eq (h : IsCobordism V G A₀ R F r)
    (hu : ∀ μ, IsSmoothOver V (component u μ)) (m : ℕ) {D : Set ℝ} (hD : MeasurableSet D) :
    sobolevNormSq G A₀ (fun t => {x ∈ V t | t ∈ D}) m u =
      ∫⁻ x in {x | (r x).1 ∈ D}, ∑ k ∈ Finset.range (m + 1),
        ENNReal.ofReal (derivNormSq G A₀ u k (r x).1 (r x).2) ∂T.volume := by
  have h0 (x : X) : toQuaternion (linearIsometryEquivTuple (r x).2) = (r x).2 :=
    linearIsometryEquivTuple.symm_apply_apply _
  have hD' : MeasurableSet {x | (r x).1 ∈ D} := h.isVolume.measurableEmbedding.measurable.fst hD
  have h1 (k : ℕ) : AEMeasurable (fun x =>
      ENNReal.ofReal (derivNormSq G A₀ u k (r x).1 (r x).2)) T.volume := by
    have h2 := (ENNReal.continuous_ofReal.comp_continuousOn (h.isSmoothPart.continuousOn
      (h.isReading.isSmoothOver_derivNormSq (fun _ _ => h.isSmoothPart.norm_eq_one) h.isSmoothOver
        hu k))).aemeasurable (μ := cylinderMeasure) h.isSmoothPart.measurableSet
    have h3 : Measure.QuasiMeasurePreserving (fun x => ((r x).1, linearIsometryEquivTuple (r x).2))
        T.volume (cylinderMeasure.restrict (cobordismSpaces V G).part) := by
      refine ⟨h.isVolume.measurableEmbedding.measurable, ?_⟩
      rw [h.isVolume.map_eq]
      exact withDensity_absolutelyContinuous _ _
    refine (h2.comp_quasiMeasurePreserving h3).congr (.of_forall fun x => ?_)
    exact congrArg (fun q => ENNReal.ofReal (derivNormSq G A₀ u k (r x).1 q)) (h0 x)
  rw [lintegral_finsetSum' _ fun k _ => (h1 k).restrict]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hDm : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin 4) | p.1 ∈ D} := measurable_fst hD
  have h3 := h.isVolume.setLIntegral_eq
    (g := {p | p.1 ∈ D}.indicator fun p =>
      ENNReal.ofReal (derivNormSq G A₀ u k p.1 (toQuaternion p.2)))
    (((h1 k).indicator hD').congr (.of_forall fun x => by
      simp only [Set.indicator, Set.mem_ofPred_eq, h0]))
  have h4 : {p : ℝ × EuclideanSpace ℝ (Fin 4) | toQuaternion p.2 ∈ {x ∈ V p.1 | p.1 ∈ D}} =
      {p | p.1 ∈ D} ∩ (cobordismSpaces V G).part := Set.ext fun p => and_comm
  rw [← lintegral_indicator hD', h4, ← Measure.restrict_restrict hDm, ← lintegral_indicator hDm]
  refine Eq.trans (lintegral_congr fun p => ?_) (h3.trans (lintegral_congr fun x => ?_))
  · simp only [Set.indicator, mul_ite, mul_zero, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    rfl
  · simp only [Set.indicator, Set.mem_ofPred_eq, h0]

/-- **The norms** over a set of times. -/
theorem sobolevNormSq_sep_le (h : IsCobordism V G A₀ R F r) (hb : F.forms.IsSmooth b)
    (hu : ∀ μ, IsSmoothOver V (component u μ))
    (hbu : ∀ x, (r x).2 ∈ V (r x).1 → b x = readPath R r u x) (m : ℕ) {D : Set ℝ}
    (hD : MeasurableSet D) : sobolevNormSq G A₀ (fun t => {x ∈ V t | t ∈ D}) m u ≤
      ∫⁻ x in {x | (r x).1 ∈ D}, F.forms.orderSize m b x ^ 2 ∂T.volume := by
  rw [h.sobolevNormSq_eq hu m hD]
  refine lintegral_mono_ae (ae_restrict_of_ae ?_)
  filter_upwards [h.ae_mem] with x hx
  rw [h.orderSize_eq hb hu hbu m hx]
  exact (sum_ofReal_le_and_le m _).1

theorem setLIntegral_orderSize_le (h : IsCobordism V G A₀ R F r) (hb : F.forms.IsSmooth b)
    (hu : ∀ μ, IsSmoothOver V (component u μ))
    (hbu : ∀ x, (r x).2 ∈ V (r x).1 → b x = readPath R r u x) (m : ℕ) {D : Set ℝ}
    (hD : MeasurableSet D) : ∫⁻ x in {x | (r x).1 ∈ D}, F.forms.orderSize m b x ^ 2 ∂T.volume ≤
      (m + 1) * sobolevNormSq G A₀ (fun t => {x ∈ V t | t ∈ D}) m u := by
  rw [h.sobolevNormSq_eq hu m hD, ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono_ae (ae_restrict_of_ae ?_)
  filter_upwards [h.ae_mem] with x hx
  rw [h.orderSize_eq hb hu hbu m hx]
  exact (sum_ofReal_le_and_le m _).2

/-- **The norms.** -/
theorem sobolevNormSq_le (h : IsCobordism V G A₀ R F r) (hb : F.forms.IsSmooth b)
    (hu : ∀ μ, IsSmoothOver V (component u μ))
    (hbu : ∀ x, (r x).2 ∈ V (r x).1 → b x = readPath R r u x) (m : ℕ) :
    sobolevNormSq G A₀ V m u ≤ ∫⁻ x, F.forms.orderSize m b x ^ 2 ∂T.volume := by
  simpa using h.sobolevNormSq_sep_le hb hu hbu m .univ

theorem lintegral_orderSize_le (h : IsCobordism V G A₀ R F r) (hb : F.forms.IsSmooth b)
    (hu : ∀ μ, IsSmoothOver V (component u μ))
    (hbu : ∀ x, (r x).2 ∈ V (r x).1 → b x = readPath R r u x) (m : ℕ) :
    ∫⁻ x, F.forms.orderSize m b x ^ 2 ∂T.volume ≤ (m + 1) * sobolevNormSq G A₀ V m u := by
  simpa using h.setLIntegral_orderSize_le hb hu hbu m .univ

end FurtherProofs.Orbifold.IsCobordism
