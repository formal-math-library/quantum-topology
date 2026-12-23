/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ConformalNet.Net
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Half-densities on intervals

The square-integrable half-densities of an interval form a real Hilbert space. An embedding of
intervals carries them to half-densities on the target, and this is an isometry: no coordinate is
preferred.

## Main definitions

* `FurtherNotions.FockNet.Square`: the square-integrable functions on an interval.
* `FurtherNotions.FockNet.halfDensity`: the isometry of an embedding.

## Main results

* `FurtherNotions.FockNet.halfDensity_comp`: composites go to composites.
* `FurtherNotions.FockNet.inner_halfDensity`, `FurtherNotions.FockNet.exists_halfDensity_eq`: subintervals
  with disjoint interiors, and subintervals that cover.
-/

open ConformalNet Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace FurtherNotions.FockNet

/-- The square-integrable functions on an interval; with the coordinate of the line they stand for
the half-densities. -/
abbrev Square (I : Interval) : Type := Lp ℝ 2 (volume.restrict (Set.Ioo I.lo I.hi))

variable {I J K : Interval}

/-- Lebesgue measure has the same restriction to an open interval and to its closure. -/
theorem restrict_Ioo (I : Interval) :
    volume.restrict (Set.Ioo I.lo I.hi) = volume.restrict I.carrier :=
  Measure.restrict_congr_set Ioo_ae_eq_Icc

/-- An embedding as a function on the line, constant on both sides of the interval. -/
def line (f : Interval.Emb I J) (x : ℝ) : ℝ := f (Set.projIcc I.lo I.hi I.lt.le x)

/-- On the interval the function on the line is the embedding. -/
theorem line_apply (f : Interval.Emb I J) (x : I.carrier) : line f x = f x :=
  congrArg (fun y => (f y : ℝ)) (Set.projIcc_val I.lt.le x)

/-- The derivative of an embedding. -/
def slope (f : Interval.Emb I J) (x : ℝ) : ℝ := derivWithin (line f) I.carrier x

/-- Every smooth extension of an embedding has its derivative. -/
theorem slope_eq {f : Interval.Emb I J} {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hf : ∀ x : I.carrier, F x = f x) {x : ℝ} (hx : x ∈ I.carrier) :
    HasDerivWithinAt (line f) (deriv F x) I.carrier x ∧ slope f x = deriv F x := by
  have h : HasDerivWithinAt (line f) (deriv F x) I.carrier x :=
    ((hF.differentiable (by simp)).differentiableAt.hasDerivAt.hasDerivWithinAt).congr
      (fun y hy => (line_apply f ⟨y, hy⟩).trans (hf ⟨y, hy⟩).symm)
      ((line_apply f ⟨x, hx⟩).trans (hf ⟨x, hx⟩).symm)
  exact ⟨h, h.derivWithin (uniqueDiffOn_Icc I.lt x hx)⟩

/-- An embedding has its slope as derivative at each point of the interval. -/
theorem hasDerivWithinAt_line (f : Interval.Emb I J) {x : ℝ} (hx : x ∈ I.carrier) :
    HasDerivWithinAt (line f) (slope f x) I.carrier x := by
  obtain ⟨F, hF, hf⟩ := f.exists_extension
  have h := slope_eq hF (fun x => (hf x).1) hx
  exact h.2 ▸ h.1

/-- The slope of an embedding vanishes nowhere on the interval. -/
theorem slope_ne_zero (f : Interval.Emb I J) {x : ℝ} (hx : x ∈ I.carrier) : slope f x ≠ 0 := by
  obtain ⟨F, hF, hf⟩ := f.exists_extension
  exact (slope_eq hF (fun x => (hf x).1) hx).2 ▸ (hf ⟨x, hx⟩).2

/-- The slope of an embedding is continuous on the interval. -/
theorem continuousOn_slope (f : Interval.Emb I J) : ContinuousOn (slope f) I.carrier := by
  obtain ⟨F, hF, hf⟩ := f.exists_extension
  exact (hF.continuous_deriv (by simp)).continuousOn.congr fun x hx =>
    (slope_eq hF (fun x => (hf x).1) hx).2

/-- The function on the line that an embedding gives is continuous. -/
theorem continuous_line (f : Interval.Emb I J) : Continuous (line f) := by
  obtain ⟨F, hF, hf⟩ := f.exists_extension
  have h : line f = fun x => F (Set.projIcc I.lo I.hi I.lt.le x) := funext fun x => ((hf _).1).symm
  rw [h]
  exact hF.continuous.comp (continuous_subtype_val.comp continuous_projIcc)

/-- The function on the line that an embedding gives has its values in the target. -/
theorem line_mem (f : Interval.Emb I J) (x : ℝ) : line f x ∈ J.carrier := (f _).2

/-- The function on the line that an embedding gives is injective on the interval. -/
theorem injOn_line (f : Interval.Emb I J) : Set.InjOn (line f) I.carrier := fun x hx y hy h => by
  have hinj : Function.Injective f.toFun :=
    f.isPreserving_or_strictAnti.elim StrictMono.injective StrictAnti.injective
  have := (line_apply f ⟨x, hx⟩).symm.trans (h.trans (line_apply f ⟨y, hy⟩))
  exact congrArg Subtype.val (hinj (Subtype.ext this))

/-- The image of the interval under the function on the line is the range of the embedding. -/
theorem image_line (f : Interval.Emb I J) : line f '' I.carrier = f.range := by
  ext y
  exact ⟨fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, (line_apply f ⟨x, hx⟩).symm.trans h⟩,
    fun ⟨x, h⟩ => ⟨x, x.2, (line_apply f x).trans h⟩⟩

/-- The function on the line of a composite is the composite of the two functions. -/
theorem line_comp (g : Interval.Emb J K) (f : Interval.Emb I J) (x : ℝ) :
    line (g.comp f) x = line g (line f x) :=
  (line_apply g (f _)).symm

/-- The slope of a composite is the product of the slopes, the first one taken at the image point.
-/
theorem slope_comp (g : Interval.Emb J K) (f : Interval.Emb I J) {x : ℝ} (hx : x ∈ I.carrier) :
    slope (g.comp f) x = slope g (line f x) * slope f x := by
  have h := (hasDerivWithinAt_line g (line_mem f x)).comp x (hasDerivWithinAt_line f hx)
    fun y _ => line_mem f y
  exact (h.congr (fun y _ => line_comp g f y) (line_comp g f x)).derivWithin
    (uniqueDiffOn_Icc I.lt x hx)

/-- An embedding pulls back null sets to null sets. -/
theorem quasiMeasurePreserving_line (f : Interval.Emb I J) :
    Measure.QuasiMeasurePreserving (line f) (volume.restrict (Set.Ioo I.lo I.hi))
      (volume.restrict (Set.Ioo J.lo J.hi)) := by
  refine ⟨(continuous_line f).measurable, Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_⟩
  rw [restrict_Ioo, Measure.restrict_apply hA] at h0
  have hB : MeasurableSet (line f ⁻¹' A ∩ I.carrier) :=
    ((continuous_line f).measurable hA).inter measurableSet_Icc
  rw [Measure.map_apply (continuous_line f).measurable hA, restrict_Ioo,
    Measure.restrict_apply ((continuous_line f).measurable hA)]
  have h := lintegral_image_eq_lintegral_abs_deriv_mul hB
    (fun x hx => (hasDerivWithinAt_line f hx.2).mono Set.inter_subset_right)
    ((injOn_line f).mono Set.inter_subset_right) fun _ => 1
  have hs : line f '' (line f ⁻¹' A ∩ I.carrier) ⊆ A ∩ J.carrier := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx.1, line_mem f x⟩
  have hm : AEMeasurable (fun x => ENNReal.ofReal |slope f x| * 1)
      (volume.restrict (line f ⁻¹' A ∩ I.carrier)) :=
    (((continuousOn_slope f).mono Set.inter_subset_right).abs.aemeasurable
      hB).ennreal_ofReal.mul_const 1
  rw [setLIntegral_one, measure_mono_null hs h0, eq_comm, lintegral_eq_zero_iff' hm] at h
  refine measure_eq_zero_iff_ae_notMem.2 (((ae_restrict_iff' hB).1 h).mono fun x hx hxB => ?_)
  simpa [slope_ne_zero f hxB.2] using hx hxB

/-- A half-density on the target, in the coordinate of the source. -/
def pullFun (f : Interval.Emb I J) (k : ℝ → ℝ) (x : ℝ) : ℝ := √|slope f x| * k (line f x)

/-- The product of two restricted half-densities is the product of the half-densities at the image
point times the absolute value of the slope. -/
theorem pullFun_mul (f : Interval.Emb I J) (k l : ℝ → ℝ) (x : ℝ) :
    pullFun f k x * pullFun f l x = |slope f x| • (k (line f x) * l (line f x)) := by
  rw [smul_eq_mul, ← Real.mul_self_sqrt (abs_nonneg (slope f x)), pullFun, pullFun]
  ring

/-- Half-densities that agree almost everywhere have restrictions that agree almost everywhere. -/
theorem pullFun_congr (f : Interval.Emb I J) {k l : ℝ → ℝ}
    (h : k =ᵐ[volume.restrict (Set.Ioo J.lo J.hi)] l) :
    pullFun f k =ᵐ[volume.restrict (Set.Ioo I.lo I.hi)] pullFun f l :=
  ((quasiMeasurePreserving_line f).ae_eq_comp h).mono fun _ hx => congrArg _ hx

/-- A function is integrable on an open interval exactly when it is integrable on the closed one. -/
theorem integrable_iff (I : Interval) {g : ℝ → ℝ} :
    Integrable g (volume.restrict (Set.Ioo I.lo I.hi)) ↔ IntegrableOn g I.carrier := by
  rw [restrict_Ioo, IntegrableOn]

/-- The integrals over an open interval and over its closure agree. -/
theorem integral_Ioo (I : Interval) (g : ℝ → ℝ) :
    ∫ x in Set.Ioo I.lo I.hi, g x = ∫ x in I.carrier, g x := by
  rw [restrict_Ioo]

/-- An interval is a measurable set. -/
theorem measurableSet_carrier (I : Interval) : MeasurableSet I.carrier := measurableSet_Icc

/-- A property holds almost everywhere on the open interval exactly when it holds at almost every
point of the closed one. -/
theorem ae_Ioo_iff (I : Interval) {p : ℝ → Prop} :
    (∀ᵐ x ∂volume.restrict (Set.Ioo I.lo I.hi), p x) ↔ ∀ᵐ x, x ∈ I.carrier → p x := by
  rw [restrict_Ioo, ae_restrict_iff' (measurableSet_carrier I)]

/-- The product of two square-integrable functions on an interval is integrable. -/
theorem integrableOn_mul (k l : Square J) : IntegrableOn (fun y => k y * l y) J.carrier :=
  (integrable_iff J).1 ((Lp.memLp k).integrable_mul (Lp.memLp l))

/-- The function on the line that an embedding gives maps the interval into the target. -/
theorem image_subset (f : Interval.Emb I J) : line f '' I.carrier ⊆ J.carrier := by
  rintro _ ⟨x, -, rfl⟩
  exact line_mem f x

/-- The restriction of a square-integrable half-density is square-integrable. -/
theorem memLp_pullFun (f : Interval.Emb I J) (k : Square J) :
    MemLp (pullFun f k) 2 (volume.restrict (Set.Ioo I.lo I.hi)) := by
  have hm : AEStronglyMeasurable (pullFun f k) (volume.restrict (Set.Ioo I.lo I.hi)) := by
    refine AEStronglyMeasurable.mul ?_ ((Lp.aestronglyMeasurable k).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_line f))
    rw [restrict_Ioo]
    exact (continuousOn_slope f).abs.sqrt.aestronglyMeasurable (measurableSet_carrier I)
  refine (memLp_two_iff_integrable_sq hm).2 ((integrable_iff I).2 ?_)
  have hk := (integrableOn_image_iff_integrableOn_abs_deriv_smul (measurableSet_carrier I)
    (fun x hx => hasDerivWithinAt_line f hx) (injOn_line f) _).1
    ((integrableOn_mul k k).mono_set (image_subset f))
  exact hk.congr_fun (fun x _ => ((sq _).trans (pullFun_mul f k k x)).symm)
    (measurableSet_carrier I)

/-- The inner product of two half-densities is the integral of their product over the interval. -/
theorem inner_eq (k l : Square J) : ⟪k, l⟫_ℝ = ∫ y in J.carrier, k y * l y := by
  rw [L2.inner_def, ← integral_Ioo]
  exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

/-- The inner product of the restrictions of two half-densities is the integral of their product
over the range of the embedding. -/
theorem inner_toLp_pullFun (f : Interval.Emb I J) (k l : Square J) :
    ⟪(memLp_pullFun f k).toLp, (memLp_pullFun f l).toLp⟫_ℝ = ∫ y in f.range, k y * l y := by
  rw [L2.inner_def, ← image_line, integral_image_eq_integral_abs_deriv_smul
    (measurableSet_carrier I) (fun x hx => hasDerivWithinAt_line f hx) (injOn_line f),
    ← integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_pullFun f k).coeFn_toLp, (memLp_pullFun f l).coeFn_toLp] with x hk hl
  rw [hk, hl, ← pullFun_mul]
  exact mul_comm _ _

/-- The range of an embedding lies in the target. -/
theorem range_subset (f : Interval.Emb I J) : f.range ⊆ J.carrier :=
  (image_line f).symm.subset.trans (image_subset f)

/-- The restriction of half-densities along an embedding. -/
def pull (f : Interval.Emb I J) : Square J →L[ℝ] Square I :=
  LinearMap.mkContinuous
    { toFun := fun k => (memLp_pullFun f k).toLp
      map_add' := fun k l => by
        refine Eq.trans ?_ (MemLp.toLp_add (memLp_pullFun f k) (memLp_pullFun f l))
        refine MemLp.toLp_congr _ _ ((pullFun_congr f (Lp.coeFn_add k l)).trans ?_)
        exact Eventually.of_forall fun x => mul_add _ _ _
      map_smul' := fun r k => by
        refine Eq.trans ?_ (MemLp.toLp_const_smul r (memLp_pullFun f k))
        refine MemLp.toLp_congr _ _ ((pullFun_congr f (Lp.coeFn_smul r k)).trans ?_)
        exact Eventually.of_forall fun x => mul_left_comm _ _ _ } 1 fun k => by
    rw [one_mul]
    refine le_of_sq_le_sq ?_ (norm_nonneg k)
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq k k]
    refine (inner_toLp_pullFun f k k).trans_le ?_
    exact setIntegral_mono_set (integrableOn_mul k k)
      (Eventually.of_forall fun y => mul_self_nonneg _) (range_subset f).eventuallyLE

/-- The restriction of a half-density is given by its formula almost everywhere. -/
theorem coeFn_pull (f : Interval.Emb I J) (k : Square J) :
    pull f k =ᵐ[volume.restrict (Set.Ioo I.lo I.hi)] pullFun f k :=
  MemLp.coeFn_toLp (memLp_pullFun f k)

/-- The inner product of two restrictions is the integral over the image. -/
theorem inner_pull (f : Interval.Emb I J) (k l : Square J) :
    ⟪pull f k, pull f l⟫_ℝ = ∫ y in f.range, k y * l y :=
  inner_toLp_pullFun f k l

/-- The range of an embedding is measurable. -/
theorem measurableSet_range (f : Interval.Emb I J) : MeasurableSet f.range := by
  rw [← image_line]
  exact (isCompact_Icc.image (continuous_line f)).measurableSet

/-- A half-density that vanishes outside the image has the norm of its restriction. -/
theorem norm_pull_eq (f : Interval.Emb I J) {k : Square J}
    (h : ∀ᵐ y, y ∈ J.carrier \ f.range → k y = 0) : ‖pull f k‖ = ‖k‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_pull, inner_eq]
  exact (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (measurableSet_carrier J).nullMeasurableSet
    (range_subset f) (h.mono fun y hy hy' => by rw [hy hy', mul_zero])).symm

/-- A half-density with the norm of its restriction vanishes outside the image. -/
theorem ae_eq_zero_of_norm_pull_eq (f : Interval.Emb I J) {k : Square J}
    (h : ‖pull f k‖ = ‖k‖) : ∀ᵐ y, y ∈ J.carrier \ f.range → k y = 0 := by
  have h2 := congrArg (· ^ 2) h
  simp only [← real_inner_self_eq_norm_sq, inner_pull] at h2
  rw [inner_eq] at h2
  have hd := setIntegral_sdiff (measurableSet_range f) (integrableOn_mul k k) (range_subset f)
  rw [h2, sub_self, setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun y => mul_self_nonneg _)
    ((integrableOn_mul k k).mono_set Set.sdiff_subset)] at hd
  refine ((ae_restrict_iff' ((measurableSet_carrier J).diff (measurableSet_range f))).1 hd).mono
    fun y hy hy' => mul_self_eq_zero.1 (hy hy')

/-- Every half-density on the source is a restriction. -/
theorem exists_pull_eq (f : Interval.Emb I J) (ξ : Square I) :
    ∃ k : Square J, pull f k = ξ ∧ ‖k‖ = ‖ξ‖ := by
  have hc : CompactSpace I.carrier := isCompact_iff_compactSpace.1 isCompact_Icc
  have hinj : Function.Injective fun x : I.carrier => line f x := (injOn_line f).injective
  have hj : MeasurableEmbedding fun x : I.carrier => line f x :=
    (((continuous_line f).comp continuous_subtype_val).isClosedEmbedding hinj).measurableEmbedding
  set h : ℝ → ℝ :=
    Function.extend (fun x : I.carrier => line f x) (fun x => ξ x / √|slope f x|) 0 with hh
  have hm : Measurable h := by
    refine hj.measurable_extend (Measurable.div ?_ ?_) measurable_const
    · exact (Lp.stronglyMeasurable ξ).measurable.comp measurable_subtype_coe
    · exact (continuousOn_slope f).abs.sqrt.domRestrict.measurable
  have hp : ∀ x ∈ I.carrier, pullFun f h x = ξ x := fun x hx => by
    rw [pullFun, hh, hinj.extend_apply (fun x => ξ x / √|slope f x|) 0 ⟨x, hx⟩]
    exact mul_div_cancel₀ _ (Real.sqrt_ne_zero'.2 (abs_pos.2 (slope_ne_zero f hx)))
  have h0 : ∀ y, y ∉ f.range → h y = 0 := fun y hy => by
    refine Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hy ?_
    exact image_line f ▸ ⟨x, x.2, hx⟩
  have hi : IntegrableOn (fun y => h y * h y) J.carrier := by
    refine IntegrableOn.of_forall_sdiff_eq_zero (s := line f '' I.carrier) ?_
      (measurableSet_carrier J) fun y hy => by rw [h0 y (image_line f ▸ hy.2), mul_zero]
    refine (integrableOn_image_iff_integrableOn_abs_deriv_smul (measurableSet_carrier I)
      (fun x hx => hasDerivWithinAt_line f hx) (injOn_line f) _).2 ?_
    exact (integrableOn_mul ξ ξ).congr_fun (fun x hx => by
      rw [← pullFun_mul, hp x hx]) (measurableSet_carrier I)
  have hL : MemLp h 2 (volume.restrict (Set.Ioo J.lo J.hi)) :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ((integrable_iff J).2
      (by simpa only [sq] using hi))
  have hk : pull f hL.toLp = ξ := by
    refine Lp.ext ((coeFn_pull f _).trans ((pullFun_congr f hL.coeFn_toLp).trans ?_))
    exact (ae_Ioo_iff I).2 (Eventually.of_forall hp)
  refine ⟨hL.toLp, hk, (norm_pull_eq f ?_).symm.trans (congrArg norm hk)⟩
  exact ((ae_Ioo_iff J).1 hL.coeFn_toLp).mono fun y hy hy' => (hy hy'.1).trans (h0 y hy'.2)

/-- Restriction does not increase the norm of a half-density. -/
theorem norm_pull_le (f : Interval.Emb I J) (k : Square J) : ‖pull f k‖ ≤ ‖k‖ := by
  have h : ‖pull f‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact ((pull f).le_of_opNorm_le h k).trans_eq (one_mul _)

/-- **The isometry of an embedding of intervals on half-densities.** -/
def halfDensity (f : Interval.Emb I J) : Square I →ₗᵢ[ℝ] Square J where
  toLinearMap := (ContinuousLinearMap.adjoint (pull f)).toLinearMap
  norm_map' ξ := by
    show ‖ContinuousLinearMap.adjoint (pull f) ξ‖ = ‖ξ‖
    set v := ContinuousLinearMap.adjoint (pull f) ξ with hv
    obtain ⟨k, hk, hn⟩ := exists_pull_eq f ξ
    have h1 : ‖v‖ * ‖v‖ ≤ ‖ξ‖ * ‖v‖ := by
      rw [← real_inner_self_eq_norm_mul_norm]
      nth_rw 1 [hv]
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_pull_le f v) (norm_nonneg ξ))
    have h2 : ‖ξ‖ * ‖ξ‖ ≤ ‖ξ‖ * ‖v‖ := by
      rw [← real_inner_self_eq_norm_mul_norm]
      nth_rw 1 [← hk]
      rw [← ContinuousLinearMap.adjoint_inner_right, ← hn]
      exact real_inner_le_norm _ _
    refine le_antisymm ?_ ?_
    · exact (eq_or_lt_of_le (norm_nonneg v)).elim (fun h => h ▸ norm_nonneg ξ)
        fun h => le_of_mul_le_mul_right h1 h
    · exact (eq_or_lt_of_le (norm_nonneg ξ)).elim (fun h => h ▸ norm_nonneg v)
        fun h => le_of_mul_le_mul_left h2 h

/-- The adjoint of the isometry is the restriction. -/
theorem adjoint_halfDensity (f : Interval.Emb I J) :
    ContinuousLinearMap.adjoint (halfDensity f).toContinuousLinearMap = pull f :=
  ContinuousLinearMap.adjoint_adjoint (pull f)

/-- The isometry of an embedding is adjoint to the restriction. -/
theorem inner_halfDensity_left (f : Interval.Emb I J) (ξ : Square I) (k : Square J) :
    ⟪halfDensity f ξ, k⟫_ℝ = ⟪ξ, pull f k⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left (pull f) k ξ

/-- A half-density that is moved along an embedding and then restricted is unchanged. -/
theorem pull_halfDensity (f : Interval.Emb I J) (ξ : Square I) : pull f (halfDensity f ξ) = ξ :=
  ext_inner_left ℝ fun η => by rw [← inner_halfDensity_left, (halfDensity f).inner_map_map]

/-- Restriction along the identity changes nothing. -/
theorem pull_id (k : Square I) : pull (Interval.Emb.id I) k = k := by
  refine Lp.ext ((coeFn_pull _ k).trans ((ae_Ioo_iff I).2 (Eventually.of_forall fun x hx => ?_)))
  have h1 : slope (Interval.Emb.id I) x = 1 := by
    rw [(slope_eq contDiff_id (fun _ => rfl) hx).2, deriv_id]
  rw [pullFun, h1, show line (Interval.Emb.id I) x = x from line_apply _ ⟨x, hx⟩, abs_one,
    Real.sqrt_one, one_mul]

/-- Restriction along a composite is restriction in two steps. -/
theorem pull_comp (g : Interval.Emb J K) (f : Interval.Emb I J) (k : Square K) :
    pull (g.comp f) k = pull f (pull g k) := by
  refine Lp.ext ((coeFn_pull _ k).trans (((coeFn_pull f _).trans
    (pullFun_congr f (coeFn_pull g k))).trans ?_).symm)
  refine (ae_Ioo_iff I).2 (Eventually.of_forall fun x hx => ?_)
  rw [pullFun, pullFun, pullFun, slope_comp g f hx, abs_mul, Real.sqrt_mul (abs_nonneg _),
    line_comp]
  ring

/-- The identity gives the identity. -/
theorem halfDensity_id (I : Interval) : halfDensity (Interval.Emb.id I) = LinearIsometry.id :=
  LinearIsometry.ext fun ξ => ext_inner_right ℝ fun k => by
    rw [inner_halfDensity_left, pull_id, LinearIsometry.id_apply]

/-- Composites go to composites. -/
theorem halfDensity_comp (g : Interval.Emb J K) (f : Interval.Emb I J) :
    halfDensity (g.comp f) = (halfDensity g).comp (halfDensity f) :=
  LinearIsometry.ext fun ξ => ext_inner_right ℝ fun k => by
    rw [inner_halfDensity_left, pull_comp, ← inner_halfDensity_left, ← inner_halfDensity_left]
    rfl

/-- The image of a half-density vanishes outside the image of the embedding. -/
theorem ae_halfDensity_eq_zero (f : Interval.Emb I J) (ξ : Square I) :
    ∀ᵐ y, y ∈ J.carrier \ f.range → halfDensity f ξ y = 0 :=
  ae_eq_zero_of_norm_pull_eq f (by rw [pull_halfDensity, LinearIsometry.norm_map])

/-- The frontier of the range of an embedding has measure zero. -/
theorem volume_frontier_range (f : Interval.Emb I J) : volume (frontier f.range) = 0 := by
  have h : IsPreconnected (line f '' I.carrier) :=
    isPreconnected_Icc.image _ (continuous_line f).continuousOn
  exact Convex.addHaar_frontier volume (image_line f ▸ h.ordConnected.convex)

/-- Half-densities from subintervals with disjoint interiors are orthogonal. -/
theorem inner_halfDensity (f : Interval.Emb I K) (g : Interval.Emb J K)
    (h : Disjoint (interior f.range) (interior g.range)) (ξ : Square I) (η : Square J) :
    ⟪halfDensity f ξ, halfDensity g η⟫_ℝ = 0 := by
  rw [inner_eq]
  refine setIntegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_halfDensity_eq_zero f ξ, ae_halfDensity_eq_zero g η,
    measure_eq_zero_iff_ae_notMem.1 (volume_frontier_range f),
    measure_eq_zero_iff_ae_notMem.1 (volume_frontier_range g)] with y hf hg hf' hg' hy
  by_cases h1 : y ∈ f.range
  · by_cases h2 : y ∈ g.range
    · exact absurd (self_sdiff_frontier g.range ▸ ⟨h2, hg'⟩ : y ∈ interior g.range)
        (Set.disjoint_left.1 h (self_sdiff_frontier f.range ▸ ⟨h1, hf'⟩))
    · rw [hg ⟨hy, h2⟩, mul_zero]
  · rw [hf ⟨hy, h1⟩, zero_mul]

/-- A half-density that is not shortened by the restriction comes from the source. -/
theorem halfDensity_pull (g : Interval.Emb J K) {k : Square K} (h : ‖pull g k‖ = ‖k‖) :
    halfDensity g (pull g k) = k := by
  refine sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 ?_))
  rw [norm_sub_sq_real, LinearIsometry.norm_map, inner_halfDensity_left,
    real_inner_self_eq_norm_sq, h]
  ring

/-- A half-density orthogonal to those from the source vanishes on the image. -/
theorem ae_eq_zero_of_inner_halfDensity_eq_zero (f : Interval.Emb I J) {k : Square J}
    (hk : ∀ ξ, ⟪halfDensity f ξ, k⟫_ℝ = 0) : ∀ᵐ y, y ∈ f.range → k y = 0 := by
  have h := inner_pull f k k
  rw [← inner_halfDensity_left, hk, eq_comm, setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun y => mul_self_nonneg _)
    ((integrableOn_mul k k).mono_set (range_subset f))] at h
  exact ((ae_restrict_iff' (measurableSet_range f)).1 h).mono
    fun y hy hy' => mul_self_eq_zero.1 (hy hy')

/-- If two subintervals cover an interval, then the half-densities orthogonal to those of the
first one come from the second one. -/
theorem exists_halfDensity_eq (f : Interval.Emb I K) (g : Interval.Emb J K)
    (h : f.range ∪ g.range = K.carrier) (k : Square K)
    (hk : ∀ ξ, ⟪halfDensity f ξ, k⟫_ℝ = 0) : ∃ η, halfDensity g η = k := by
  refine ⟨pull g k, halfDensity_pull g (norm_pull_eq g ?_)⟩
  refine (ae_eq_zero_of_inner_halfDensity_eq_zero f hk).mono fun y hy hy' => hy ?_
  exact (h.symm.subset hy'.1).resolve_right hy'.2

/-- A diffeomorphism gives a surjective isometry. -/
theorem surjective_halfDensity (f : Interval.Emb I J) (h : f.range = J.carrier) :
    Function.Surjective (halfDensity f) := fun k =>
  ⟨pull f k, halfDensity_pull f (norm_pull_eq f (Eventually.of_forall fun _ hy =>
    absurd (h ▸ hy.1) hy.2))⟩

/-- If the image of an embedding is not everything, then some half-density is orthogonal to those
from the source. -/
theorem exists_ne_zero (f : Interval.Emb I J) (h : f.range ≠ J.carrier) :
    ∃ k : Square J, k ≠ 0 ∧ ∀ ξ, ⟪halfDensity f ξ, k⟫_ℝ = 0 := by
  have hU : IsOpen (Set.Ioo J.lo J.hi \ f.range) := by
    refine isOpen_Ioo.sdiff ?_
    rw [← image_line]
    exact (isCompact_Icc.image (continuous_line f)).isClosed
  have hne : (Set.Ioo J.lo J.hi \ f.range).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    refine h ((range_subset f).antisymm ?_)
    rw [← image_line] at hempty ⊢
    rw [Interval.carrier, ← closure_Ioo J.lt.ne]
    exact closure_minimal hempty (isCompact_Icc.image (continuous_line f)).isClosed
  have hfin : volume.restrict (Set.Ioo J.lo J.hi) (Set.Ioo J.lo J.hi \ f.range) ≠ ⊤ :=
    measure_ne_top _ _
  refine ⟨indicatorConstLp 2 hU.measurableSet hfin 1, fun h0 => ?_, fun ξ => ?_⟩
  · have hn := norm_indicatorConstLp (E := ℝ) (p := 2) (hs := hU.measurableSet) (hμs := hfin)
      (c := 1) (by norm_num) (by norm_num)
    have hpos : 0 < volume (Set.Ioo J.lo J.hi \ f.range) := hU.measure_pos volume hne
    rw [h0, norm_zero, norm_one, one_mul, eq_comm,
      Real.rpow_eq_zero measureReal_nonneg (by norm_num), measureReal_eq_zero_iff hfin,
      Measure.restrict_apply hU.measurableSet,
      Set.inter_eq_left.2 Set.sdiff_subset] at hn
    exact hpos.ne' hn
  · rw [real_inner_comm, L2.inner_indicatorConstLp_one]
    refine setIntegral_eq_zero_of_ae_eq_zero ((ae_Ioo_iff J).2 ?_)
    exact (ae_halfDensity_eq_zero f ξ).mono fun y hy hyJ hyU => hy ⟨hyJ, hyU.2⟩

end FurtherNotions.FockNet
