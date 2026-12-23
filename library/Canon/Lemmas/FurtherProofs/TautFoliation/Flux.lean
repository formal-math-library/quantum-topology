/-
Forms on Euclidean space that carry one density to another along segments.
-/
import Canon.Lemmas.Analysis.ParametricSetIntegral
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The flux between two densities

Let `s` and `r` be smooth non-negative functions with compact support on a Euclidean space.
Moving the mass at each point `p` of the first along straight segments to all points `q` of the
second gives a smooth vector field (`FurtherProofs.TautFoliation.flux`).  Its contraction with a
constant form `ν` of top degree has the exterior derivative `(∫ r) s ν - (∫ s) r ν`, and its
product with a one-form that is positive on all the vectors `q - p` is non-negative.

## Main results

* `FurtherProofs.TautFoliation.exists_flux`
-/

open Set Filter Function Module MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.TautFoliation

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}

/-- The product of a covector and the contraction of a form of top degree with a vector. -/
theorem alternatizeUncurryFin_smulRight_curryLeft (hE : finrank ℝ E = n + 1)
    (ν : E [⋀^Fin (n + 1)]→L[ℝ] ℝ) (l : E →L[ℝ] ℝ) (w : E) :
    ContinuousAlternatingMap.alternatizeUncurryFin (l.smulRight (ν.curryLeft w)) = l w • ν := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h : ContinuousAlternatingMap.alternatizeUncurryFin (l.smulRight ν) (Matrix.vecCons w v) =
      0 := DFunLike.congr_fun (ContinuousAlternatingMap.eq_zero_of_finrank_lt
    (k := n + 2) (by omega) _) _
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ] at h
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  have h1 : ∀ i : Fin (n + 1), i.succ.removeNth (Matrix.vecCons w v) =
      Matrix.vecCons w (i.removeNth v) := fun i => by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [Fin.removeNth]
    · simp [Fin.removeNth]
  have h2 : (0 : Fin (n + 2)).removeNth (Matrix.vecCons w v) = v := rfl
  simp only [h1, h2, Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero,
    Matrix.cons_val_succ, ContinuousLinearMap.smulRight_apply, Fin.val_succ, pow_succ,
    ContinuousAlternatingMap.smul_apply, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib] at h ⊢
  exact (add_neg_eq_zero.1 h).symm

end Algebra

section Flux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s r : E → ℝ}

/-- The mass which the segments of direction `y.1` carry through the point `z` at the time
`y.2`. -/
def segmentMass (s r : E → ℝ) (z : E) (y : E × ℝ) : ℝ :=
  s (z - y.2 • y.1) * r (z + (1 - y.2) • y.1)

/-- The mass is a smooth function of the point and the segment. -/
theorem contDiff_segmentMass (hs : ContDiff ℝ ∞ s) (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ fun q : E × E × ℝ => segmentMass s r q.1 q.2 := by
  unfold segmentMass
  fun_prop

/-- The derivative in the space variable depends continuously on the segment. -/
theorem continuous_fderiv_segmentMass (hs : ContDiff ℝ ∞ s) (hr : ContDiff ℝ ∞ r) (z : E) :
    Continuous fun y : E × ℝ => fderiv ℝ (fun z => segmentMass s r z y) z := by
  have h1 : (fun y : E × ℝ => fderiv ℝ (fun z => segmentMass s r z y) z) = fun y =>
      (fderiv ℝ (fun q : E × E × ℝ => segmentMass s r q.1 q.2) (z, y)).comp
        (ContinuousLinearMap.inl ℝ E (E × ℝ)) := funext fun y =>
    (HasFDerivAt.comp (f := fun z => (z, y)) z
      (((contDiff_segmentMass hs hr).differentiable (by simp)) (z, y)).hasFDerivAt
      (hasFDerivAt_prodMk_left z y)).fderiv
  rw [h1]
  exact (((contDiff_segmentMass hs hr).continuous_fderiv (by simp)).comp
    (continuous_const.prodMk continuous_id)).clm_comp continuous_const

/-- Along the direction of the segments the mass is moved back in time. -/
theorem hasDerivAt_segmentMass (hs : ContDiff ℝ ∞ s) (hr : ContDiff ℝ ∞ r) (z w : E) (t : ℝ) :
    HasDerivAt (fun t => segmentMass s r z (w, t))
      (-fderiv ℝ (fun z => segmentMass s r z (w, t)) z w) t := by
  have hd : Differentiable ℝ fun q : E × E × ℝ => segmentMass s r q.1 q.2 :=
    (contDiff_segmentMass hs hr).differentiable (by simp)
  have h1 : HasDerivAt (fun u : ℝ => segmentMass s r (z + u • w) (w, t))
      (fderiv ℝ (fun z => segmentMass s r z (w, t)) z w) 0 := by
    have h := (show DifferentiableAt ℝ (fun z => segmentMass s r z (w, t)) (z + (0 : ℝ) • w) from
      by fun_prop).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z)
    simp only [zero_smul, add_zero, one_smul] at h
    exact h
  have h2 : (fun t' : ℝ => segmentMass s r z (w, t')) =
      fun t' => segmentMass s r (z + (t - t') • w) (w, t) := by
    funext t'
    simp only [segmentMass]
    congr 2 <;> module
  rw [h2]
  have h3 := HasDerivAt.scomp (h := fun t' : ℝ => t - t') t (by rw [sub_self]; exact h1)
    ((hasDerivAt_id t).const_sub t)
  rw [neg_one_smul] at h3
  exact h3

variable [FiniteDimensional ℝ E]

/-- The segments of bounded length form a compact set. -/
theorem isCompact_segments (R : ℝ) :
    IsCompact (Metric.closedBall (0 : E) R ×ˢ Icc (0 : ℝ) 1) :=
  (isCompact_closedBall _ _).prod isCompact_Icc

variable [MeasurableSpace E] [BorelSpace E]

/-- The flux from `s` to `r` along segments of length at most `R`. -/
def flux (s r : E → ℝ) (R : ℝ) (z : E) : E :=
  ∫ y in Metric.closedBall (0 : E) R ×ˢ Icc (0 : ℝ) 1, segmentMass s r z y • y.1

/-- The flux is smooth. -/
theorem contDiff_flux (hs : ContDiff ℝ ∞ s) (hr : ContDiff ℝ ∞ r) (R : ℝ) :
    ContDiff ℝ ∞ (flux s r R) := by
  have h := ParametricSetIntegral.contDiffOn_setIntegral (μ := (volume : Measure (E × ℝ)))
    (f := fun q : E × E × ℝ => segmentMass s r q.1 q.2 • q.2.1) (w := fun _ => 1)
    isOpen_univ uniqueDiffOn_univ (isCompact_segments R) (subset_univ _) continuousOn_const
    (((contDiff_segmentMass hs hr).smul contDiff_snd.fst).contDiffOn)
  simp only [one_smul, contDiffOn_univ] at h
  exact h

/-- The derivative of the flux. -/
theorem hasFDerivAt_flux (hs : ContDiff ℝ ∞ s) (hr : ContDiff ℝ ∞ r) (R : ℝ) (z : E) :
    HasFDerivAt (flux s r R) (∫ y in Metric.closedBall (0 : E) R ×ˢ Icc (0 : ℝ) 1,
      (fderiv ℝ (fun z => segmentMass s r z y) z).smulRight y.1) z := by
  have hd : Differentiable ℝ fun q : E × E × ℝ => segmentMass s r q.1 q.2 :=
    (contDiff_segmentMass hs hr).differentiable (by simp)
  have h := ParametricSetIntegral.hasFDerivAt_setIntegral (μ := (volume : Measure (E × ℝ)))
    (f := fun q : E × E × ℝ => segmentMass s r q.1 q.2 • q.2.1) (w := fun _ => 1)
    isOpen_univ uniqueDiffOn_univ (isCompact_segments R) (subset_univ _) continuousOn_const
    ((((contDiff_segmentMass hs hr).smul contDiff_snd.fst).of_le (by simp)).contDiffOn)
    (mem_univ z)
  simp only [one_smul, univ_prod_univ, fderivWithin_univ] at h
  refine h.congr_fderiv ?_
  congr 1
  funext y
  have h1 : DifferentiableAt ℝ (fun z => segmentMass s r z y) z := by fun_prop
  rw [← (h1.hasFDerivAt.smul_const y.1).fderiv]
  have h2 := HasFDerivAt.comp (f := fun z => (z, y)) z
    (show DifferentiableAt ℝ (fun q : E × E × ℝ => segmentMass s r q.1 q.2 • q.2.1) (z, y)
      by fun_prop).hasFDerivAt (hasFDerivAt_prodMk_left z y)
  exact h2.fderiv.symm

/-- The mass that the segments carry away from a point. -/
theorem integral_fderiv_segmentMass (hs : ContDiff ℝ ∞ s) (hr : ContDiff ℝ ∞ r)
    (hsc : HasCompactSupport s) (hrc : HasCompactSupport r) {R : ℝ}
    (hR : ∀ p ∈ support s, ∀ q ∈ support r, ‖q - p‖ ≤ R) (z : E) :
    ∫ y in Metric.closedBall (0 : E) R ×ˢ Icc (0 : ℝ) 1,
      fderiv ℝ (fun z => segmentMass s r z y) z y.1 = (∫ x, r x) * s z - (∫ x, s x) * r z := by
  have hc : Continuous fun y : E × ℝ => fderiv ℝ (fun z => segmentMass s r z y) z y.1 :=
    (continuous_fderiv_segmentMass hs hr z).clm_apply continuous_fst
  rw [Measure.volume_eq_prod, setIntegral_prod _
    (hc.continuousOn.integrableOn_compact (isCompact_segments R))]
  have h1 : ∀ w : E, ∫ t in Icc (0 : ℝ) 1, fderiv ℝ (fun z => segmentMass s r z (w, t)) z w =
      s z * r (z + w) - s (z - w) * r z := fun w => by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun t _ => (hasDerivAt_segmentMass hs hr z w t).neg)
      (by
        simp only [neg_neg]
        exact (hc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    simp only [neg_neg] at h2
    rw [h2]
    simp [segmentMass]
    ring
  simp only [h1]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_, integral_sub,
    integral_const_mul, integral_mul_const, integral_add_left_eq_self, integral_sub_left_eq_self,
    mul_comm (s z)]
  · exact ((hr.continuous.integrable_of_hasCompactSupport hrc).comp_add_left z).const_mul _
  · exact ((hs.continuous.integrable_of_hasCompactSupport hsc).comp_sub_left z).mul_const _
  · have h2 : ∀ p q, q - p = w → s p * r q = 0 := fun p q hpq => by
      by_contra h
      exact hw (mem_closedBall_zero_iff.2 (hpq ▸ hR p (left_ne_zero_of_mul h) q
        (right_ne_zero_of_mul h)))
    rw [h2 z (z + w) (by abel), h2 (z - w) z (by abel), sub_zero]

/-- The exterior derivative of the contraction of a constant form with the flux. -/
theorem extDeriv_curryLeft_flux {n : ℕ} (hE : finrank ℝ E = n + 1)
    (hs : ContDiff ℝ ∞ s) (hr : ContDiff ℝ ∞ r)
    (hsc : HasCompactSupport s) (hrc : HasCompactSupport r) {R : ℝ}
    (hR : ∀ p ∈ support s, ∀ q ∈ support r, ‖q - p‖ ≤ R) (ν : E [⋀^Fin (n + 1)]→L[ℝ] ℝ) (z : E) :
    extDeriv (fun z => ν.curryLeft (flux s r R z)) z =
      ((∫ x, r x) * s z - (∫ x, s x) * r z) • ν := by
  let Φ : (E →L[ℝ] E) →L[ℝ] E [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ ∘L
      ContinuousLinearMap.compL ℝ E E _ ν.curryLeft
  have h1 : extDeriv (fun z => ν.curryLeft (flux s r R z)) z =
      Φ (∫ y in Metric.closedBall (0 : E) R ×ˢ Icc (0 : ℝ) 1,
        (fderiv ℝ (fun z => segmentMass s r z y) z).smulRight y.1) :=
    congrArg ContinuousAlternatingMap.alternatizeUncurryFin
      (ν.curryLeft.hasFDerivAt.comp z (hasFDerivAt_flux hs hr R z)).fderiv
  have h2 : ∀ y : E × ℝ, Φ ((fderiv ℝ (fun z => segmentMass s r z y) z).smulRight y.1) =
      fderiv ℝ (fun z => segmentMass s r z y) z y.1 • ν := fun y => by
    rw [← alternatizeUncurryFin_smulRight_curryLeft hE]
    refine congrArg ContinuousAlternatingMap.alternatizeUncurryFin
      (ContinuousLinearMap.ext fun v => ?_)
    exact map_smul ν.curryLeft _ _
  rw [h1, ← Φ.integral_comp_comm, ← integral_fderiv_segmentMass hs hr hsc hrc hR z]
  · simp only [h2]
    exact integral_smul_const _ _
  · have h := continuous_fderiv_segmentMass hs hr z
    exact (show Continuous fun y : E × ℝ =>
      (fderiv ℝ (fun z => segmentMass s r z y) z).smulRight y.1 by
        fun_prop).continuousOn.integrableOn_compact (isCompact_segments R)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- Mass passes only through the convex hull of the supports. -/
theorem segmentMass_eq_zero {C : Set E} (hC : Convex ℝ C) (hsC : support s ⊆ C)
    (hrC : support r ⊆ C) {z : E} (hz : z ∉ C) {y : E × ℝ} (hy : y.2 ∈ Icc (0 : ℝ) 1) :
    segmentMass s r z y = 0 := by
  by_contra h
  refine hz ?_
  have h1 := hC (hsC (left_ne_zero_of_mul h)) (hrC (right_ne_zero_of_mul h))
    (a := 1 - y.2) (b := y.2) (by linarith [hy.2]) hy.1 (by ring)
  convert h1 using 1
  module

/-- The flux is zero outside the convex hull of the supports. -/
theorem flux_eq_zero {C : Set E} (hC : Convex ℝ C) (hsC : support s ⊆ C) (hrC : support r ⊆ C)
    {z : E} (hz : z ∉ C) (R : ℝ) : flux s r R z = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun y hy => by
    rw [segmentMass_eq_zero hC hsC hrC hz hy.2, zero_smul]

/-- A covector that is positive on all the segments is non-negative on the flux, and positive
where the flux starts. -/
theorem apply_flux_nonneg (hs : ContDiff ℝ ∞ s) (hr : ContDiff ℝ ∞ r) (hs0 : ∀ z, 0 ≤ s z)
    (hr0 : ∀ z, 0 ≤ r z) {R : ℝ} (hR : ∀ p ∈ support s, ∀ q ∈ support r, ‖q - p‖ < R)
    (hne : (support r).Nonempty) (z : E) {l : E →L[ℝ] ℝ}
    (hl : ∀ p ∈ support s, ∀ q ∈ support r, 0 < l (q - p)) :
    0 ≤ l (flux s r R z) ∧ (s z ≠ 0 → 0 < l (flux s r R z)) := by
  have hc : Continuous fun y : E × ℝ => segmentMass s r z y :=
    (contDiff_segmentMass hs hr).continuous.comp (continuous_const.prodMk continuous_id)
  have h1 : l (flux s r R z) = ∫ y in Metric.closedBall (0 : E) R ×ˢ Icc (0 : ℝ) 1,
      segmentMass s r z y * l y.1 := by
    refine (l.integral_comp_comm ((hc.smul continuous_fst).continuousOn.integrableOn_compact
      (isCompact_segments R))).symm.trans ?_
    simp
  have h2 : ∀ y : E × ℝ, segmentMass s r z y ≠ 0 → 0 < l y.1 := fun y hy => by
    have := hl _ (left_ne_zero_of_mul hy) _ (right_ne_zero_of_mul hy)
    convert this using 2
    module
  have h3 : ∀ y : E × ℝ, 0 ≤ segmentMass s r z y := fun y => mul_nonneg (hs0 _) (hr0 _)
  have h4 : ∀ y : E × ℝ, 0 ≤ segmentMass s r z y * l y.1 := fun y => by
    rcases (h3 y).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · exact (mul_pos h (h2 y h.ne')).le
  have hc' : Continuous fun y : E × ℝ => segmentMass s r z y * l y.1 := by fun_prop
  rw [h1]
  refine ⟨integral_nonneg h4, fun hz => ?_⟩
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall h4)
    (hc'.continuousOn.integrableOn_compact (isCompact_segments R))]
  obtain ⟨q, hq⟩ := hne
  have hO : IsOpen ((support fun y : E × ℝ => segmentMass s r z y * l y.1) ∩
      (Metric.ball (0 : E) R ×ˢ Ioo (0 : ℝ) 1)) :=
    hc'.isOpen_support.inter (Metric.isOpen_ball.prod isOpen_Ioo)
  refine (hO.measure_pos _ ?_).trans_le (measure_mono (inter_subset_inter_right _
    (prod_mono Metric.ball_subset_closedBall Ioo_subset_Icc_self)))
  have h5 : ∀ᶠ t : ℝ in 𝓝[>] 0, segmentMass s r z (q - z, t) ≠ 0 := by
    refine nhdsWithin_le_nhds
      ((hc.comp (continuous_const.prodMk continuous_id)).continuousAt.eventually_ne ?_)
    simp only [comp_apply, segmentMass, id]
    simpa using ⟨hz, hq⟩
  obtain ⟨t, ht, ht'⟩ := (h5.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  exact ⟨(q - z, t), mul_ne_zero ht (h2 _ ht).ne', mem_ball_zero_iff.2 (hR z hz q hq), ht'⟩

/-- **The flux form.**  For smooth densities `s` and `r` with compact support in a convex set
there is a smooth form which vanishes outside this set, with exterior derivative
`(∫ r) s ν - (∫ s) r ν`.  Its product with a covector that is positive on all differences of
points of the supports is a non-negative multiple of `ν`, and a positive one where `s` is
positive. -/
theorem exists_flux {n : ℕ} (hE : finrank ℝ E = n + 1) (hs : ContDiff ℝ ∞ s)
    (hr : ContDiff ℝ ∞ r) (hsc : HasCompactSupport s) (hrc : HasCompactSupport r)
    (hs0 : ∀ z, 0 ≤ s z) (hr0 : ∀ z, 0 ≤ r z) (hne : (support r).Nonempty) {C : Set E}
    (hC : Convex ℝ C) (hsC : support s ⊆ C) (hrC : support r ⊆ C)
    (ν : E [⋀^Fin (n + 1)]→L[ℝ] ℝ) :
    ∃ θ : E → E [⋀^Fin n]→L[ℝ] ℝ, ContDiff ℝ ∞ θ ∧ (∀ z ∉ C, θ z = 0) ∧
      (∀ z, extDeriv θ z = ((∫ x, r x) * s z - (∫ x, s x) * r z) • ν) ∧
      ∀ (z : E) (a : E [⋀^Fin 1]→L[ℝ] ℝ),
        (∀ p ∈ support s, ∀ q ∈ support r, 0 < a fun _ => q - p) →
          ∃ t : ℝ, 0 ≤ t ∧ (s z ≠ 0 → 0 < t) ∧
            Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) a (θ z) = t • ν := by
  obtain ⟨A, hA⟩ := hsc.isCompact.isBounded.exists_norm_le
  obtain ⟨B, hB⟩ := hrc.isCompact.isBounded.exists_norm_le
  have hR : ∀ p ∈ support s, ∀ q ∈ support r, ‖q - p‖ < B + A + 1 := fun p hp q hq =>
    (norm_sub_le q p).trans_lt (lt_add_of_le_of_pos
      (add_le_add (hB q (subset_tsupport _ hq)) (hA p (subset_tsupport _ hp))) one_pos)
  refine ⟨fun z => ν.curryLeft (flux s r (B + A + 1) z),
    ν.curryLeft.contDiff.comp (contDiff_flux hs hr _), fun z hz => ?_,
    extDeriv_curryLeft_flux hE hs hr hsc hrc (fun p hp q hq => (hR p hp q hq).le) ν,
    fun z a ha => ?_⟩
  · exact (congrArg ν.curryLeft (flux_eq_zero hC hsC hrC hz _)).trans (map_zero _)
  · set l := (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)).symm a
    obtain ⟨h1, h2⟩ := apply_flux_nonneg (l := l) hs hr hs0 hr0 hR hne z ha
    refine ⟨_, h1, h2, ?_⟩
    rw [← alternatizeUncurryFin_smulRight_curryLeft hE]
    rfl

end Flux

end FurtherProofs.TautFoliation
