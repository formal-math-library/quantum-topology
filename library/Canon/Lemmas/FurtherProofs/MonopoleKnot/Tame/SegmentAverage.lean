/-
Weighted averages of a function over the segments that end at a point.
-/
import Canon.Lemmas.Analysis.ParametricSetIntegral
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.SegmentBound

/-!
# Weighted averages over segments

For a smooth weight `κ` let `segmentAverage R κ f x` be the integral of `κ (x, q, s) • f (x - s q)`
over the vectors `q` of length at most `R` and the times `s` of the unit interval.  Smooth families
go to smooth families, the derivative falls on the weight or on the function, and the transpose is
an average of the same kind.

## Main definition

* `FurtherProofs.MonopoleKnot.segmentAverage R κ f`: the average.

## Main results

* `FurtherProofs.MonopoleKnot.contDiff_segmentAverage`: smooth families.
* `FurtherProofs.MonopoleKnot.fderiv_segmentAverage`: the derivative.
* `FurtherProofs.MonopoleKnot.integral_mul_segmentAverage`: the transpose.
-/

open scoped ContDiff ENNReal NNReal
open MeasureTheory Set

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {R : ℝ} {κ : Space × Space × ℝ → ℝ}

/-- The integral of `κ (x, q, s) • f (x - s q)` over the vectors `q` of length at most `R` and the
times `s` of the unit interval. -/
def segmentAverage (R : ℝ) (κ : Space × Space × ℝ → ℝ) (f : Space → V) (x : Space) : V :=
  ∫ r in segments R, κ (x, r) • f (x - r.2 • r.1)

omit [FiniteDimensional ℝ P] in
theorem contDiff_integrand (hκ : ContDiff ℝ ∞ κ) {f : P × Space → V} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun z : (P × Space) × Space × ℝ =>
      κ (z.1.2, z.2) • f (z.1.1, z.1.2 - z.2.2 • z.2.1) :=
  (hκ.comp (by fun_prop)).smul (hf.comp (by fun_prop))

/-- The averages of a smooth family form a smooth family. -/
theorem contDiff_segmentAverage [CompleteSpace V] (hκ : ContDiff ℝ ∞ κ) {f : P × Space → V}
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun p : P × Space => segmentAverage R κ (fun x => f (p.1, x)) p.2 := by
  have h := ParametricSetIntegral.contDiffOn_setIntegral (μ := (volume : Measure (Space × ℝ)))
    (w := fun _ => 1) isOpen_univ uniqueDiffOn_univ (isCompact_segments R) (subset_univ _)
    continuousOn_const (contDiff_integrand hκ hf).contDiffOn
  simp only [one_smul] at h
  exact contDiffOn_univ.1 h

/-- The integrand is integrable. -/
theorem integrableOn_integrand {κ : Space × Space × ℝ → ℝ} (hκ : Continuous κ) {f : Space → V}
    (hf : Continuous f) (x : Space) :
    IntegrableOn (fun r : Space × ℝ => κ (x, r) • f (x - r.2 • r.1)) (segments R) :=
  ((hκ.comp (by fun_prop)).smul (hf.comp (by fun_prop))).continuousOn.integrableOn_compact
    (isCompact_segments R)

/-- The derivative of a family of averages in the parameter and the point. -/
theorem fderiv_segmentAverage [CompleteSpace V] (hκ : ContDiff ℝ ∞ κ) {f : P × Space → V}
    (hf : ContDiff ℝ ∞ f) (p v : P × Space) :
    fderiv ℝ (fun p : P × Space => segmentAverage R κ (fun x => f (p.1, x)) p.2) p v =
      segmentAverage R (fun r => fderiv ℝ κ r (v.2, 0)) (fun x => f (p.1, x)) p.2 +
        segmentAverage R κ (fun x => fderiv ℝ f (p.1, x) v) p.2 := by
  have hF := contDiff_integrand hκ hf
  have h := ParametricSetIntegral.fderiv_setIntegral_apply (μ := (volume : Measure (Space × ℝ)))
    (w := fun _ => 1) isOpen_univ uniqueDiffOn_univ (isCompact_segments R) (subset_univ _)
    continuousOn_const (hF.of_le (by simp)).contDiffOn (mem_univ p) v
  simp only [one_smul, univ_prod_univ, fderivWithin_univ] at h
  unfold segmentAverage
  rw [h, ← integral_add]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    have hp : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    have h1 : HasDerivAt (fun t : ℝ => κ ((p + t • v).2, r)) (fderiv ℝ κ (p.2, r) (v.2, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hκ.differentiable (by simp) _).hasFDerivAt
        (hp.snd.prodMk (hasDerivAt_const 0 r)) (by simp)
    have h2 : HasDerivAt (fun t : ℝ => f ((p + t • v).1, (p + t • v).2 - r.2 • r.1))
        (fderiv ℝ f (p.1, p.2 - r.2 • r.1) v) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hf.differentiable (by simp) _).hasFDerivAt
        (hp.fst.prodMk (hp.snd.sub_const _)) (by simp)
    have h3 : HasDerivAt (fun t : ℝ => κ ((p + t • v).2, r) •
        f ((p + t • v).1, (p + t • v).2 - r.2 • r.1))
        (fderiv ℝ (fun z : (P × Space) × Space × ℝ =>
          κ (z.1.2, z.2) • f (z.1.1, z.1.2 - z.2.2 • z.2.1)) (p, r) (v, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hF.differentiable (by simp) _).hasFDerivAt
        (hp.prodMk (hasDerivAt_const 0 r)) (by simp)
    simpa [add_comm] using h3.unique (h1.smul h2)
  · exact integrableOn_integrand
      ((hκ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hf.continuous.comp (by fun_prop : Continuous fun x : Space => (p.1, x))) p.2
  · exact integrableOn_integrand hκ.continuous (((hf.continuous_fderiv (by simp)).comp
      (by fun_prop : Continuous fun x : Space => (p.1, x))).clm_apply continuous_const) p.2

/-- The average of a smooth function is smooth, and its derivative falls on the weight or on the
function. -/
theorem hasFDerivAt_segmentAverage [CompleteSpace V] (hκ : ContDiff ℝ ∞ κ) {f : Space → V}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (segmentAverage R κ f) ∧
      ∀ x v, fderiv ℝ (segmentAverage R κ f) x v =
        segmentAverage R (fun r => fderiv ℝ κ r (v, 0)) f x +
          segmentAverage R κ (fun y => fderiv ℝ f y v) x := by
  have hf' : ContDiff ℝ ∞ fun q : ℝ × Space => f q.2 := hf.comp contDiff_snd
  have hG := contDiff_segmentAverage (R := R) hκ hf'
  refine ⟨hG.comp (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id), fun x v => ?_⟩
  have h1 : fderiv ℝ (segmentAverage R κ f) x v = fderiv ℝ (fun p : ℝ × Space =>
      segmentAverage R κ (fun x => f (p.1, x).2) p.2) (0, x) (0, v) := by
    have h := ((hG.differentiable (by simp) (0, x)).hasFDerivAt.comp x
      ((hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x))).fderiv
    exact (DFunLike.congr_fun h v).trans (by simp)
  rw [h1, fderiv_segmentAverage hκ hf']
  refine congrArg₂ _ rfl (congrArg (fun g => segmentAverage R κ g x) (funext fun y => ?_))
  have h := (hf.differentiable (by simp) y).hasFDerivAt.comp (0, y)
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := Space) (p := (0, y)))
  exact (DFunLike.congr_fun h.fderiv (0, v)).trans (by simp)

/-- The average is bounded by the sum over the segments. -/
theorem enorm_segmentAverage_le {f : Space → V} {x : Space} {M : ℝ≥0}
    (hM : ∀ r ∈ segments R, ‖κ (x, r)‖ ≤ M) :
    ‖segmentAverage R κ f x‖ₑ ≤ M * segmentSum R (fun y => ‖f y‖ₑ) x := by
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [segmentSum, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine setLIntegral_mono' (measurableSet_segments R) fun r hr => ?_
  rw [enorm_smul]
  gcongr
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (hM r hr)

/-- Averages commute with bounded linear maps. -/
theorem map_segmentAverage [CompleteSpace V] {V' : Type*} [NormedAddCommGroup V']
    [NormedSpace ℝ V'] [CompleteSpace V'] (L : V →L[ℝ] V') (hκ : Continuous κ) {f : Space → V}
    (hf : Continuous f) (x : Space) :
    L (segmentAverage R κ f x) = segmentAverage R κ (fun y => L (f y)) x := by
  simp only [segmentAverage, ← L.integral_comp_comm (integrableOn_integrand hκ hf x), map_smul]

/-- The weight of the transpose. -/
def transposeWeight (κ : Space × Space × ℝ → ℝ) (p : Space × Space × ℝ) : ℝ :=
  κ (p.1 - p.2.2 • p.2.1, -p.2.1, p.2.2)

theorem contDiff_transposeWeight (hκ : ContDiff ℝ ∞ κ) : ContDiff ℝ ∞ (transposeWeight κ) :=
  hκ.comp (by fun_prop)

/-- A continuous function of the end and the segment that vanishes for ends off a compact set is
integrable. -/
theorem integrable_segments {F : Space × Space × ℝ → ℝ} (hF : Continuous F) {K : Set Space}
    (hK : IsCompact K) (h0 : ∀ x ∉ K, ∀ r ∈ segments R, F (x, r) = 0) :
    Integrable F (volume.prod (volume.restrict (segments R))) := by
  have h1 : IntegrableOn F (K ×ˢ segments R) (volume.prod volume) :=
    hF.continuousOn.integrableOn_compact (hK.prod (isCompact_segments R))
  have h2 : IntegrableOn F (univ ×ˢ segments R) (volume.prod volume) :=
    h1.of_forall_sdiff_eq_zero (MeasurableSet.univ.prod (measurableSet_segments R))
      fun p hp => h0 p.1 (fun h => hp.2 ⟨h, hp.1.2⟩) p.2 hp.1.2
  rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h2

/-- **The transpose of an average.** -/
theorem integral_mul_segmentAverage (hκ : Continuous κ) {f g : Space → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    ∫ x, g x * segmentAverage R κ f x =
      ∫ y, f y * segmentAverage R (transposeWeight κ) g y := by
  have h1 : Integrable (fun p : Space × Space × ℝ => g p.1 * (κ p * f (p.1 - p.2.2 • p.2.1)))
      (volume.prod (volume.restrict (segments R))) :=
    integrable_segments (by fun_prop) hgc.isCompact fun x hx r _ => by
      simp [image_eq_zero_of_notMem_tsupport hx]
  have h2 : Integrable (fun p : Space × Space × ℝ => f p.1 * (κ (p.1 + p.2.2 • p.2.1, p.2) *
      g (p.1 + p.2.2 • p.2.1))) (volume.prod (volume.restrict (segments R))) := by
    refine integrable_segments (by fun_prop)
      ((hgc.isCompact.prod (isCompact_segments R)).image
        (f := fun p : Space × Space × ℝ => p.1 - p.2.2 • p.2.1) (by fun_prop)) fun x hx r hr => ?_
    have : x + r.2 • r.1 ∉ tsupport g := fun h => hx ⟨(x + r.2 • r.1, r), ⟨h, hr⟩, by simp⟩
    simp [image_eq_zero_of_notMem_tsupport this]
  simp only [segmentAverage, smul_eq_mul, ← integral_const_mul]
  rw [integral_integral_swap h1]
  have h3 : ∀ r : Space × ℝ, ∫ x, g x * (κ (x, r) * f (x - r.2 • r.1)) =
      ∫ y, f y * (κ (y + r.2 • r.1, r) * g (y + r.2 • r.1)) := fun r => by
    rw [← integral_add_right_eq_self _ (r.2 • r.1)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [add_sub_cancel_right]
    ring
  simp only [h3]
  rw [← integral_integral_swap h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have hmp : MeasurePreserving (fun r : Space × ℝ => (-r.1, r.2)) volume volume :=
    (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
  have hpre : (fun r : Space × ℝ => (-r.1, r.2)) ⁻¹' segments R = segments R := by
    ext r
    simp [segments]
  have h4 := hmp.setIntegral_preimage_emb
    ((Homeomorph.neg Space).prodCongr (Homeomorph.refl ℝ)).measurableEmbedding
    (fun r : Space × ℝ => f y * (κ (y + r.2 • r.1, r) * g (y + r.2 • r.1))) (segments R)
  rw [hpre] at h4
  simp only [← h4, smul_neg, ← sub_eq_add_neg, transposeWeight]

end FurtherProofs.MonopoleKnot
