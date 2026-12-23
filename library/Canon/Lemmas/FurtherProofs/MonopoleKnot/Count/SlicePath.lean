/-
Functions of the slices along smooth paths of pairs.
-/
import Canon.Lemmas.MeasureTheory.FieldMulL
import Canon.Lemmas.Manifold.SmoothFamilyCurve
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.ClockShift
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SliceFunction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.VelocityEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.LineCokernel

/-!
# Functions of the slices along a path

A smooth path of pairs on a slice is a smooth path in `L²`.  So the invariant functions of the pairs
are differentiable along it.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_contDiff_toSection`.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsInvariantFunction.exists_hasDerivAt_integral`.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsInvariantFunction.exists_hasDerivAt_clock`.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory MonopoleFloer
open SeibergWitten (isFiniteMeasure_frameVolume)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Measurable fields of isometries are bounded operators on `L²`. -/
private theorem memLp_top_of_norm_eq {X V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {B : X → V →L[ℝ] W} (hB : ∀ v, StronglyMeasurable fun x => B x v)
    (h : ∀ x v, ‖B x v‖ = ‖v‖) : MemLp B ∞ μ := by
  let e := stdOrthonormalBasis ℝ V
  have h1 : B = fun x => ∑ j, (innerSL ℝ (e j)).smulRight (B x (e j)) := funext fun x =>
    ContinuousLinearMap.ext fun v => by
      conv_lhs => rw [← e.sum_repr' v]
      simp
  refine memLp_top_of_bound (StronglyMeasurable.aestronglyMeasurable ?_) 1 (ae_of_all _ fun x =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => (h x v).trans_le (one_mul _).ge)
  rw [h1]
  exact Finset.stronglyMeasurable_fun_sum _ fun j _ => (ContinuousLinearMap.smulRightL ℝ V W
    (innerSL ℝ (e j))).continuous.comp_stronglyMeasurable (hB _)

namespace SliceDatum

open InstantonKnot

variable (D : SliceDatum)

/-- Continuous sections are square integrable. -/
private theorem exists_toLp : ∃ Θ : C(D.Slice, SpinorPair) →L[ℝ] Lp SlicePair 2 D.metric.volume,
    ∀ g w, (∀ y, g y = extendedSection w y) → Θ g =ᵐ[D.metric.volume] D.toSection w := by
  choose A hA using D.exists_isometry
  let B (y : D.Slice) : SpinorPair →L[ℝ] SlicePair :=
    (slicePair.toContinuousLinearEquiv : PairSpace →L[ℝ] SlicePair) ∘L
      ((A y).toContinuousLinearEquiv : SpinorPair →L[ℝ] PairSpace)
  have hB (w : Extended D.Slice) (y) : D.toSection w y = B y (extendedSection w y) :=
    (D.slicePair_pathEquiv (fun _ => w.1) (fun _ => w.2) (0, y)).symm.trans
      (congrArg slicePair (hA y 0 (fun _ => w.1) fun _ => w.2))
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) D.Slice
  have hm : MemLp B ∞ D.metric.volume := by
    refine memLp_top_of_norm_eq (fun v => ?_) fun y v =>
      (slicePair.norm_map _).trans ((A y).norm_map v)
    have h1 : (fun y => B y v) = D.toSection (extendedSection.symm fun _ => v) := by
      funext y
      rw [hB, LinearEquiv.apply_symm_apply]
    rw [h1]
    exact (D.isSmooth_toSection (isSmoothExtended_symm contMDiff_const)).stronglyMeasurable
  have : IsFiniteMeasure D.metric.volume := isFiniteMeasure_frameVolume D.isLocalFrameOn
  refine ⟨fieldMulL _ B hm ∘L ContinuousMap.toLp 2 D.metric.volume ℝ, fun g w h => ?_⟩
  filter_upwards [coeFn_fieldMulL hm (ContinuousMap.toLp 2 D.metric.volume ℝ g),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) D.metric.volume g] with y h1 h2
  refine h1.trans ?_
  rw [h2, h, hB]

/-- **Smooth paths of pairs are smooth paths in `L²`.** -/
theorem exists_contDiff_toSection {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z) :
    ∃ Z : ℝ → Lp SlicePair 2 D.metric.volume, ContDiff ℝ ∞ Z ∧
      ∀ t, Z t =ᵐ[D.metric.volume] D.toSection (0, z t) ∧
        ⇑(deriv Z t) =ᵐ[D.metric.volume] D.toSection (0, timeDeriv 1 z t) := by
  obtain ⟨Θ, hΘ⟩ := D.exists_toLp
  obtain ⟨G, hG, hG'⟩ := exists_contDiff_of_contMDiff (I := 𝓡 3)
    (F := fun t y => fieldSection (cylinderField z (t, y)))
    (fieldSection.contMDiff.comp (contMDiff_cylinderField hz))
  refine ⟨Θ ∘ G, Θ.contDiff.comp hG, fun t => ⟨hΘ _ _ fun y => ?_, ?_⟩⟩
  · exact (hG' t y).trans (fieldSection_cylinderField z t y)
  · have h1 := (hG.differentiable (by simp) t).hasDerivAt
    rw [(Θ.hasFDerivAt.comp_hasDerivAt t h1).deriv]
    refine hΘ _ _ fun y => ?_
    have h2 := (ContinuousMap.evalCLM ℝ y).hasFDerivAt.comp_hasDerivAt t h1
    have h3 := hasDerivAt_timeDeriv hz t y
    refine (h2.unique ((fieldSection.hasFDerivAt.comp_hasDerivAt t
      (h3.1.prodMk h3.2)).congr_of_eventuallyEq (.of_forall fun s => hG' s y))).trans ?_
    exact fieldSection_cylinderField (timeDeriv 1 z) t y

variable {D} {f : MonopoleFloer.Field D.Slice → ℝ} (hf : D.IsInvariantFunction f)
  {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z)
include hf hz

/-- Invariant functions are continuous along smooth paths. -/
theorem IsInvariantFunction.continuous_comp : Continuous fun t => f (z t) := by
  obtain ⟨c, hc, h1⟩ := hf.exists_contDiff
  obtain ⟨Z, hZ, h2⟩ := D.exists_contDiff_toSection hz
  exact (hc.continuous.comp hZ.continuous).congr fun t =>
    (h1 _ (isSmoothField_slice hz t) _ (h2 t).1).symm

/-- **A mean along a path** has the same derivative in the direction of the velocity as along the
path. -/
theorem IsInvariantFunction.exists_hasDerivAt_integral {φ w : ℝ → ℝ} (hφ : Continuous φ)
    (hw : Continuous w) (hwc : HasCompactSupport w) :
    ∃ a, HasDerivAt (fun s : ℝ => ∫ t, w t * f (z (φ t) + s • timeDeriv 1 z (φ t))) a 0 ∧
      HasDerivAt (fun s => ∫ t, w t * f (z (φ t + s))) a 0 := by
  obtain ⟨c, hc, h1⟩ := hf.exists_contDiff
  obtain ⟨Z, hZ, h2⟩ := D.exists_contDiff_toSection hz
  have hv := MonopoleFloer.isSmoothFamily_timeDeriv hz 1
  have h3 (s t : ℝ) : f (z t + s • timeDeriv 1 z t) = c (Z t + s • deriv Z t) := by
    refine h1 _ (isSmoothField_slice (isSmoothFamily_add_smul (isSmoothField_slice hz t)
      (isSmoothField_slice hv t)) s) _ ?_
    filter_upwards [Lp.coeFn_add (Z t) (s • deriv Z t), Lp.coeFn_smul s (deriv Z t), (h2 t).1,
      (h2 t).2] with y h3 h4 h5 h6
    rw [h3, Pi.add_apply, h4, Pi.smul_apply, h5, h6, ← Pi.smul_apply, ← toSection_smul,
      ← Pi.add_apply, ← toSection_add]
    simp
  have h4 (t : ℝ) : f (z t) = c (Z t) := h1 _ (isSmoothField_slice hz t) _ (h2 t).1
  have hd (w) := (hc.differentiable (by simp) w).hasFDerivAt
  have hZ' (t : ℝ) := (hZ.differentiable (by simp) t).hasDerivAt
  have hZc : Continuous (deriv Z) := hZ.continuous_deriv (by simp)
  have hdc : Continuous (fderiv ℝ c) := hc.continuous_fderiv (by simp)
  have hZ0 := hZ.continuous
  have h5 := hasDerivAt_integral_mul hw hwc (F := fun s t => c (Z (φ t) + s • deriv Z (φ t)))
    (F' := fun s t => fderiv ℝ c (Z (φ t) + s • deriv Z (φ t)) (deriv Z (φ t)))
    (fun s t => (hd _).comp_hasDerivAt s (by
      simpa using ((hasDerivAt_id s).smul_const (deriv Z (φ t))).const_add (Z (φ t))))
    (fun s => hc.continuous.comp (by fun_prop)) (by
      refine (hdc.comp ?_).clm_apply ?_ <;> fun_prop)
  have h6 := hasDerivAt_integral_mul hw hwc (F := fun s t => c (Z (φ t + s)))
    (F' := fun s t => fderiv ℝ c (Z (φ t + s)) (deriv Z (φ t + s)))
    (fun s t => (hd _).comp_hasDerivAt s ((hZ' (φ t + s)).comp_const_add (φ t) s))
    (fun s => hc.continuous.comp (by fun_prop)) (by
      refine (hdc.comp ?_).clm_apply ?_ <;> fun_prop)
  simp only [h3, h4]
  refine ⟨_, h5, h6.congr_deriv ?_⟩
  simp

/-- **A clock along a path** has the same derivative in the direction of the velocity as along the
path. -/
theorem IsInvariantFunction.exists_hasDerivAt_clock {φ : ℝ → ℝ} (hφ : Continuous φ) (ρ R : ℝ) :
    ∃ a, HasDerivAt (fun s : ℝ => clock ρ R fun t => f (z (φ t) + s • timeDeriv 1 z (φ t))) a 0 ∧
      HasDerivAt (fun s => clock ρ R fun t => f (z (φ t + s))) a 0 :=
  hf.exists_hasDerivAt_integral hz hφ
    (contDiff_window.continuous.comp (continuous_id.sub continuous_const))
    (hasCompactSupport_window.comp_homeomorph (Homeomorph.subRight R))

end FurtherProofs.MonopoleKnot.SliceDatum
